import ProjectionValue
import LocalPullback
import FibreMass

/-!
# Projection commutes with finite pullback

On an infinite subset the map has a fixed positive order.
The exact local degree formula divides the test scale by
that order. The projection value cannot increase. Contraction
gives the opposite comparison and forces equality of the
projected points.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone Filter MetricLatticeHom
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {φ : RationalMap F} {Ω P Q : LimitBundleFiltration A}

/-- Some positive multiplicity occurs infinitely often. -/
theorem frequent_order (A : FiltrationCone F) (esc : Tendsto φ cofinite cofinite) :
    ∃ m : ℕ, 0 < m ∧ m ≤ φ.degree ∧ ∃ᶠ s in cofinite, φ.multiplicity s (φ s) = m := by
  have any : ∃ᶠ s in cofinite, ∃ i : Fin (φ.degree+1),
      0 < i.val ∧ φ.multiplicity s (φ s) = i.val := by
    refine (Eventually.of_forall fun s => ?_).frequently
    obtain ⟨m,pos,le,eq⟩ := finite_order A esc s
    exact ⟨⟨m,Nat.lt_succ_of_le le⟩,pos,eq⟩
  obtain ⟨i,freq⟩ := frequently_exists.mp any
  exact ⟨i.val,freq.exists.choose_spec.1,Nat.le_of_lt_succ i.isLt,freq.mono fun _ h => h.2⟩

/-- Local scores scale by the ramification index, with no
global degree assumption. -/
theorem pullback_score {m : ℕ} {s : OnePoint F}
    (order : φ.multiplicity s (φ s) = m)
    (Ω : LimitBundleFiltration A) (t : ℝ≥0) (x : A) :
    localScore (Ω.pullback φ) s (m*t) x = m * localScore Ω (φ s) t x := by
  rw [localScore,localScore,← smul_smul,local_pullback order,NNReal.coe_mul,
    NNReal.coe_natCast]
  ring

/-- A fixed positive scale on the cover gives a fixed positive
scale on the base after passage to an infinite subset. -/
theorem pullback_projection_bound (esc : Tendsto φ cofinite cofinite)
    (finite : Ω.HasFiniteDegree)
    (base : IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) P)
    (cover : IsGradientOn (hnClosure A) (fun H => ⟪Ω.pullback φ,H⟫) Q) :
    ‖Q‖^2 ≤ ‖P‖^2 := by
  obtain ⟨m,pos,_,freq⟩ := frequent_order A esc
  have mp : 0 < (m : ℝ≥0) := by exact_mod_cast pos
  by_contra! larger
  obtain ⟨b,above,below⟩ := exists_between larger
  obtain ⟨r,rp,good⟩ := projection_approached cover below
  let t : ℝ≥0 := r / m
  have eq : (m : ℝ≥0)*t = r := mul_div_cancel₀ _ mp.ne'
  apply above.not_ge
  apply frequent_score_bound finite base (show 0 < t from div_pos rp mp)
  apply esc.frequently
  refine (freq.and_eventually good).mono fun s pair => ?_
  obtain ⟨x,hx⟩ := pair.2 r le_rfl
  refine ⟨x,le_of_mul_le_mul_left ?_ (show (0:ℝ) < m by exact_mod_cast pos)⟩
  rw [← pullback_score pair.1,← mul_assoc,
    ← NNReal.coe_natCast,← NNReal.coe_mul,eq]
  exact hx

/-- Projection to the closed cone commutes with pullback even
when the rational fibres above the old marks are empty. -/
theorem projection_pullback (esc : Tendsto φ cofinite cofinite)
    (finite : Ω.HasFiniteDegree)
    (base : IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) P) :
    IsGradientOn (hnClosure A) (fun H => ⟪Ω.pullback φ,H⟫) (P.pullback φ) := by
  obtain ⟨Q,⟨cover,pyth,nearest⟩,_⟩ := projection_exists (Ω.pullback φ)
  have size := pullback_projection_bound esc finite base cover
  have mem := hn_pullback_mem esc base.mem
  have contract : IsNormPreservingContraction (fun H : LimitBundleFiltration A => H.pullback φ) :=
    isNormPreservingContraction_mapUltralimit (Subbundle.pullback φ)
  have bound : dist (Ω.pullback φ) (P.pullback φ) ≤ dist Ω P := contract.dist_le Ω P
  have eq : dist Ω P ^ 2 = ‖Ω‖^2 - ‖P‖^2 := by
    rw [dist_sq_eq,show ⟪Ω,P⟫ = ‖P‖^2 from base.apply_self_eq_norm_sq]
    ring
  rw [norm_pullback] at pyth
  have same : Q = P.pullback φ := by
    apply dist_eq_zero.mp
    nlinarith only [size,pyth,nearest _ mem,eq,pow_le_pow_left₀ dist_nonneg bound 2,
      dist_nonneg (x := Q) (y := P.pullback φ)]
  exact same ▸ cover

end JetGeometry
