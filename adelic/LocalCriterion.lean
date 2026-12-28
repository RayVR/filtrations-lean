import ContactDifferential
import LocalScore

/-!
# An intrinsic criterion for the closed cone

Membership for finite degree is equivalent to uniform first
order contact away from finitely many points at each precision.
It also suffices to approach the quadratic upper bound at
infinitely many points. This second test uses only the local
degrees and the global norm.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration Filter
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω P : LimitBundleFiltration A} {b : ℝ} {t : ℝ≥0}

/-- No single positive scale can beat the value of the projection
at infinitely many points. The maximizing weights may vary. -/
theorem frequent_score_bound (finite : Ω.HasFiniteDegree)
    (nearest : IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) P)
    (pos : 0 < t) (often : ∃ᶠ s in cofinite, ∃ x, t * b ≤ localScore Ω s t x) :
    b ≤ ‖P‖^2 := by
  by_contra! larger
  let S := {s | ∃ x, t * b ≤ localScore Ω s t x}
  have many : S.Infinite := frequently_cofinite_iff_infinite.mp often
  have gain : 0 < t * (b - ‖P‖^2) := mul_pos (by exact_mod_cast pos) (sub_pos.mpr larger)
  obtain ⟨k,hk⟩ := exists_nat_gt (2*Ω.degree / (t * (b - ‖P‖^2)))
  have large : 2*Ω.degree < ((k+1:ℕ) : ℝ) * (t * (b - ‖P‖^2)) :=
    (div_lt_iff₀ gain).mp (hk.trans (by simp))
  let u := many.natEmbedding
  let μ : Fin (k+1) ↪ OnePoint F :=
    (Fin.valEmbedding.trans u).trans (Function.Embedding.subtype (· ∈ S))
  choose x hx using fun i : Fin (k+1) =>
    (show ∃ x, t * b ≤ localScore Ω (μ i) t x from (u i.val).property)
  have lower := Finset.sum_le_sum (s := Finset.univ) fun i _ => hx i
  have le := lower.trans (score_distance μ x finite nearest pos)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin,NNReal.coe_mul,
    NNReal.coe_natCast] at le
  have nonneg : 0 ≤ ((k+1:ℕ) : ℝ) * t * dist P (meanHNFiltration x μ t)^2 := by positivity
  linarith only [nonneg,le,large]

/-- The direction of the fibre suffices for all scores below
the squared norm if there is uniform first order contact. -/
theorem score_of_first_order
    (contact : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in cofinite, ∀ z : A, ‖z‖ ≤ δ →
      ⟪Ω.fibre s,z⟫ - localParabolicDegree s z Ω ≤ ε * ‖z‖)
    (below : b < ‖Ω‖^2) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ᶠ s in cofinite, ∀ t : ℝ≥0, t ≤ r →
      t * b ≤ localScore Ω s t (Ω.fibre s) := by
  have nn := CatZeroCone.norm_nonneg Ω
  let ε := (‖Ω‖^2 - b) / (2 * (‖Ω‖+1))
  have pos : 0 < ε := div_pos (sub_pos.mpr below) (by positivity)
  have gap : 2*ε*‖Ω‖ ≤ ‖Ω‖^2 - b := by
    have eq : ε * (2 * (‖Ω‖+1)) = ‖Ω‖^2 - b :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [pos,eq]
  obtain ⟨δ,hd,good⟩ := contact ε pos
  let r : ℝ≥0 := ⟨δ / (‖Ω‖+1),by positivity⟩
  refine ⟨r,by exact_mod_cast (show 0 < (r : ℝ) from div_pos hd (by positivity)),?_⟩
  filter_upwards [good] with s hs
  intro u le
  have small : ‖u • Ω.fibre s‖ ≤ δ := by
    rw [CatZeroCone.norm_smul,norm_fibre]
    have bound : (u : ℝ) ≤ δ / (‖Ω‖+1) := le
    linarith only [(le_div_iff₀ (by positivity : 0 < ‖Ω‖+1)).mp bound,u.coe_nonneg]
  have estimate := hs _ small
  rw [CatZeroCone.inner_smul_right,inner_self,CatZeroCone.norm_smul,norm_fibre] at estimate
  rw [localScore,norm_fibre]
  linarith only [estimate,mul_le_mul_of_nonneg_left gap u.coe_nonneg]

/-- The local test needs neither an approximation by a marked
bundle nor a separate oracle for the fibres. -/
theorem local_criterion (finite : Ω.HasFiniteDegree) :
    Ω ∈ hnClosure A ↔ ∀ b : ℝ, b < ‖Ω‖^2 →
      ∃ t : ℝ≥0, 0 < t ∧ ∃ᶠ s in cofinite, ∃ x, t * b ≤ localScore Ω s t x := by
  constructor
  · intro member b below
    obtain ⟨r,pos,good⟩ := score_of_first_order (fun _ => first_order_contact member) below
    exact ⟨r,pos,good.frequently.mono fun s hs => ⟨_,hs r le_rfl⟩⟩
  intro tests
  obtain ⟨P,⟨nearest,eq,_⟩,_⟩ := projection_exists Ω
  by_contra out
  have gap := dist_pos.mpr (show Ω ≠ P from fun e => out (e.symm ▸ nearest.mem))
  let b := (‖Ω‖^2 + ‖P‖^2)/2
  have upper : b < ‖Ω‖^2 := by unfold b; linarith only [eq,sq_pos_of_pos gap]
  obtain ⟨t,pos,often⟩ := tests b upper
  have le := frequent_score_bound finite nearest pos often
  unfold b at le
  linarith only [le,eq,sq_pos_of_pos gap]

/-- Uniform first order contact characterizes the closed cone
among filtrations of finite degree. -/
theorem first_order_iff (finite : Ω.HasFiniteDegree) :
    Ω ∈ hnClosure A ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ s in cofinite, ∀ z : A, ‖z‖ ≤ δ →
        ⟪Ω.fibre s,z⟫ - localParabolicDegree s z Ω ≤ ε * ‖z‖ := by
  refine ⟨fun member _ => first_order_contact member,fun contact => (local_criterion finite).mpr ?_⟩
  intro b below
  obtain ⟨r,pos,good⟩ := score_of_first_order contact below
  exact ⟨r,pos,good.frequently.mono fun s hs => ⟨_,hs r le_rfl⟩⟩

end JetGeometry
