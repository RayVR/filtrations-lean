import SimpleFibre
import PrescribedPoles
import AffineSections

/-!
# Agreement on a prescribed finite set

Put a pole at each sample. Translate the resulting function by
an arbitrary element of the field, then evaluate the same pencil.
The fibres and every local degree agree on the sample.
All remaining fibres separate every
two translates. The new degree is the number of samples times
the initial degree, which can be any positive real number.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration Filter OnePoint Matrix
open scoped NNReal RealInnerProductSpace MatrixGroups

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}


omit [NumberField F] in
theorem affine_infty (a b : F) (nz : b ≠ 0) : affineLine a b nz ∞ = ∞ := by
  classical
  simp [affineLine,smul_infty_eq_ite]

/-- Every translate has the same degree and the same test at infinity. -/
private theorem translate_pole {Ω : LimitBundleFiltration A} {u : A} {d : ℝ}
    (member : Ω ∈ hnClosure A) (finite : Ω.HasFiniteDegree) (degree : Ω.degree = d)
    (attain : d + ⟪Ω,const u⟫ ≤ localParabolicDegree ∞ u Ω) (b : F) :
    let W := Ω.pullback (affineLine b 1 one_ne_zero)
    W ∈ hnClosure A ∧ W.HasFiniteDegree ∧ W.degree = d ∧
      W.degree + ⟪W,const u⟫ ≤ localParabolicDegree ∞ u W := by
  intro W
  have esc : Tendsto (affineLine b 1 one_ne_zero) cofinite cofinite := mobius_escapes _
  have eq : W.degree = d := (mobius_degree _ finite).trans degree
  refine ⟨hn_pullback_mem esc member,finite.pullback _,eq,?_⟩
  rw [eq]
  unfold W
  rw [pullback_constant_pairing member esc]
  exact attain.trans (contact_preimage (affine_infty b 1 one_ne_zero) u Ω)

/-- One value works for all nonempty finite samples. Every pair
of distinct translates has squared distance twice the squared norm.
The same formula holds at every point outside the sample.
At a sample point even the full local degree functions agree. -/
theorem finite_agreement (A : FiltrationCone F) {d : ℝ} (pos : 0 < d) :
    ∃ z : A, ‖z‖^2 = Real.log 2 ∧
    ∀ S : Finset (OnePoint F), S.Nonempty →
    ∃ f : F → LimitBundleFiltration A,
      (∀ b, f b ∈ hnClosure A ∧ (f b).HasFiniteDegree ∧ (f b).degree = S.card * d ∧
        ‖f b‖^2 = Real.log 2 ∧ ∀ s ∈ S, (f b).fibre s = z) ∧
      ∀ b c, b ≠ c → ⟪f b,f c⟫ = 0 ∧ dist (f b) (f c)^2 = 2 * Real.log 2 ∧
        (∀ s ∉ S, dist ((f b).fibre s) ((f c).fibre s)^2 = 2 * Real.log 2) ∧
        ∀ s ∈ S, ∀ y : A, localParabolicDegree s y (f b) = localParabolicDegree s y (f c) := by
  classical
  obtain ⟨Ω,member,finite,degree,size,apart,u,attain⟩ := orthogonal_curve A pos
  refine ⟨Ω.fibre ∞,by rw [norm_fibre,size],?_⟩
  intro S nonempty
  obtain ⟨p,hp⟩ := nonempty
  obtain ⟨γ,hγ⟩ := pole_frame p
  let g := RationalMap.mobius γ
  have inj : Function.Injective g := fun x y h => MulAction.injective γ (by simpa [g] using h)
  let T := S.image g
  have inside : ∞ ∈ T := Finset.mem_image.mpr ⟨p,hp,by simpa [g] using hγ⟩
  obtain ⟨φ,count,esc,poles⟩ := prescribed_poles T inside
  have hits (s) : φ (g s) = ∞ ↔ s ∈ S := by
    rw [poles]
    simp [T,inj.eq_iff]
  let W := fun b => Ω.pullback (affineLine b 1 one_ne_zero)
  let f := fun b => ((W b).pullback φ).pullback g
  have val (b : F) (s : OnePoint F) :
      (f b).fibre s = Ω.fibre (affineLine b 1 one_ne_zero (φ (g s))) := by
    simp only [f,W,fibre_pullback]
  have norm (b) : ‖f b‖^2 = Real.log 2 := by simp only [f,W,norm_pullback,size]
  have data (b) : f b ∈ hnClosure A ∧ (f b).HasFiniteDegree ∧ (f b).degree = S.card * d := by
    obtain ⟨mem,fin,deg,hit⟩ := translate_pole member finite degree attain b
    let ν : T ↪ OnePoint F := Function.Embedding.subtype (· ∈ T)
    have order (i : T) : ((1 : ℕ) : ℕ∞) ≤ φ.multiplicity (ν i) ∞ := by
      simpa only [Nat.cast_one] using
        RationalMap.apply_eq_iff_one_le_multiplicity.mp ((poles (ν i)).mpr i.property)
    have amount := pole_degree mem fin hit esc ν (fun _ => 1) order (by simp [count])
    refine ⟨hn_pullback_mem inj.tendsto_cofinite (hn_pullback_mem esc mem),
      (fin.pullback _).pullback _,?_⟩
    exact (mobius_degree γ (fin.pullback φ)).trans
      (amount.trans (by rw [deg,count,Finset.card_image_of_injective _ inj]))
  refine ⟨f,fun b => ⟨(data b).1,(data b).2.1,(data b).2.2,norm b,?_⟩,?_⟩
  · intro s hs
    rw [val,(hits s).mpr hs,affine_infty]
  intro b c ne
  have zero (s) (hs : s ∉ S) : ⟪(f b).fibre s,(f c).fibre s⟫ = 0 := by
    rw [val,val]
    apply apart
    cases eq : φ (g s) with
    | infty => exact (hs ((hits s).mp eq)).elim
    | coe t => simp [ne]
  have global : ⟪f b,f c⟫ = 0 := by
    have lim := closure_inner (X := A) (by
      intro I _ ν z s off t le
      exact adelic_full_contact z off le) (data b).1 (data c).1
    exact tendsto_nhds_unique lim (tendsto_const_nhds.congr'
      (S.finite_toSet.eventually_cofinite_notMem.mono fun s hs => (zero s hs).symm))
  refine ⟨global,?_,fun s hs => ?_,fun s hs y => ?_⟩
  · rw [dist_sq_eq,norm,norm,global]
    ring
  · rw [dist_sq_eq,norm_fibre,norm_fibre,norm,norm,zero s hs]
    ring
  have atPole := (hits s).mpr hs
  have simple : φ.multiplicity (g s) (φ (g s)) = 1 := by
    rw [atPole]
    exact simple_fibre A esc count (fun v => (poles v).mpr) _ ((poles _).mp atPole)
  have common (a : F) : localParabolicDegree s y (f a) = localParabolicDegree ∞ y Ω := by
    calc
      _ = localParabolicDegree (g s) y ((W a).pullback φ) :=
        mobius_local γ ((finite.pullback _).pullback φ) s y
      _ = localParabolicDegree (φ (g s)) y (W a) := simple_pullback simple _ _
      _ = localParabolicDegree (affineLine a 1 one_ne_zero (φ (g s))) y Ω :=
        mobius_local _ finite _ _
      _ = _ := by rw [atPole,affine_infty]
  exact (common b).trans (common c).symm

end JetGeometry
