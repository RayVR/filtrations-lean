import PeriodEnvelope
import ConditionalCost
import ResidueCriterion

/-!
# The cost of a dependent digit

An independent summand can be removed in a height bound.
Here the low digit sees zero under conditional projection,
yet its addition removes the entire Lipschitz height.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry EntropyCone Function LatticeBox DigitProfile
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)

theorem independent_removal {α β : Type} {G : SampleSpace → α} {Z : SampleSpace → β}
    {x y : X} [IsCentered x] [IsCentered y] (ind : Independent G Z)
    (hy : DependsOnVar y G) (hx : DependsOnVar x Z) (Λ : ℝ≥0) :
    lipschitzHeight Λ y ≤ lipschitzHeight Λ (y ∔ x) := by
  have cut : condProj G (y ∔ x) = y := by
    rw [coneAdd_comm]
    exact ind.symm.condProj_coneAdd_eq_right hx hy
  have le := lipschitzHeight_condProj_le (Λ := Λ) (T := 0) (Z := G) (y ∔ x)
  rwa [cut] at le

theorem projection_vanishes {α : Type} {R : SampleSpace → α} {x y : X}
    (back : condProj R (y ∔ x) = x) : condProj R y = 0 := by
  have le := conditional_displacement y x R
  rw [coneAdd_comm x,back,dist_self] at le
  exact CatZeroCone.norm_eq_zero.mp (le.antisymm (CatZeroCone.norm_nonneg _))

variable (X) in
theorem digit_envelope (v : V)
    {R T : SampleSpace → Unit → ZMod (v.p ^ 1)}
    (hr : Uniform R) (hu : Uniform T) (ind : Independent T R) {a : ℝ} (ha : 0 < a) :
    let B := boxRep (SplittingHoms.intCoordinates F Unit).basis (q := v.p ^ 1)
    let W := B ∘ R + (v.p ^ 1) • (B ∘ T)
    let f := fun _ : Unit => window 1 a (v.p * a)
    let C := SplittingHoms.intCoordinates F Unit
    let y := X.digitPoint f (C ∘ W)
    let x := info X R
    X.HasFullNorm f (C ∘ W) ∧ IsFinitelySupported y ∧ ⟪x,y⟫ = 0 ∧
      condProj R y = 0 ∧ condProj R (y ∔ x) = x ∧ ‖y‖ ^ 2 = Real.log v.p ∧
      HeightLE (y ∔ x) 0 ∧ (∀ Λ, lipschitzHeight Λ (y ∔ x) = 0) ∧
      dist y x = Real.sqrt (2 * Real.log v.p) ∧
      ∀ Λ : ℝ≥0, (Λ:ℝ) ≤ v.normalizedLogNorm * a * Real.sqrt (2 * Real.log v.p) →
        lipschitzHeight Λ y = (Λ:ℝ) * (Real.sqrt (2 * Real.log v.p) / 2) := by
  intro B W f C y x
  obtain ⟨full,ny,sum,orth,same⟩ := digit_over_residue X v hr hu ind ha
  have fin : IsFinitelySupported y := dependsOnVar_digitPoint.isFinitelySupported full.dependsOnFinite
  have eq : y ∔ x = info X T ∔ x := sum
  have back : condProj R (y ∔ x) = x := by
    rw [eq]
    exact ind.condProj_coneAdd_eq_right dependsOnVar_info dependsOnVar_info
  have hx : HeightLE x 0 := heightLE_info_zero R
  have total : HeightLE (y ∔ x) 0 := by
    rw [eq]
    simpa using (heightLE_info_zero (X := X) T).coneAdd hx
  have nx : ‖x‖ ^ 2 = Real.log v.p := by simpa [Nat.card_fun] using (hr.norm_info_sq (X := X))
  have distEq : dist y x = Real.sqrt (2 * Real.log v.p) := by
    have sq : dist y x ^ 2 = 2 * Real.log v.p := by
      rw [dist_sq_eq,CatZeroCone.inner_comm y x,show ⟪x,y⟫ = 0 from orth,show ‖y‖ ^ 2 = _ from ny,nx]
      ring
    rw [← sq,Real.sqrt_sq dist_nonneg]
  refine ⟨full,fin,orth,projection_vanishes back,back,ny,total,at_zero total,distEq,?_⟩
  intro Λ cap
  rw [← distEq] at cap ⊢
  exact exact_period_height v hx total ((sq_eq_sq₀ (CatZeroCone.norm_nonneg _)
    (CatZeroCone.norm_nonneg _)).mp (ny.trans nx.symm)) (same ⟨a,ha.le⟩ le_rfl) cap

end JetGeometry
