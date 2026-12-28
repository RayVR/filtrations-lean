import BundlePullback
import PencilTest

/-!
# An exact degree test for pullbacks

Fix one weight u. The sum of local degrees in direction u,
less the corresponding pairings with the constant, is at most
the geometric degree. Suppose one point accounts for that
entire degree. Each of its rational preimages then gives a
lower bound, with multiplicity, on the degree of the pullback.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration Filter
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}
  {Ω : LimitBundleFiltration A} {u : A} {φ : RationalMap F} {p : OnePoint F}

/-- One constant direction puts a common bound on the sum
over any number of distinct points and arbitrary weights. -/
theorem direction_bound (finite : Ω.HasFiniteDegree) (ν : I ↪ OnePoint F)
    (a : I → ℝ≥0) (u : A) :
    ∑ i, (localParabolicDegree (ν i) (a i • u) Ω - a i * ⟪Ω,const u⟫) ≤ Ω.degree := by
  have bound := parabolicDegree_le_inner_hnFiltration ν (a · • u) finite
  rw [parabolicDegree,hnFiltration_smul_eq_const_sum_smul,const_smul,
    CatZeroCone.inner_smul_right,NNReal.coe_sum,Finset.sum_mul] at bound
  rw [Finset.sum_sub_distrib]
  exact sub_le_comm.mp bound

/-- Pullback preserves the pairing with a constant even if the
weight u has no relation to a presentation of the filtration. -/
theorem pullback_constant_pairing (member : Ω ∈ hnClosure A)
    (esc : Tendsto φ cofinite cofinite) (u : A) :
    ⟪Ω.pullback φ,const u⟫ = ⟪Ω,const u⟫ := by
  let inst := (adelic_subcone A).catZeroCone
  have same : ⟪Ω.pullback φ,(const u).pullback φ⟫ = ⟪Ω,const u⟫ :=
    (pullback_embedding A esc).map_inner ⟨Ω,member⟩ ⟨const u,constant_mem u⟩
  rwa [pullback_const] at same

/-- A rational part of the fibre of a sharp test gives a lower
bound. The omitted preimages need not be rational. -/
theorem pole_degree_lower (member : Ω ∈ hnClosure A) (finite : Ω.HasFiniteDegree)
    (test : Ω.degree + ⟪Ω,const u⟫ ≤ localParabolicDegree p u Ω)
    (esc : Tendsto φ cofinite cofinite)
    (ν : I ↪ OnePoint F) (m : I → ℕ) (order : ∀ i, m i ≤ φ.multiplicity (ν i) p) :
    (∑ i, (m i : ℝ)) * Ω.degree ≤ (Ω.pullback φ).degree := by
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_)
    (direction_bound (finite.pullback φ) ν (fun i => (m i : ℝ≥0)) u)
  rw [pullback_constant_pairing member esc,NNReal.coe_natCast,le_sub_iff_add_le,← mul_add]
  exact (mul_le_mul_of_nonneg_left test (by positivity)).trans
    (mul_localParabolicDegree_le_pullback _ _ _ (order i))

/-- If all the multiplicity over the chosen point is rational,
pullback multiplies the geometric degree by the degree of the map. -/
theorem pole_degree (member : Ω ∈ hnClosure A) (finite : Ω.HasFiniteDegree)
    (test : Ω.degree + ⟪Ω,const u⟫ ≤ localParabolicDegree p u Ω)
    (esc : Tendsto φ cofinite cofinite)
    (ν : I ↪ OnePoint F) (m : I → ℕ) (order : ∀ i, m i ≤ φ.multiplicity (ν i) p)
    (count : ∑ i, m i = φ.degree) :
    (Ω.pullback φ).degree = φ.degree * Ω.degree := by
  refine (finite.degreeLE.pullback φ).degree_le.antisymm ?_
  simpa only [← Nat.cast_sum,count] using pole_degree_lower member finite test esc ν m order

end JetGeometry
