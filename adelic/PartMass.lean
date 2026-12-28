import FixedGeometry
import VarianceMap

/-!
# Dimension on a set of variances

The dimension of the part of a subspace on a Borel set
is additive and bounded by the mass times the number of
coordinates. On each set, rank and nullity still add.
-/

noncomputable section
open NumberField RankModule ValuedModule ValuedLattice MetricLattice
  CompleteMetricLattice Filter Topology Discrete Discrete.PartitionProfile
  Gaussian Set
open MeasureTheory
open scoped NNReal
namespace HeightGeometry.Frame
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  {I J : Type} [Fintype I] [Fintype J]
local notation "G" => (AdelicModel.toGaussianModel A)
local notation "Act(" g ")" => (GaussianModel.action G (Symmetry.ofLocalPerm g))
local notation "C(" i ")" => (GaussianModel.action G (Symmetry.copy i))
local notation "apply₀(" f "," X ")" => (ValuedModule.Reduction.app (Hom.toReduction f) X)
local notation "L(" g "," X ")" => apply₀(Act(g),X)
local notation "ι(" i "," X ")" => apply₀(C(i),X)
local notation "W" => (A.M.Sub Unit)
local notation "Vec" => (Site →₀ ℝ)
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration G (ofCoeffs u)) t)

variable {K : Type} [Fintype K] (ρ : ProbabilityMeasure ℝ≥0)
  {Z : Set ℝ≥0 → A.M.Sub Unit}
  (events : ∀ S, MeasurableSet S →
    (∀ g : LocalPerm, (A.action (Symmetry.ofLocalPerm g)).app (Z S) = Z S) ∧
    dim (Z S) = (ρ : Measure ℝ≥0).real S ∧ IsCompl (Z S) (Z Sᶜ))
  (meet : ∀ S B, MeasurableSet S → MeasurableSet B → Z (S ∩ B) = Z S ⊓ Z B)
local notation "μ" => (ρ : Measure ℝ≥0)
local notation "part(" U "," X ")" => (U ⊓ ValuedModule.Sub.pow X _)
local notation "mass(" U "," S ")" => (dim part(U,(Z S)))
variable (U : A.M.Sub I) (V : A.M.Sub J)

include events

theorem variance_univ : Z univ = ⊤ := by
  apply eq_of_le_of_val_le le_top
  change dim _ ≤ dim (Z univ)
  rw [(events univ .univ).2.1]
  simp

theorem part_mass_bound (S) (s : MeasurableSet S) :
    0 ≤ mass(U,S) ∧ mass(U,S) ≤ Fintype.card I * Measure.real μ S := by
  exact ⟨val_nonneg _,(dim_mono inf_le_right).trans
    (by rw [dim_pow,(events S s).2.1])⟩

theorem part_mass_sum (S) (s : MeasurableSet S) : mass(U,S) + mass(U,(Sᶜ)) = dim U :=
  (split_iff (events S s).2.2.inf_eq_bot U).mpr
    (invariant_split A (events S s).1 (events Sᶜ s.compl).1 (events S s).2.2 U)

include meet in
theorem part_mass_add (S B) (s : MeasurableSet S) (b : MeasurableSet B)
    (d : Disjoint S B) : mass(U,(S ∪ B)) = mass(U,S) + mass(U,B) := by
  have h := part_mass_sum A ρ events part(U,(Z (S ∪ B))) S s
  rw [inf_assoc,Tower.pow_inf,← meet _ _ (s.union b) s,
    inf_assoc,Tower.pow_inf,← meet _ _ (s.union b) s.compl,
    inter_eq_self_of_subset_right subset_union_left,
    show (S ∪ B) ∩ Sᶜ = B from by
      have k := disjoint_left.mp d
      ext x
      simp only [mem_inter_iff,mem_union,mem_compl_iff]
      exact ⟨fun h => h.1.resolve_left h.2,fun x => ⟨Or.inr x,fun y => k y x⟩⟩] at h
  exact h.symm

theorem part_mass_rank (p : Matrix J I F) (S) (s : MeasurableSet S) :
    mass(U,S) + mass(V,S) = mass((U.mapSup p V),S) + mass((U.infComap p V),S) := by
  have e (X : A.M.Sub I) (Y : A.M.Sub J) :
      dim (X.mapSup p Y) + dim (X.infComap p Y) = dim X + dim Y :=
    val_mapSup_add_val_infComap X p Y
  exact le_antisymm (part_modular _ _ _ _) (by
    linarith only [e U V,part_modular U V p (Z Sᶜ),part_mass_sum A ρ events U S s,
      part_mass_sum A ρ events V S s,part_mass_sum A ρ events (U.mapSup p V) S s,
      part_mass_sum A ρ events (U.infComap p V) S s])

end HeightGeometry.Frame
