import PeriodGap

/-!
# A fresh variable for a generated point

Relabel the original point onto the even sites and the
new variable onto the odd sites. The two copies are
orthogonal on centered points. The conditional projection
onto the new variable therefore annihilates the old point.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)
local notation "path" => (fun u => ofConst U (X.filtration u) : _ → X)

theorem centered_orthogonal (x y : X) [IsCentered x] [IsCentered y] :
    ⟪Symmetry.copy 0 • x, Symmetry.copy 1 • y⟫ = 0 := by
  obtain ⟨u,lim,hu⟩ := exists_represents_copy (G := X) (ξ := x) IsCentered.mem 0
  obtain ⟨w,lim',hw⟩ := exists_represents_copy (G := X) (ξ := y) IsCentered.mem 1
  simpa [X.isConeEmbedding_reduce.map_inner,
    inner_copy_zero_copy_one_eq_zero (hu _).mem (hw _).mem,eq_comm] using
      lim.tendsto_inner lim'

theorem fresh_variable {α : Type} {E : SampleSpace → α} (finite : DependsOnFinite E)
    {p : ℝ≥0 → X} (hx : IsGeneratedPath path p) :
    ∃ j : LocalPerm, condProj (j • E) (p 1) = 0 ∧
      ∀ y : X, IsCentered y → DependsOnVar y (j • E) → ⟪p 1,y⟫ = 0 := by
  have mem : p 1 ∈ centeredPoints path := subset_closure ⟨p,hx,rfl⟩
  have : IsCentered (p 1) := ⟨mem⟩
  obtain ⟨I,hI⟩ := (hx.eventually_smul_eq 0 isSymmetryAction_ofConst).exists
  obtain ⟨J,hJ⟩ := (finite.eventually_smul_eq (indexCopy 1)).exists
  let g := relabelOn (indexCopy 0) I
  let h := relabelOn (indexCopy 1) J
  let j := g⁻¹ * h
  have even : g • p 1 = Symmetry.copy 0 • p 1 := hI
  have oddVar : h • E = E ∘ restrictCopy 1 := hJ
  have zero (y : X) (_cy : IsCentered y) (dy : DependsOnVar y (j • E)) :
      ⟪p 1,y⟫ = 0 := by
    let z := j⁻¹ • y
    have dz : DependsOnVar z E := by simpa [z] using dy.smul j⁻¹
    have odd : h • z = Symmetry.copy 1 • z :=
      (isSymmetryAction_ofConst (G := X)).smul_eq_copy finite oddVar z IsCentered.mem dz
    have eq : g • y = h • z := by simp [z,j,mul_smul]
    rw [← inner_group_smul g,even,eq,odd,centered_orthogonal]
  refine ⟨j,?_,zero⟩
  have eq := zero _ inferInstance (dependsOnVar_condProj (j • E) (p 1))
  simpa [inner_condProj_self] using eq

end JetGeometry
