import IndependentCopies

/-!
# Approximate a copy by local permutations

The same net of local permutations works for all
centered points. Each permutation preserves the
zero-height locus. Closure gives the same conclusion
for each copy of a centered point of height zero.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open ParabolicBundle LimitBundleFiltration ValuedModule RealFiltration RankModule
open scoped NNReal RealInnerProductSpace Matrix
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)
open EntropyCone Metric
local notation "path" => (fun u => ofConst U (X.filtration u) : _ → X)
local notation "c₀" => (Symmetry.copy 0)
local notation "c₁" => (Symmetry.copy 1)

theorem centered_copy_limit (z : X) [IsCentered z] (i : Fin 2) :
    Tendsto (fun D => relabelOn (indexCopy i) D • z) atTop (𝓝 (Symmetry.copy i • z)) := by
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  have mem : z ∈ centeredPoints path := IsCentered.mem
  obtain ⟨w,⟨p,hp,rfl⟩,near⟩ := Metric.mem_closure_iff.mp mem (ε / 2) (half_pos pos)
  filter_upwards [hp.eventually_smul_eq i isSymmetryAction_ofConst] with D eq
  refine (dist_triangle _ (relabelOn (indexCopy i) D • p 1) _).trans_lt ?_
  rw [dist_smul,eq,dist_smul,dist_comm (p 1)]
  linarith only [near]

theorem copy_preserves_centering (z : X) [IsCentered z] (i : Fin 2) :
    IsCentered (Symmetry.copy i • z) := by
  refine ⟨show Symmetry.copy i • z ∈ centeredPoints path from ?_⟩
  exact isClosed_closure.mem_of_tendsto (centered_copy_limit z i)
    (.of_forall fun _ => IsCentered.mem)

theorem perm_height_zero {z : X} (hz : HeightLE z 0) (g : LocalPerm) :
    HeightLE (g • z) 0 := fun Λ =>
  (lipschitzHeight_localPerm_smul_le (T := 0) (g := g) (fun _ => rfl)).trans (hz Λ)

theorem copy_height_zero {z : X} [IsCentered z] (hz : HeightLE z 0) (i : Fin 2) :
    HeightLE (Symmetry.copy i • z) 0 :=
  (closed_zero X).mem_of_tendsto (centered_copy_limit z i)
    (.of_forall fun _ => perm_height_zero hz _)

theorem perm_contact (g : LocalPerm) (v : V) (z d : X) (t : ℝ≥0) :
    contact v (g • z) (g • d) t = contact v z d t := by
  rw [contact,contact,← smul_comm g t,pairing_localPerm_smul,inner_group_smul]

end JetGeometry
