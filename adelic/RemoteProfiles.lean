import RemoteSites

/-!
# Local permutations fix rotated profiles on remote sites

Rotating duplicates the support. Neither copy meets the
given permutation. At nonpositive levels the two omitted
parts together require agreement on all initial sites.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Filter Set
open scoped NNReal
namespace HeightGeometry.Frame
variable (g : LocalPerm) (N : ℕ)
local notation "early" => (Set.ofPred (fun n : Site => Prod.snd n < 2*N))
local notation "shift" => (Function.Embedding.mk (fun i : ℕ => i + N) (fun _ _ h => Nat.add_right_cancel h))
local notation "off" => ((range (relabelSite shift))ᶜ)
local notation "back(" ω ")" => ((Subtype.val g⁻¹) ω)

variable (unchanged : ∀ (a : Fin 2) (ω : SampleSpace),
  relabel (Function.Embedding.mk (fun i : ℕ => i + N) (fun _ _ h => Nat.add_right_cancel h))
    (restrictCopy a ((Subtype.val g⁻¹) ω)) =
  relabel (Function.Embedding.mk (fun i : ℕ => i + N) (fun _ _ h => Nat.add_right_cancel h))
    (restrictCopy a ω))
  (kept : ∀ ω ω' : SampleSpace,
    sitePartition {n : Site | n.2 < 2*N} ((Subtype.val g⁻¹) ω) ((Subtype.val g⁻¹) ω') ↔
    sitePartition {n : Site | n.2 < 2*N} ω ω')
local notation "moved(" D ")" => (relabelOn shift D)
local notation "rotate(" c ")" => (Symmetry.rotation c)

include unchanged kept

theorem remote_rotation (c : UnitPair) (x : PartitionProfile) :
    ∀ᶠ D in atTop, g • rotate(c) • moved(D) • x = rotate(c) • moved(D) • x := by
  filter_upwards [eventually_all.2 fun a : Fin 2 => (c a • x).eventually_exists_rel_pattern]
    with D h
  choose r e using h
  ext t ω ω'
  let y (a : Fin 2) (z : SampleSpace) := relabel shift (restrictCopy a z)
  have rule (v w : SampleSpace) :
      (rotate(c) • moved(D) • x) t v w ↔
      (∀ a, r a t (pattern D (y a v)) (pattern D (y a w)) ∧
        (t ≤ 0 → sitePartition Dᶜ (y a v) (y a w))) ∧
        (t ≤ 0 → sitePartition early v w) := by
    rw [rotation_smul_iff,← initial_copies]
    have swap : (t ≤ 0 → ∀ a, sitePartition off (restrictCopy a v) (restrictCopy a w)) ↔
        ∀ a, t ≤ 0 → sitePartition off (restrictCopy a v) (restrictCopy a w) :=
      ⟨fun h a s => h s a,fun h s a => h a s⟩
    rw [swap,← forall_and]
    refine forall_congr' fun a => ?_
    rw [← localPerm_nnreal_smul_comm moved(D) (c a) x,smul_iff,e a,pattern_relabelOn_inv,
      pattern_relabelOn_inv,sitePartition_relabelOn_inv,imp_and,← and_assoc]
  have k (z : SampleSpace) (a : Fin 2) : y a back(z) = y a z := unchanged a z
  rw [smul_iff,rule,rule]
  have last : sitePartition early back(ω) back(ω') ↔ sitePartition early ω ω' := kept ω ω'
  simp only [k,last]

end HeightGeometry.Frame
