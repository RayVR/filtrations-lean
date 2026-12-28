import New.Model.Gaussian.Profile.Copies

/-!
# Two copies beyond the support of a local permutation

Move a block past the finite set on which the permutation
acts. Both copies of the block then avoid that set. The
joint agreement condition on all omitted sites is unchanged.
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

theorem initial_sites (n : Site) : n ∈ off ↔ n.2 < N := by
  constructor
  · intro h
    by_contra! a
    exact h ⟨(n.1,n.2 - N),Prod.ext rfl (Nat.sub_add_cancel a)⟩
  rintro e ⟨⟨q,i⟩,rfl⟩
  change i + N < N at e
  omega

theorem initial_copies (ω ω' : SampleSpace) :
    (∀ a : Fin 2, sitePartition off (restrictCopy a ω) (restrictCopy a ω')) ↔
      sitePartition early ω ω' := by
  rw [sitePartition_iff,forall_site]
  refine forall_congr' fun a => ?_
  rw [sitePartition_iff]
  refine forall_congr' fun n => ?_
  have t : n ∈ off ↔ siteCopy a n ∈ early := by
    rw [initial_sites]
    change n.2 < N ↔ 2 * n.2 + a.val < 2 * N
    omega
  rw [t]
  rfl

theorem outside_support :
    ∃ N : ℕ, (∀ (a : Fin 2) (ω : SampleSpace),
      relabel (Function.Embedding.mk (fun i : ℕ => i + N) (fun _ _ h => Nat.add_right_cancel h))
        (restrictCopy a back(ω)) =
      relabel (Function.Embedding.mk (fun i : ℕ => i + N) (fun _ _ h => Nat.add_right_cancel h))
        (restrictCopy a ω)) ∧
      ∀ ω ω' : SampleSpace,
        sitePartition {n : Site | n.2 < 2*N} back(ω) back(ω') ↔
        sitePartition {n : Site | n.2 < 2*N} ω ω' := by
  obtain ⟨I,h⟩ := (g⁻¹).eventually_mem_localPermsOn.exists
  let N := I.sup Prod.snd + 1
  have small (n : Site) (i : n ∈ I) : n.2 < 2*N := by
    have a : n.2 ≤ I.sup Prod.snd := Finset.le_sup i
    unfold N
    omega
  refine ⟨N,fun a ω => funext fun n => ?_,fun ω ω' => ?_⟩
  · apply apply_eq_of_mem_localPermsOn h
    intro i
    have e := small _ i
    change 2 * (n.2 + N) + a.val < 2*N at e
    omega
  obtain ⟨e,m⟩ := exists_pattern_apply h
  rw [sitePartition_iff,sitePartition_iff]
  have both : pattern I back(ω) = pattern I back(ω') ↔ pattern I ω = pattern I ω' := by
    rw [m,m,e.apply_eq_iff_eq]
  constructor
  · intro k n r
    by_cases i : n ∈ I
    · exact congrFun (both.mp (funext fun j => k j (small j j.2))) ⟨n,i⟩
    simpa only [apply_eq_of_mem_localPermsOn h _ _ i] using k n r
  intro k n r
  by_cases i : n ∈ I
  · exact congrFun (both.mpr (funext fun j => k j (small j j.2))) ⟨n,i⟩
  rw [apply_eq_of_mem_localPermsOn h _ _ i,apply_eq_of_mem_localPermsOn h _ _ i]
  exact k n r

end HeightGeometry.Frame
