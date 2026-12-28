import WeightedFlags
import SiteBlock

/-!
# A profile for a weighted flag

The event observed at level t is the restriction of a
linear form to the level subspace. For t ≤ 0 the event
also records the symbols outside the block. This
description does not depend on an adapted basis.
-/

noncomputable section
open Set Module Discrete Discrete.PartitionProfile

namespace HeightGeometry.Flags
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
  {S : Finset Site}
  (e : ∀ i : S, Discrete.Symbol i.val ≃ k)
  (α : Pattern S ≃ (V →ₗ[k] k))

def agrees (F : Flag S k V) (t : ℝ) (ω ζ : SampleSpace) : Prop :=
  F.val t ≤ LinearMap.ker (α (pattern S ω) - α (pattern S ζ)) ∧
    (t ≤ 0 → sitePartition (S : Set Site)ᶜ ω ζ)

theorem agrees_iff (b : Basis S k V) (x : S → ℝ) (t : ℝ) (ω ζ : SampleSpace) :
    ((changeBasis e α b • ofCoeffs (weights x)).partitionAt t) ω ζ ↔
      agrees α (flag b x) t ω ζ := by
  have sub : (weights x).support ⊆ S := Finsupp.support_indicator_subset S _
  rw [smul_iff,ofCoeffs_iff_of_subset sub,agrees]
  apply and_congr
  · change _ ↔ levels b x t ≤ _
    rw [levels,Submodule.span_le,Set.image_subset_iff]
    apply forall_congr'
    intro i
    change (t ≤ weights x i.val → _) ↔
      (t ≤ x i → b i ∈ LinearMap.ker (α (pattern S ω) - α (pattern S ζ)))
    rw [weights_in,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,
      ← (e i).injective.eq_iff,
      pattern_basis,pattern_basis]
  simp only [sitePartition_iff,Set.mem_compl_iff,Finset.mem_coe]
  exact imp_congr_right fun _ => forall_congr' fun i =>
    imp_congr_right fun hi => by rw [basis_out e α b ω i hi,basis_out e α b ζ i hi]

include e in
theorem realizes (F : Flag S k V) :
    ∃ p : PartitionProfile, ∀ t ω ζ, p.partitionAt t ω ζ ↔ agrees α F t ω ζ := by
  obtain ⟨_,b,x,rfl⟩ := F
  exact ⟨_,agrees_iff e α b x⟩

def profile (F : Flag S k V) : PartitionProfile := (realizes e α F).choose

theorem profile_flag (b : Basis S k V) (x : S → ℝ) :
    profile e α (flag b x) = changeBasis e α b • ofCoeffs (weights x) := by
  apply PartitionProfile.ext
  funext t
  apply Setoid.ext
  intro ω ζ
  exact ((realizes e α (flag b x)).choose_spec t ω ζ).trans (agrees_iff e α b x t ω ζ).symm

end HeightGeometry.Flags
