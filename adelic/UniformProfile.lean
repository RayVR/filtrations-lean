import FlagAngles

/-!
# The profile of a uniform observation

Below zero the partition reveals everything. From zero
(excluded) through one it reveals precisely the observation.
Above one it is trivial. The resulting profile depends only
on the fibres.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Set Filter
  RankModule RealFiltration CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Observations
variable {A B C : Type} {X : SampleSpace → A} {Y : SampleSpace → B}
  {Z : SampleSpace → C} {I J : Finset Site} {g : LocalPerm}

theorem visible (g : LocalPerm) (I : Finset Site) (t : ℝ) (ω ζ : SampleSpace) :
    (g • block 1 I) t ω ζ ↔
      (t ≤ 1 → (g • pattern I) ω = (g • pattern I) ζ) ∧ (t ≤ 0 → ω = ζ) := by
  rw [smul_iff,block_iff]
  constructor
  · rintro ⟨l,r⟩
    refine ⟨l,fun low => (g⁻¹).val.injective ?_⟩
    funext i
    by_cases hi : i ∈ I
    · exact congrFun (l (low.trans zero_le_one)) ⟨i,hi⟩
    exact sitePartition_iff.mp (r low) i hi
  exact fun h => ⟨h.1,fun low => by rw [h.2 low]⟩

theorem same_block {k : LocalPerm}
    (eq : Setoid.ker (g • pattern I) = Setoid.ker (k • pattern J)) :
    g • block 1 I = k • block 1 J := by
  apply PartitionProfile.ext
  funext t
  apply Setoid.ext
  intro ω ζ
  rw [visible,visible]
  exact and_congr (imp_congr_right fun _ => ⟨fun h => eq.le h,fun h => eq.ge h⟩) Iff.rfl

def observe (h : Uniform X) : PartitionProfile :=
  let ex := h.exists_ker_eq_ker_smul
  ex.choose • block 1 ex.choose_spec.choose

theorem observe_block (h : Uniform X)
    (eq : Setoid.ker X = Setoid.ker (g • pattern I)) :
    observe h = g • block 1 I :=
  same_block (h.exists_ker_eq_ker_smul.choose_spec.choose_spec.symm.trans eq)

theorem observe_eq (hx : Uniform X) (hy : Uniform Y) (eq : Setoid.ker X = Setoid.ker Y) :
    observe hx = observe hy :=
  same_block (hx.exists_ker_eq_ker_smul.choose_spec.choose_spec.symm.trans
    (eq.trans hy.exists_ker_eq_ker_smul.choose_spec.choose_spec))

theorem pair_kernel (h : Setoid.ker X = Setoid.ker (g • pattern I))
    (k : Setoid.ker Y = Setoid.ker (g • pattern J)) :
    Setoid.ker (pair X Y) = Setoid.ker (g • pattern (I ∪ J)) := by
  apply Setoid.ext
  intro ω ζ
  change (X ω,Y ω) = (X ζ,Y ζ) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨l,r⟩
    change pattern (I ∪ J) _ = pattern (I ∪ J) _
    funext i
    rcases Finset.mem_union.mp i.2 with hi|hi
    · exact congrFun (show (g • pattern I) ω = (g • pattern I) ζ from h.le l) ⟨i,hi⟩
    exact congrFun (show (g • pattern J) ω = (g • pattern J) ζ from k.le r) ⟨i,hi⟩
  intro e
  change (g • pattern (I ∪ J)) ω = (g • pattern (I ∪ J)) ζ at e
  refine ⟨h.ge ?_,k.ge ?_⟩
  · exact funext fun i => congrFun e ⟨i,Finset.mem_union_left _ i.2⟩
  exact funext fun i => congrFun e ⟨i,Finset.mem_union_right _ i.2⟩

end HeightGeometry.Observations
