import GraphFrames
import New.Lift.Height.Lipschitz

/-!
# A signed block in an arbitrary entropy cone

The positive and negative coordinates name disjoint blocks.
Their points are orthogonal by independence. The distance
between them is the norm of their signed difference.
-/

noncomputable section
open CatZeroCone ModP ModP.EntropyCone Discrete Discrete.PartitionProfile
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Entropy
variable (X : Type*) [CatZeroCone X] [EntropyCone X]
local notation "at₀(" x ")" => (point X (ofCoeffs x))
local notation "bits(" S ")" => (Finsupp.indicator S (fun _ _ => (1:ℝ)))

theorem block_size (S : Finset Site) :
    ‖point X (block 1 S)‖ ^ 2 = ∑ i ∈ S, Real.log (i.1:ℕ) := by
  classical
  have b : IsBalanced (id : Pattern S → Pattern S) := by
    refine ⟨Unit,fun _ => (),fun _ _ e => congrArg Prod.fst e,?_⟩
    rintro ⟨x,⟨⟩⟩
    exact ⟨x,rfl⟩
  rw [← info_pattern,norm_info_sq (dependsOnFinite_pattern _),
    show entropy (pattern S) = _ from (uniform_pattern S).entropy_comp id,b.entropy_eq]
  unfold Pattern
  rw [Fintype.card_pi,Nat.cast_prod,Real.log_prod (fun i _ => by positivity),← Finset.sum_attach S]
  apply Finset.sum_congr rfl
  intro i _
  simp [Discrete.Symbol,ZMod.card]

theorem difference (x y : Site →₀ ℝ) :
    dist at₀(x) at₀(y) = ‖at₀(x-y)‖ := by
  have e := point_add (X := X) (x-y) y
  rw [sub_add_cancel] at e
  rw [e,dist_coneAdd_self]

theorem signed_size {S T : Finset Site} (d : Disjoint S T) :
    ‖at₀(bits(S)-bits(T))‖ ^ 2 = ∑ i ∈ S ∪ T, Real.log (i.1:ℕ) := by
  have e := inner_eq_zero (X := X) (independent_pattern d)
    _ (point_mem_centered (block 1 S)) _ (point_mem_centered (block 1 T))
    dependsOnVar_block dependsOnVar_block
  rw [CatZeroCone.inner_def,block_size,block_size] at e
  rw [← difference,Finset.sum_union d]
  unfold block at e
  linarith only [e]

theorem signs (x : Site →₀ ℝ) (h : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) :
    ‖at₀(x)‖ ^ 2 = siteVariance x := by
  classical
  let S := x.support.filter fun i => x i = 1
  let T := x.support.filter fun i => x i = -1
  have d : Disjoint S T := Finset.disjoint_left.mpr fun i u v => by
    have l := (Finset.mem_filter.mp u).2
    have r := (Finset.mem_filter.mp v).2
    linarith
  have e : x = bits(S)-bits(T) := by
    ext i
    rcases h i with z|z|z <;>
      norm_num [S,T,Finsupp.indicator_apply,Finsupp.mem_support_iff,z]
  have u : S ∪ T = x.support := by
    ext i
    rcases h i with z|z|z <;> norm_num [S,T,Finsupp.mem_support_iff,z]
  conv_lhs => rw [e,signed_size X d,u]
  apply Finset.sum_congr rfl
  intro i hi
  rcases (h i).resolve_left (Finsupp.mem_support_iff.mp hi) with l|l <;> simp [l]

end HeightGeometry.Entropy
