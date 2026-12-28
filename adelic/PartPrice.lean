import StepHeight
import PartDimension

/-!
# Price a central summand separately

Nonnegative weights with sufficiently small total give another
admissible height. The bound on steps supplies all the margin
that the proof uses.
-/

noncomputable section
open NumberField ValuedModule RankModule Matrix Discrete Gaussian
open GaussianModel.Definable GlobalLattices
open scoped NNReal
namespace HeightGeometry.Prices
variable {K : Type} [Field K] [NumberField K] {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
  {G : GaussianModel K} {X Y : T → G.M.Sub Unit}
  (away : ∀ i, X i ⊓ Y i = ⊥)
  (parts : ∀ i, ∀ {H : Type} [Fintype H] (U : G.M.Sub H),
    (U ⊓ (X i).pow H) ⊔ (U ⊓ (Y i).pow H) = U)
  (fixed : ∀ i, ∀ g : LocalPerm, (G.action (PartitionProfile.Symmetry.ofLocalPerm g)).app (X i) = X i)
local notation "part(" U "," X ")" => (U ⊓ Sub.pow X _)
local notation "rank(" U "," X ")" => (dim part(U,X))
variable (u : T → ℝ)
local notation "W(" u "," U ")" => (∑ i : T, u i * rank(U,(X i)))
local notation "bump(" u "," A ")" => W(u,(GaussianModel.Definable.sub A))
variable {L : GlobalLattices G} {η : G.Definable → ℝ} {b : ℝ}
  (ok : Allowed L η)
  (room : ∀ {H : Type} [Fintype H] (V : H → G.steps),
    η (box V) ≤ Fintype.card H*(Real.log 2-b))
  (pos : ∀ i, 0 ≤ u i) (small : ∑ i, u i ≤ b)

omit [NumberField K] in
include pos small in
theorem part_cost (U : G.M.Sub I) :
    0 ≤ W(u,U) ∧ W(u,U) ≤ b * dim U := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (pos i) (part_bounds U _).1,?_⟩
  have d : 0 ≤ dim U := dim_bot.symm.le.trans (dim_mono bot_le)
  apply le_trans _ (mul_le_mul_of_nonneg_right small d)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (part_bounds U _).2 (pos i)

omit [NumberField K] in
include parts away in
theorem cost_nullity (U : G.M.Sub I) (p : Matrix J I K) :
    W(u,(U.map p)) + W(u,(U.infKer p)) = W(u,U) := by
  simp only [← Finset.sum_add_distrib,← mul_add]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (u i * ·) (part_nullity (away i) (parts i) U p)

omit [NumberField K] in
theorem cost_sum (A B : G.Definable) :
    bump(u,(A.directSum B)) = bump(u,A) + bump(u,B) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (congrArg (u i * ·)
    (part_sum A.sub B.sub (X i))).trans (mul_add ..)

include parts away fixed ok room pos small in
theorem central_price :
    Allowed L (fun A => η A + bump(u,A)) := by
  have add (A B : G.Definable) :
      η (A.directSum B) + bump(u,(A.directSum B)) = η A + bump(u,A) + (η B + bump(u,B)) := by
    rw [ok.2.1,cost_sum]
    ring
  refine ⟨?_,add,?_⟩
  · intro A B t h
    dsimp only
    induction h with
    | trans _ _ a z => linarith only [a,z]
    | @box H _ A V =>
      rw [add]
      have e : dim (box V).sub ≤ (Fintype.card H:ℝ) :=
        (dim_mono le_top).trans_eq dim_top
      have pb := (Finset.sum_nonneg (s := Finset.univ) fun i _ => pos i).trans small
      have bound := ((part_cost (X := X) u pos small (box V).sub).2.trans (mul_le_mul_of_nonneg_left e pb))
      exact add_le_add_right (by linarith only [room V,bound]) _
    | @infKer H _ A p s n =>
      have le : bump(u,(A.infKer p)) ≤ bump(u,A) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (dim_mono (inf_le_inf_right _ (Sub.infComap_le_left ..))) (pos i)
      linarith only [le,ok.1 _ _ _ (Builds.infKer (B := A) p s n)]
    | @map A B f eq =>
      have a := cost_nullity away parts u A.sub (selectionMatrix K f)
      rw [← eq] at a
      have l := (part_cost (X := X) u pos small (A.sub.infKer (selectionMatrix K f))).1
      linarith only [a,l,ok.1 _ _ _ (.map f eq)]
  intro g A
  dsimp only
  rw [ok.2.2]
  exact congrArg (η A + ·) (Finset.sum_congr rfl fun i _ =>
    congrArg (u i * ·) (part_fixed (fixed i) A g))

end HeightGeometry.Prices
