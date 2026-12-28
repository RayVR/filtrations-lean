import RealizedPrices

/-!
# Finite sums of box degrees

The admissible height must be the same in every summand.
Each presentation contributes a signed pair of subspaces and
a constant determined by the matrix, the lattices and the box.
-/

noncomputable section
open NumberField Discrete ValuedModule GaussianModel GaussianModel.Definable
  FreeAbelianGroup AdelicModel RankModule Finset IsDedekindDomain Filter Topology
open scoped NNReal

namespace HeightGeometry.Prices

variable {K : Type} [Field K] [NumberField K] (J : Gaussian.LocalLogVolumeFamily K)

local notation "L₀" => (J.localLattices : GlobalLattices J.model)
local notation "D₀" => J.model.Definable

theorem finite_tests {I : Type*} [Fintype I] {A : I → Type*} {f : ∀ i, A i → ℝ}
    {g : I → ℝ} (high : ∀ i a, f i a ≤ g i)
    (near : ∀ i r, r < g i → ∃ a, r < f i a) (b : ℝ) :
    (∑ i, g i) ≤ b ↔ ∀ a : ∀ i, A i, (∑ i, f i (a i)) ≤ b := by
  refine ⟨fun h a => (sum_le_sum fun i _ => high i (a i)).trans h,fun cap => ?_⟩
  apply le_of_forall_pos_le_add
  intro ε pos
  let d := ε / ((Fintype.card I:ℝ)+1)
  have small : 0 < d := by unfold d; positivity
  choose a ha using fun i => near i (g i - d) (by linarith only [small])
  have le := sum_le_sum (s := univ) fun i _ => (ha i).le
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at le
  have eq : d * ((Fintype.card I:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [le,cap a,eq,small]

variable {ι I : Type} [Fintype ι] [Fintype I] {A : AdelicModel K} {S : A.M.Sub ι}

/-- Variation of the degree with the height. -/
def difference (P : A.Presentation S) : FreeAbelianGroup A.Definable := of P.kernel - of P.A

/-- The part of the degree that is unchanged. -/
def fixed (P : A.Presentation S) : ℝ := P.index - Real.log P.q * dim S

theorem presentation_sum {B : I → A.M.Sub ι} {l : ι → ℝ}
    (P : ∀ i, {P : A.Presentation (B i) // P.FitsIn l}) :
    ∑ i, (P i).1.deg =
      lift A.η (∑ i, difference (P i).1) + ∑ i, fixed (P i).1 := by
  rw [map_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [difference,map_sub,lift_apply_of,lift_apply_of,fixed,Presentation.deg]
  ring

variable {η₀ η : J.model.Definable → ℝ} (base : Allowed J.localLattices η₀)
  (h : Allowed J.localLattices η)

/-- Use a given presentation with another allowed height. -/
def changePrice {B : J.model.M.Sub ι} (P : (realize J base).Presentation B) :
    (realize J h).Presentation B := ⟨P.A,P.p,P.q,P.map_eq⟩

theorem box_sum_iff {B : I → J.model.M.Sub ι} (l : ι → ℝ)
    (inside : ∀ i, IsDefinableFrom J.model.steps (B i)) (b : ℝ) :
    (∑ i, (realize J h).boxDeg l (B i)) ≤ b ↔
    ∀ P : ∀ i, {P : (realize J base).Presentation (B i) // P.FitsIn l},
      lift η (∑ i, difference (P i).1) + ∑ i, fixed (P i).1 ≤ b := by
  let A (i : I) := {P : (realize J base).Presentation (B i) // P.FitsIn l}
  let f (i : I) (P : A i) := (changePrice J base h P.1).deg
  have high (i : I) (P : A i) : f i P ≤ (realize J h).boxDeg l (B i) :=
    Presentation.FitsIn.le_boxDeg (P := changePrice J base h P.1) (l := l) P.2
  have near (i : I) (r : ℝ) (hr : r < (realize J h).boxDeg l (B i)) :
      ∃ P, r < f i P := by
    have ne := nonempty_fitsIn (𝒜 := realize J h) (inside i) l
    unfold boxDeg at hr
    obtain ⟨⟨P,hP⟩,lt⟩ := exists_lt_of_lt_ciSup hr
    exact ⟨⟨changePrice J h base P,hP⟩,lt⟩
  rw [finite_tests high near]
  apply forall_congr'
  intro P
  let Q (i : I) : {P : (realize J h).Presentation (B i) // P.FitsIn l} :=
    ⟨changePrice J base h (P i).1,(P i).2⟩
  exact iff_of_eq (congrArg (fun w : ℝ => w ≤ b) (presentation_sum Q))

end HeightGeometry.Prices
