import SplitRelation
import DivisibleRow

/-!
# A height inequality for the whole interval of complements

The three terms of the rank expression have coefficients
2, −1, −1. It vanishes at the top and bottom, so its
integral over a flag is an inner product difference.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice RealFiltration
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {X : AdelicModel F}
  {A C D S : X.M.Sub Unit}
open Tensor (mass)

local notation "J" => (Unit ⊕ Unit ⊕ Unit)
local notation "p" => (firstRow (𝓞 F))
local notation "q" => (secondRow (𝓞 F))
local notation "r" => (sumRow (𝓞 F))

variable (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D) (h : IsCompl A D) (g : IsCompl A C)

include ha hc hd h g in
theorem split_price :
    ∃ E : ℝ, ∀ (n : ℕ) (hn : 0 < n) (S : X.M.Sub Unit), IsDefinableFrom X.steps S →
      let Y := (splitScale h (n : F) (Nat.cast_ne_zero.mpr hn.ne')).app C
      X.boxDeg 0 S + Real.log n *
        (2 * dim (Y ⊓ S) - dim ((C ⊓ D) ⊓ S) - dim ((C ⊔ D) ⊓ S)) ≤ E := by
  let H := splitRelation A C D
  have hH := splitRelation_defined ha hc hd
  obtain ⟨B,ub⟩ : ∃ B, ∀ S : X.M.Sub Unit, X.boxDeg 0 S ≤ B :=
    X.bddAbove_boxDeg.imp fun _ => Set.forall_mem_range.mp
  obtain ⟨L,bound⟩ := relation_price X J
  refine ⟨L + B + 2 - X.boxDeg 0 H,?_⟩
  intro n hn S hs Y
  have lp : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  let W := H.infComap (sumRow F) S
  let T := H.mapSup (sumRow F) S
  have first : X.boxDeg 0 H + X.boxDeg 0 S ≤ X.boxDeg 0 W + X.boxDeg 0 T +
      1 * (dim T - dim S) + 1 := by
    have size : mass (r ()) ≤ Real.exp 1 := by
      simpa [sumRow,one_add_one_eq_two] using Real.exp_one_gt_two.le
    have law := row_bound X hH hs size
    rw [show (r).mapAlgebraMap F = sumRow F by simp [sumRow,fromCols_map]] at law
    exact law
  have cap : dim T ≤ 1 := by simpa using dim_mono (le_top (a := T))
  have paid := bound W (hH.infComap _ hs) p q (by simp [firstRow]) (by simp [secondRow]) n hn
  dsimp only at paid
  rw [residual_row,show (p).mapAlgebraMap F = firstRow F by simp [firstRow,fromCols_map],
    show (q).mapAlgebraMap F = secondRow F by simp [secondRow,fromCols_map]] at paid
  obtain ⟨one,two,three⟩ := splitRelation_ranks h g S (show (n:F) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne')
  have cost := mul_le_mul_of_nonneg_left
    (show 2 * dim (Y ⊓ S) - dim ((C ⊓ D) ⊓ S) - dim ((C ⊔ D) ⊓ S) ≤
      2 * dim (W.infKer (firstRow F - (n:F) • secondRow F)) -
      dim ((W.infKer (firstRow F - (n:F) • secondRow F)).infKer (firstRow F)) - dim W by
        linarith only [one,two,three]) lp
  linarith only [first,cap,CompleteMetricLattice.val_nonneg S,ub T,paid,cost]

end JetGeometry
