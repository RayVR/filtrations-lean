import ScaledSections

/-!
# Blocks of sections for several affine charts

For each chart take a block of e coefficients. The d-th column
uses degree d in that chart and a factor of degree e for every
other chart. The extra denominator power e-d kills a block
when its chart goes to infinity. For e a power of the size of
the residue field, the other factors survive at every rational
direction. This includes the direction at infinity.
-/
noncomputable section
open Polynomial ParabolicBundle RankModule ValuedModule MetricLattice Subbundle Filter Topology Matrix
namespace JetGeometry

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R S : Type} [CommRing R] [CommRing S] {e : ℕ}

/-- A homogeneous polynomial of degree e without a zero on the residue projective line
when e > 1 is a power of the size of the residue field. -/
def directionForm (e : ℕ) (x y : R) := x ^ e - x * y ^ (e-1) + y ^ e

/-- The column for one monomial in one chart. -/
def chartColumn (e : ℕ) (x y : ι → R) (p : ι × Fin e) : R :=
  y p.1 ^ (e-p.2.val) * x p.1 ^ p.2.val *
    ∏ j ∈ Finset.univ.erase p.1, directionForm e (x j) (y j)

theorem map_column (f : R →+* S) (x y : ι → R) (p : ι × Fin e) :
    f (chartColumn e x y p) = chartColumn e (fun j => f (x j)) (fun j => f (y j)) p := by
  simp [chartColumn,directionForm,map_prod]

theorem column_scale (he : 0 < e) (x w : ι → R) (p : ι × Fin e) :
    chartColumn e (fun j => w j * x j) w p =
      (∏ j, w j ^ e) * chartColumn e x (fun _ => 1) p := by
  have hom (a b : R) : directionForm e (b*a) b = b ^ e * directionForm e a 1 := by
    unfold directionForm
    rw [mul_pow,one_pow,one_pow, mul_right_comm b a, ← pow_succ', Nat.sub_add_cancel he]
    ring
  have single : w p.1 ^ (e-p.2.val) * (w p.1 * x p.1) ^ p.2.val =
      w p.1 ^ e * x p.1 ^ p.2.val := by
    rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel p.2.isLt.le]
  unfold chartColumn
  simp only [hom,single,one_pow,one_mul,Finset.prod_mul_distrib]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => w j ^ e) (Finset.mem_univ p.1)]
  ring

/-- The columns fit in the original space of polynomials. -/
theorem column_degree (x : ι → R[X]) (w : ι → R) (p : ι × Fin e)
    (lin : ∀ j, (x j).natDegree ≤ 1) :
    (chartColumn e x (fun j => C (w j)) p).natDegree < Fintype.card ι * e := by
  have he : 1 ≤ e := p.2.val.zero_le.trans_lt p.2.isLt
  have pow (j : ι) (d : ℕ) : ((x j)^d).natDegree ≤ d :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left d (lin j)).trans_eq (mul_one d))
  have dir (j : ι) : (directionForm e (x j) (C (w j))).natDegree ≤ e := by
    unfold directionForm
    rw [← map_pow C,← map_pow C]
    apply (natDegree_add_le ..).trans
    apply max_le _ (by simp only [natDegree_C,Nat.zero_le])
    apply (natDegree_sub_le ..).trans
    exact max_le (pow j e) ((natDegree_mul_C_le ..).trans ((lin j).trans he))
  have cnt := Finset.card_erase_add_one (s := Finset.univ) (Finset.mem_univ p.1)
  unfold chartColumn
  apply lt_of_le_of_lt natDegree_mul_le
  rw [← map_pow]
  apply lt_of_le_of_lt (Nat.add_le_add ((natDegree_C_mul_le ..).trans (pow p.1 p.2.val))
    ((natDegree_prod_le ..).trans (Finset.sum_le_sum fun j _ => dir j)))
  rw [Finset.sum_const,smul_eq_mul,← Finset.card_univ,← cnt,add_mul,one_mul,add_comm]
  exact Nat.add_lt_add_left p.2.isLt _

/-- The rectangular matrix from the blocks to monomial coefficients. -/
def columnMatrix (e : ℕ) (u v w : ι → R) : Matrix (Fin (Fintype.card ι * e)) (ι × Fin e) R :=
  Matrix.of fun i p =>
    (chartColumn e (fun j => C (u j) * X + C (v j)) (fun j => C (w j)) p).coeff i.val

theorem columnMatrix_map (f : R →+* S) (e : ℕ) (u v w : ι → R) :
    (columnMatrix e u v w).map f = columnMatrix e (f ∘ u) (f ∘ v) (f ∘ w) := by
  ext i p
  unfold columnMatrix
  simp only [Matrix.map_apply,of_apply,← coeff_map]
  apply congrArg (fun P : S[X] => P.coeff i.val)
  refine (map_column (mapRingHom f) (fun j => C (u j) * X + C (v j))
    (fun j => C (w j)) p).trans ?_
  simp

theorem eval_columns (e : ℕ) (u v w : ι → R) (s : R) (p : ι × Fin e) :
    (jetRow (.some s) (Fintype.card ι * e) 0 * columnMatrix e u v w) () p =
      chartColumn e (fun j => u j*s + v j) w p := by
  let x (j : ι) := C (u j) * X + C (v j)
  let z := chartColumn e x (fun j => C (w j)) p
  have lin (j) : (x j).natDegree ≤ 1 := (natDegree_add_le (C (u j) * X) (C (v j))).trans
    (max_le ((natDegree_C_mul_le (u j) X).trans natDegree_X_le) (by simp))
  have full : z.natDegree < Fintype.card ι * e := column_degree x w p lin
  have eq : z.eval s = chartColumn e (fun j => u j*s + v j) w p :=
    (map_column (evalRingHom s) x (fun j => C (w j)) p).trans (by simp [x])
  rw [← eq,eval_eq_sum_range' full,← Fin.sum_univ_eq_sum_range,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  simp [jetRow_apply,coeff_zero_eq_eval_zero,columnMatrix,z,x]

end JetGeometry
