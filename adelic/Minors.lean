import Radical
import TangentLimit
import Lib.Valuation.Basic

/-!
# Simultaneous integral representatives of logarithmic minors

At each prime the pole parts of all columns lie on one line.
Thus a single factor of that prime clears every determinant, in
every dimension. The archimedean bound follows from the ultrametric
growth rate at the chosen scale.
-/

noncomputable section

open Real Filter Hyperrat Set UniqueFactorizationMonoid NumberField LogTangent FunctionField
open scoped NNReal

namespace ArithmeticLine

variable {ι κ σ : Type} [Fintype κ] [Fintype σ] [DecidableEq σ] {U : Ultrafilter ι} {L : U.Scale}
local notation "A" => (integers L)
local notation "B" => (lowIntegers L)
local notation "K" => (Hyperrat L)

/-- A single radical clears a determinant of any size.
All entries are integral away from the indicated primes. -/
private theorem clear_minor {m : ℤ} (nz : m ≠ 0)
    {x : κ → ℚ} {v : σ → κ → ℚ}
    (away : ∀ j, IsIntegral ℤ ((m : ℚ) * x j) ∧ IsIntegral ℤ ((m : ℚ) / x j))
    (ne : ∀ j, x j ≠ 0)
    (poles : ∀ b, v b / x ∈ (logTangentNorm x).lattice) (I : σ → κ) :
    IsIntegral ℤ (((radical m : ℤ) : ℚ) *
      (Matrix.of fun i b => v b (I i) / x (I i)).det) := by
  let r := ((radical m : ℤ) : ℚ)
  obtain ⟨n,h⟩ := (exists_dvd_pow_iff_radical_dvd nz).mpr (dvd_refl _)
  obtain ⟨c,hc⟩ := h
  apply Place.isIntegral_iff_abs_finite_le_one.mpr
  intro p
  let w := Place.finite p
  let T : Matrix σ σ ℚ := Matrix.of fun i b => v b (I i) / x (I i)
  have int (a : ℤ) : w.abs (a : ℚ) ≤ 1 :=
    Place.isIntegral_iff_abs_finite_le_one.mp (isIntegral_intCast _) p
  have bound (R : ℝ) (one : 1 ≤ R) (le : ∀ i b, w.abs (T i b) ≤ R) : w.abs T.det ≤ R := by
    choose k _ hk using fun b => logTangentNorm_le_iff.mp (poles b p)
    apply (Place.isNonarchimedean_abs_finite p).apply_det_le_of_sub_mul
      (ρ := fun i => (w.ord (x (I i)) : ℚ)) (c := k) one _ le
    intro i b
    rw [mul_comm]
    exact hk b (I i)
  change w.abs (r*T.det) ≤ 1
  rw [map_mul]
  rcases (int (radical m)).lt_or_eq with low|unit
  · have le : w.abs T.det ≤ exp w.valueGroupStep := by
      apply bound _ (one_le_exp w.valueGroupStep_nonneg)
      intro i b
      change w.abs ((v b / x) (I i)) ≤ _
      grw [abs_le_exp_valueGroupStep_mul_logTangentNorm (x := x),poles b p,mul_one]
    grw [w.abs_le_exp_neg_valueGroupStep low,le,← exp_add]
    simp
  have hm : w.abs (m : ℚ) ≤ 1 := int m
  -- A power of the radical is a multiple of m. At a unit of the
  -- radical, m must also be a unit.
  have mu : w.abs (m : ℚ) = 1 := by
    refine hm.antisymm ?_
    have eq : r^n = (m : ℚ)*(c : ℚ) := by unfold r; exact_mod_cast hc
    have ur : w.abs r = 1 := unit
    calc 1 = w.abs (r^n) := by rw [map_pow,ur,one_pow]
         _ = w.abs (m : ℚ) * w.abs (c : ℚ) := by rw [eq,map_mul]
         _ ≤ w.abs (m : ℚ) := mul_le_of_le_one_right (by positivity) (int c)
  have units (j : κ) : w.abs (x j) = 1 := by
    have hi : w.abs ((m : ℚ) * x j) ≤ 1 :=
      Place.isIntegral_iff_abs_finite_le_one.mp (away j).1 p
    have hj : w.abs ((m : ℚ) / x j) ≤ 1 :=
      Place.isIntegral_iff_abs_finite_le_one.mp (away j).2 p
    rw [map_mul,mu,one_mul] at hi
    rw [map_div₀,mu,div_le_iff₀ (w.abs.pos (ne j)),one_mul] at hj
    exact le_antisymm hi hj
  rw [show w.abs r = 1 from unit,one_mul]
  apply bound _ le_rfl
  intro i b
  change w.abs ((v b / x) (I i)) ≤ _
  grw [abs_le_exp_abs_log_mul_logTangentNorm (x := x),poles b p]
  simp [units]

variable {k : IntermediateField ℚ (Hyperrat L)} {y : κ → Hyperrat L}
    {δ : σ → Derivation k (Hyperrat L) (Hyperrat L)}
    {x r : integers L} {n : ι → ℤ}

/-- The archimedean bound is one for every logarithmic minor.
The growth valuation is nonarchimedean after rescaling. -/
theorem minor_growth (short : ∀ b, ShortAt y (δ b ∘ y)) (I : σ → κ) :
    growthRate (logJacobian δ (y ∘ I)) ≤ 1 := by
  let O := (growthRate (L := L)).integer
  have mem (i b) : δ b (y (I i)) / y (I i) ∈ O := by
    change growthRate _ ≤ 1
    rw [map_div₀]
    exact div_le_one_of_le₀ ((short b).growth (I i)) zero_le
  let T : Matrix σ σ O := Matrix.of fun i b => ⟨_,mem i b⟩
  have e : (T.det : K) = logJacobian δ (y ∘ I) := O.subtype.map_det T
  rw [← e]
  exact T.det.2

/-- For rational germs with numerators and denominators supported on x,
the radical of x clears all minors simultaneously. -/
theorem minor_integral (hn : ↑(fun i => (n i : ℚ)) = (x : Hyperrat L).val)
    (nx : x ≠ 0) (hr : ↑(fun i => ((radical (n i) : ℤ) : ℚ)) = (r : Hyperrat L).val)
    (ne : ∀ j, y j ≠ 0)
    (support : ∀ j, (x : K) * y j ∈ A ∧ (x : K) / y j ∈ A)
    (short : ∀ b, ShortAt y (δ b ∘ y)) (I : σ → κ) :
    (r : K) * logJacobian δ (y ∘ I) ∈ A := by
  have away : ∀ᶠ i in U, ∀ j, IsIntegral ℤ ((n i : ℚ) * point y i j) ∧
      IsIntegral ℤ ((n i : ℚ) / point y i j) := by
    apply eventually_all.mpr
    intro j
    exact ((mem_integers_iff (coe_mul hn (coe_term (a := y j)))).mp (support j).1).and
      ((mem_integers_iff (coe_div hn (coe_term (a := y j)))).mp (support j).2)
  let v (i : ι) (b : σ) := point (δ b ∘ y) i
  have poles : ∀ᶠ i in U, ∀ b, v i b / point y i ∈ (logTangentNorm (point y i)).lattice :=
    eventually_all.mpr (fun b => (short b).poles)
  have good : ∀ᶠ i in U, ∀ j, point y i j ≠ 0 :=
    eventually_all.mpr (fun j => (ne_zero_iff coe_term).mp (ne j))
  have det : ↑(fun i => (Matrix.of fun j b => v i b (I j) / point y i (I j)).det) =
      (logJacobian δ (y ∘ I)).val :=
    coe_det fun _ _ => coe_div coe_term coe_term
  have nz : (x : K) ≠ 0 := fun e => nx (Subtype.ext e)
  rw [mem_integers_iff (coe_mul hr det)]
  filter_upwards [away,poles,good,(ne_zero_iff hn).mp nz] with i hi pole nj ni
  exact clear_minor (m := n i) (by exact_mod_cast ni) hi nj pole I

end ArithmeticLine
