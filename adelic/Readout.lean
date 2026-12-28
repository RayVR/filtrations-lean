import Contact
import LocalLimits

/-!
# Rational points from contact with three fixed lines

Sum the weighted local contacts and exponentiate. Contact with
zero and infinity recovers the two unsigned coordinates, hence
the height. Contact with one resolves the sign. This uses finite
places only and the full range of depths.
-/

noncomputable section

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice
  Filter Topology Discrete Finset
open scoped House

namespace ArithmeticLine

variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : AdelicModel K)

open RealFiltration Asymptotics Hyperrat
open scoped NNReal

variable {P Q : A.M.Sub (Fin 2)}

open Classical in
/-- On the diagonal put zero. Away from it, take the exponential of
the supremum of finite contact sums. The supremum is attained
for the pairs of distinct primitive lines considered here. -/
def size (P Q : A.M.Sub (Fin 2)) : ℝ :=
  if P = Q then 0 else Real.exp (⨆ z : Finset (HeightOneSpectrum (𝓞 K)) × ℕ,
    ∑ w ∈ z.1, w.normalizedLogNorm * (A.lattices w).pairing.pair
      (indicator P) ((z.2 : ℝ≥0) • indicator Q))

theorem size_of_contact (diff : P ≠ Q) (d : 𝓞 K)
    (law : ∀ v n, (A.lattices v).pairing.pair (indicator P) (((n : ℕ) : ℝ≥0) • indicator Q) =
      min (n : ℝ) (divisor d v : ℝ)) :
    size A P Q = Real.exp (normalizedLogAbsNorm (d : K)) := by
  classical
  rw [size, ite_eq_right diff]
  congr 1
  simp only [law]
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
  · intro z
    exact (sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (min_le_right ..) w.normalizedLogNorm_pos.le).trans
      (sum_normalizedLogNorm_mul_divisor_le _ d)
  intro u hu
  let s := (divisor d).support
  choose e he _ using exists_divisor_eq d
  refine ⟨(s,s.sup e),hu.trans_le ?_⟩
  rw [normalizedLogAbsNorm_eq_sum_of_subset (u := d) (s := s) le_rfl]
  apply sum_le_sum
  intro w hw
  apply mul_le_mul_of_nonneg_left _ w.normalizedLogNorm_pos.le
  apply le_min _ le_rfl
  rw [he w,NNReal.coe_natCast]
  exact_mod_cast (Finset.le_sup (f := e) hw)

theorem size_graph (x y : ℚ) :
    size A (graph A (x : K)) (graph A (y : K)) =
      |(x.num : ℝ)*y.den - (x.den : ℝ)*y.num| := by
  by_cases h : x = y
  · subst x
    simp [size,mul_comm]
  have diff : graph A (x : K) ≠ graph A (y : K) :=
    fun e => h (Rat.cast_injective (faithful A e))
  rw [size_of_contact A diff _ (fun v n => graph_contact A v h n)]
  let z : ℤ := x.num*y.den - (x.den : ℤ)*y.num
  have ne : z ≠ 0 := by
    intro hz
    apply cross_ne (K := K) h
    simpa [z] using congrArg (Int.cast (R := 𝓞 K)) hz
  have eq : (x.num : 𝓞 K)*(y.den : 𝓞 K) - (x.den : 𝓞 K)*(y.num : 𝓞 K) = z := by
    simp [z]
  rw [eq,RingOfIntegers.coe_eq_algebraMap,map_intCast,norm_int]
  have pos : 0 < |(z : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ne)
  simpa [z] using Real.exp_log pos

/-- The point at infinity. The sign makes the determinant positive. -/
def infinity : A.M.Sub (Fin 2) := line A (column K ![-1,0])

private theorem graph_ne_infinity (x : ℚ) : graph A (x : K) ≠ infinity A := by
  intro h
  have bot : graph A (x : K) = ⊥ := by
    apply Sub.ext
    intro w
    constructor
    · intro hw
      have h' := (mem_graph A).mp hw
      rw [h,infinity,line,Sub.mem_map] at hw
      obtain ⟨z,_,rfl⟩ := hw
      simp [column,onTuples_apply] at h'
      simp [column,onTuples_apply,funext_iff,h']
    simp +contextual
  obtain ⟨g,left⟩ := primitive (K := K) x
  have d := dim_line A left
  rw [graph_rat,bot,dim_bot] at d
  exact zero_ne_one d

theorem infinity_contact (x : ℚ) (v) (n : ℕ) :
    (A.lattices v).pairing.pair (indicator (graph A (x : K)))
      ((n : ℝ≥0) • indicator (infinity A)) =
    min (n : ℝ) (divisor (x.den : 𝓞 K) v : ℝ) := by
  have vert : (Matrix.of fun (_ : Unit) i => (![-1,0] i : 𝓞 K)) * column K ![-1,0] = 1 := by
    ext i j
    simp [column, Matrix.mul_apply,Fin.sum_univ_two]
  obtain ⟨g,left⟩ := primitive (K := K) x
  rw [← graph_rat]
  exact line_contact A v left vert (by simp [column,coordinates])
    (Nat.cast_ne_zero.mpr x.den_ne_zero) n

theorem size_infinity (x : ℚ) :
    size A (graph A (x : K)) (infinity A) = x.den := by
  rw [size_of_contact A (graph_ne_infinity A x) _ (infinity_contact A x)]
  simp
  exact Real.exp_log (by exact_mod_cast x.den_pos)

theorem size_zero (x : ℚ) :
    size A (graph A (x : K)) (graph A 0) = |(x.num : ℝ)| := by
  simpa using size_graph A x 0

theorem size_one (x : ℚ) :
    size A (graph A (x : K)) (graph A 1) = |(x.num : ℝ) - x.den| := by
  simpa using size_graph A x 1

/-- Three distinguished lines determine the signed rational
coordinate, as a real number, with no choice of representative. -/
theorem from_three (x : ℚ) :
    let P := graph A (x : K)
    let N := size A P (graph A 0)
    let B := size A P (infinity A)
    let C := size A P (graph A 1)
    (N^2+B^2-C^2) / (2*B^2) = (x : ℝ) := by
  dsimp only
  rw [size_zero,size_infinity,size_one,sq_abs,sq_abs, Rat.cast_def]
  have pos : 0 < (x.den : ℝ) := by exact_mod_cast x.den_pos
  field_simp
  ring

/-- The two coordinate axes alone lose the sign. -/
theorem axes_ambiguous :
    ∃ P Q : A.M.Sub (Fin 2), P ≠ Q ∧
      size A P (graph A 0) = size A Q (graph A 0) ∧
      size A P (infinity A) = size A Q (infinity A) := by
  refine ⟨graph A ((1:ℚ) : K),graph A ((-1:ℚ) : K),?_,?_,?_⟩
  · intro h
    have e : (1:ℚ) = -1 := Rat.cast_injective (faithful A h)
    norm_num at e
  · rw [size_zero,size_zero]
    norm_num
  rw [size_infinity,size_infinity]
  norm_num

/-- The two coordinate contacts suffice for the logarithmic height. -/
def axisHeight (P : A.M.Sub (Fin 2)) : ℝ :=
  Real.log (max (size A P (graph A 0)) (size A P (infinity A)))

theorem axes (x : ℚ) :
    axisHeight A (graph A (x : K)) = graphHeight A x := by
  have pos : 0 < (x.den : ℝ) := by exact_mod_cast x.den_pos
  rw [axisHeight,size_zero,size_infinity,graph_eq]
  apply eq_of_forall_ge_iff
  intro c
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_right pos),max_le_iff,Rat.absLogHeight₁_le_iff]

variable {I : Type} {U : Ultrafilter I} {L : U.Scale} {x : I → ℚ} {u : Hyperrat L}

/-- Finite-place pairings alone suffice to test the vanishing of
the differential of a germ. Form the sums before taking a limit. -/
theorem axes_differentials (rep : ↑x = u.1) :
    (fun i => axisHeight A (graph A (x i : K))) =o[U] L.1 ↔
      ∀ D : Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L), D u = 0 := by
  simp only [axes,differentials_iff A rep]

end ArithmeticLine
