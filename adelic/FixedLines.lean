import Reduction

/-!
# All depths against fixed lines

The parameter b is eventually divisible by every fixed integer.
For each fixed prime and each primitive test line, the contacts of
the graph of T_b(m) agree with those of T_b(0) at every depth,
uniformly in the nonnegative integer m. The exceptional indices
may depend on the prime and the test line.
-/

noncomputable section

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice
  Filter Topology Discrete Finset
open scoped House

namespace ArithmeticLine

variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : AdelicModel K)

open RealFiltration Hyperrat
open scoped NNReal

variable (v : HeightOneSpectrum (𝓞 K))

/-- Congruent modulo the next power implies the same order. -/
private theorem same_order {a d : 𝓞 K} {e : ℕ} (ne : a ≠ 0) (ha : divisor a v = e)
    (close : d - a ∈ v.asIdeal ^ (e+1)) : d ≠ 0 ∧ divisor d v = e := by
  have criterion (z : 𝓞 K) (h : z ≠ 0) (n : ℕ) :
      z ∈ v.asIdeal ^ n ↔ (n:ℝ) ≤ (divisor z v : ℝ) := by
    rw [coe_divisor, RingOfIntegers.coe_eq_algebraMap, ← v.le_ord_iff_mem_pow (K := K) h]
    exact_mod_cast Iff.rfl
  have notMem : a ∉ v.asIdeal ^ (e+1) := by
    rw [criterion a ne,ha,NNReal.coe_natCast]
    simp
  have top : d ∉ v.asIdeal ^ (e+1) := fun h =>
    notMem (by simpa using (v.asIdeal ^ (e+1)).sub_mem h close)
  have nz : d ≠ 0 := fun h => top (h.symm ▸ zero_mem _)
  have low : d ∈ v.asIdeal ^ e := by
    have base := (criterion a ne e).mpr (by rw [ha,NNReal.coe_natCast])
    have change := Ideal.pow_le_pow_right (Nat.le_succ e) close
    simpa using (v.asIdeal ^ e).add_mem change base
  obtain ⟨f,hf,_⟩ := exists_divisor_eq d v
  have lo := (criterion d nz e).mp low
  have hi := mt (criterion d nz (e+1)).mpr top
  rw [hf,NNReal.coe_natCast,Nat.cast_le] at lo hi
  exact ⟨nz,hf.trans (congrArg Nat.cast (by omega))⟩

private theorem unit_factor {B : 𝓞 K} (mem : B ∈ v.asIdeal) (M : 𝓞 K) :
    1 + B*M ≠ 0 ∧ divisor (1+B*M) v = 0 := by
  simpa using same_order v (a := 1) (d := 1+B*M) (e := 0) one_ne_zero
    (by simp) (by simpa using v.asIdeal.mul_mem_right M mem)

variable (K) in
private def point (b m : ℕ) : Matrix (Fin 2) Unit (𝓞 K) :=
  let k := (b : 𝓞 K) * (1 + (b : 𝓞 K) * (m : 𝓞 K))
  Matrix.of fun i _ => ![1 + (b : 𝓞 K)*k + k,1 + (b : 𝓞 K)*k] i

omit [NumberField K] in
private theorem split_point (b m : ℕ) :
    ∃ g : Matrix Unit (Fin 2) (𝓞 K), g * point K b m = 1 := by
  refine ⟨Matrix.of fun _ i => ![-(b : 𝓞 K),1 + (b : 𝓞 K)] i,?_⟩
  apply Matrix.ext
  intro i j
  simp [Matrix.mul_apply,point,Fin.sum_univ_two]
  ring

private theorem graph_point (b m : ℕ) :
    graph A (nearOne (b : ℚ) (m : ℚ) : ℚ) = line A (point K b m) := by
  let D := 1 + b * (b * (1 + b * m))
  have ne : (D:K) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold D; omega)
  let x := nearOne (b : ℚ) (m : ℚ)
  have col : (point K b m).mapAlgebraMap K =
      (D:K) • (Matrix.of fun i (_ : Unit) => ![(x : K),1] i) := by
    apply Matrix.ext
    intro i j
    have nz : 1 + (b:K) * ((b:K) * (1 + (b:K) * (m:K))) ≠ 0 := by simpa [D] using ne
    fin_cases i <;> simp [point,D,mapAlgebraMap,x,nearOne]
    conv => rhs; rw [mul_add,mul_one,mul_div_cancel₀ _ nz]
  rw [line,col,Sub.map_smul_of_isUnit (isUnit_iff_ne_zero.mpr ne)]
  rfl

variable {c : Matrix (Fin 2) Unit (𝓞 K)} {f : Matrix Unit (Fin 2) (𝓞 K)}
  {I : Type} {F : Filter I} {b : I → ℕ}

private theorem eventually_in (div : ∀ d : ℕ, 0 < d → ∀ᶠ i in F, d ∣ b i) (n : ℕ) :
    ∀ᶠ i in F, (b i : 𝓞 K) ∈ v.asIdeal ^ n := by
  have pos := pow_pos (lt_trans Nat.zero_lt_one
    (NumberField.HeightOneSpectrum.one_lt_absNorm v)) n
  filter_upwards [div _ pos] with i hi
  obtain ⟨d,e⟩ := hi
  rw [e,Nat.cast_mul,Nat.cast_pow]
  exact (v.asIdeal ^ n).mul_mem_right _ (Ideal.pow_mem_pow v.asIdeal.absNorm_mem n)

/-- For a fixed probe, the determinant has the same finite order
for every value of m, once the parameter is deep enough. -/
private theorem order_independent (left : f * c = 1) (high : Tendsto b F atTop)
    (div : ∀ d : ℕ, 0 < d → ∀ᶠ i in F, d ∣ b i) :
    ∀ᶠ i in F, ∃ e, ∀ m : ℕ,
      let d := point K (b i) m 0 () * c 1 () - point K (b i) m 1 () * c 0 ()
      d ≠ 0 ∧ divisor d v = e := by
  let a := c 1 () - c 0 ()
  by_cases ha : a = 0
  · have eq := sub_eq_zero.mp ha
    have ne : c 1 () ≠ 0 := by
      intro zero
      have h := congrArg (fun z : Matrix Unit Unit (𝓞 K) => z () ()) left
      simp [Matrix.mul_apply,Fin.sum_univ_two,← eq,zero] at h
    filter_upwards [eventually_in v div 1,high.eventually_gt_atTop 0] with i mem pos
    rw [pow_one] at mem
    have prod := mul_ne_zero (Nat.cast_ne_zero.mpr pos.ne') ne
    refine ⟨divisor ((b i : 𝓞 K)*c 1 ()) v,fun m => ?_⟩
    obtain ⟨nz,order⟩ := unit_factor v mem (m : 𝓞 K)
    have det : point K (b i) m 0 () * c 1 () - point K (b i) m 1 () * c 0 () =
        ((b i : 𝓞 K)*c 1 ()) * (1 + (b i : 𝓞 K)*(m : 𝓞 K)) := by
      simp [point,← eq]
      ring
    dsimp only
    rw [det,divisor_mul (mul_ne_zero prod nz),Finsupp.add_apply,order,add_zero]
    exact ⟨mul_ne_zero prod nz,rfl⟩
  obtain ⟨e,he,_⟩ := exists_divisor_eq a v
  filter_upwards [eventually_in v div (e+1)] with i mem
  refine ⟨(e : ℝ≥0),fun m => same_order v ha he ?_⟩
  let B := (b i : 𝓞 K)
  let k := B * (1 + B * (m : 𝓞 K))
  have det : point K (b i) m 0 () * c 1 () - point K (b i) m 1 () * c 0 () - a =
      k * (B*a + c 1 ()) := by
    simp [point,a,k,B]
    ring
  rw [det]
  exact (v.asIdeal ^ (e+1)).mul_mem_right _ ((v.asIdeal ^ (e+1)).mul_mem_right _ mem)

/-- The order of the quantifiers allows the test depth to depend
on the index, with no upper bound. -/
theorem fixed_line (left : f * c = 1) (high : Tendsto b F atTop)
    (div : ∀ d : ℕ, 0 < d → ∀ᶠ i in F, d ∣ b i) :
    ∀ᶠ i in F, ∀ m n : ℕ,
      (A.lattices v).pairing.pair (indicator (graph A (nearOne (b i : ℚ) (m : ℚ) : ℚ)))
        ((n : ℝ≥0) • indicator (line A c)) =
      (A.lattices v).pairing.pair (indicator (graph A (nearOne (b i : ℚ) 0 : ℚ)))
        ((n : ℝ≥0) • indicator (line A c)) := by
  filter_upwards [order_independent v left high div] with i hi
  obtain ⟨e,ord⟩ := hi
  have common (m n : ℕ) :
      (A.lattices v).pairing.pair (indicator (graph A (nearOne (b i : ℚ) (m : ℚ) : ℚ)))
        ((n : ℝ≥0) • indicator (line A c)) = min (n:ℝ) (e : ℝ) := by
    obtain ⟨g,split⟩ := split_point (K := K) (b i) m
    rw [graph_point, line_contact A v split left rfl (ord m).1, (ord m).2]
  intro m n
  exact (common m n).trans (by simpa using (common 0 n).symm)

variable {U : Ultrafilter I} {L : U.Scale}

/-- Agreement is eventual for each fixed prime and each fixed
primitive integral test column. All depths agree on the same set
of indices for that pair. -/
def sameContacts (t : Hyperrat L) : Set (Hyperrat L) :=
  {u | u ∈ sameLimits L ∧
    ∀ (w : HeightOneSpectrum (𝓞 K)) (a : Matrix (Fin 2) Unit (𝓞 K))
      (g : Matrix Unit (Fin 2) (𝓞 K)), g * a = 1 → ∀ᶠ i in U, ∀ n : ℕ,
      (A.lattices w).pairing.pair (indicator (graph A (term u i : K)))
        ((n : ℝ≥0) • indicator (line A a)) =
      (A.lattices w).pairing.pair (indicator (graph A (term t i : K)))
        ((n : ℝ≥0) • indicator (line A a))}

/-- A single class of slopes indistinguishable by all the fixed
tests contains a constant of the differential field and generates
the entire field. The reference slope itself varies with the index. -/
theorem generate_fixed (L : U.Scale) :
    ∃ t ∈ smallHeightField L, t ∈ sameLimits L ∧
      (∀ᶠ i in U, term t i ≠ 0 ∧ term t i ≠ 1) ∧ Subfield.closure (sameContacts A t) = ⊤ := by
  obtain ⟨B,b,hb,small,high,div⟩ := small_parameter L
  let t := nearOne B 0
  have tmem : t ∈ smallHeightField L := by
    let S := (smallHeightField L).toSubfield
    have h : 1+B*0 ∈ S := S.add_mem S.one_mem (S.mul_mem small S.zero_mem)
    have k := S.mul_mem small h
    exact S.add_mem S.one_mem (S.div_mem k (S.add_mem S.one_mem (S.mul_mem small k)))
  have ht : ↑(fun i => nearOne (b i : ℚ) 0) = t.1 := by
    simpa using nearOne_terms hb (m := fun _ => 0) (M := 0) (by simp; rfl)
  have et : term t =ᶠ[U] fun i => nearOne (b i : ℚ) 0 :=
    Germ.coe_eq.mp (coe_term.trans ht.symm)
  have avoids : ∀ᶠ i in U, term t i ≠ 0 ∧ term t i ≠ 1 := by
    filter_upwards [et,high.eventually_gt_atTop 0] with i hi hp
    have pos : 1 < (term t i : ℝ) := by
      rw [hi]
      simpa using sub_pos.mp (real_error (b i) 0 hp).1
    have h : 1 < term t i := by exact_mod_cast pos
    exact ⟨(zero_lt_one.trans h).ne',h.ne'⟩
  refine ⟨t,tmem,nearOne_mem hb (m := fun _ => 0) (by simp; rfl) high div,avoids,?_⟩
  apply generate_of_parameter hb high
  intro M m hm
  refine Subfield.subset_closure ⟨nearOne_mem hb hm high div,?_⟩
  intro w a g left
  have eu : term (nearOne B M) =ᶠ[U] fun i => nearOne (b i : ℚ) (m i : ℚ) :=
    Germ.coe_eq.mp (coe_term.trans (nearOne_terms hb hm).symm)
  filter_upwards [et,eu,fixed_line A w left high div] with i ht' hu' law
  intro n
  rw [ht',hu']
  exact law (m i) n

end ArithmeticLine
