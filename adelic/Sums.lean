import Plucker

/-!
# The full-dimensional case of a sum with many terms

Write v for the sum of d+1 nonzero integer germs. Suppose that
d summands divided by v are algebraically independent over a
subfield of the low field. The projective height of this tuple is bounded by the
first-order count, with coefficient one. Algebraic independence
is stronger than the absence of a vanishing subsum.
-/

noncomputable section

open Filter Hyperrat Set FunctionField UniqueFactorizationMonoid TensorProduct

namespace ArithmeticLine

variable {ι σ : Type} [Fintype σ] [DecidableEq σ] {U : Ultrafilter ι} {L : U.Scale}
variable {k : IntermediateField ℚ (Hyperrat L)}
local notation "A" => (integers L)
local notation "K" => (Hyperrat L)
local notation "B" => (lowIntegers L)
local notation "Vel" => Derivation k (Hyperrat L) (Hyperrat L)

variable {y : Option σ → Hyperrat L}

/-- At a point of full relative dimension some short Jacobian is nonzero. -/
private theorem short_sum (hk : k ≤ smallHeightField L) (free : AlgebraicIndependent k (y ∘ some))
    (ne : ∀ j, y j ≠ 0) :
    ∃ δ : σ → Vel, (∀ b, ShortAt y (δ b ∘ y)) ∧ logJacobian δ (y ∘ some) ≠ 0 := by
  choose D h using fun b : σ => Derivation.exists_apply_eq_of_algebraicIndependent
    free (fun i => if i = b then (1 : K) else 0)
  apply short_minor (D := D) hk some
  have eq : Derivation.jacobian D (y ∘ some) = 1 := by
    apply Matrix.ext
    intro i b
    change D b ((y ∘ some) i) = _
    simp only [h,Matrix.one_apply]
  rw [logJacobian_eq_jacobian_div_prod,jacobian,eq,Matrix.det_one]
  exact div_ne_zero one_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne (some i))

/-- Replacing a single row computes the ratio of a summand and
the omitted summand. This uses the differential of the sum equation. -/
private theorem exchange_sum (sum : ∑ j, y j = 1) (ne : ∀ j, y j ≠ 0)
    (δ : σ → Vel) (i : σ) :
    logJacobian δ (y ∘ Function.update some i none) =
      (-(y (some i) / y none)) * logJacobian δ (y ∘ some) := by
  let M : Matrix σ σ K := Matrix.of fun j b => δ b (y (some j)) / y (some j)
  let c (j : σ) := -(y (some j) / y none)
  have row : (∑ j, c j • M j) = (fun b => δ b (y none) / y none) := by
    funext b
    have relation : δ b (y none) + ∑ j : σ, δ b (y (some j)) = 0 := by
      simpa [Fintype.sum_option] using congrArg (δ b) sum
    rw [Finset.sum_apply]
    calc
      _ = ∑ j : σ, -(δ b (y (some j)) / y none) := by
        apply Finset.sum_congr rfl
        intro j _
        change -(y (some j) / y none) * (δ b (y (some j)) / y (some j)) = _
        field_simp [ne]
      _ = _ := by rw [Finset.sum_neg_distrib,← Finset.sum_div,← neg_div,
        ← eq_neg_of_add_eq_zero_left relation]
  have det := M.det_updateRow_sum i c
  rw [row,smul_eq_mul] at det
  refine Eq.trans ?_ det
  unfold logJacobian
  congr 1
  apply Matrix.ext
  intro j b
  by_cases e : j = i
  · simp [e]
  simp [e,M]

omit [Fintype σ] [DecidableEq σ] in
private theorem primitive_scale {w : Option σ → integers L} (gen : Ideal.span (range w) = ⊤)
    {t : K} (mem : ∀ j, t * w j ∈ A) : t ∈ A := by
  have h : (1 : A) ∈ Submodule.span A (range w) := by
    change (1 : A) ∈ Ideal.span (range w)
    rw [gen]
    trivial
  suffices p : ∀ z ∈ Submodule.span A (range w), t * (z : A).val ∈ A by simpa using p _ h
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨j,rfl⟩ := hz; exact mem j
  | zero => simp
  | add a b _ _ ha hb =>
    change t * ((a : K)+b) ∈ A
    rw [mul_add]
    exact add_mem ha hb
  | smul c a _ ha =>
    change t * ((c : K) * a) ∈ A
    rw [mul_left_comm]
    exact mul_mem c.2 ha

variable {w : Option σ → integers L} {v z r : integers L} {n : ι → ℤ}

omit [Fintype σ] [DecidableEq σ] in
/-- A common multiple of the homogeneous coordinates contains all
the primes needed for the coordinate ratios. -/
private theorem ratio_support (dv : v ∣ z) (dw : ∀ j, w j ∣ z)
    (nv : v ≠ 0) (nw : ∀ j, w j ≠ 0) (j : Option σ) :
    (z : K) * ((w j : K) / v) ∈ A ∧ (z : K) / ((w j : K) / v) ∈ A := by
  have h (a : A) (na : a ≠ 0) (d : a ∣ z) : (z : K) / a ∈ A := by
    obtain ⟨b,hb⟩ := d
    have e : (z : K) = (a : K)*b := congrArg Subtype.val hb
    have nz : (a : K) ≠ 0 := fun hx => na (Subtype.ext hx)
    rw [e,mul_div_cancel_left₀ _ nz]
    exact b.2
  constructor
  · rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact mul_mem (h v nv dv) (w j).2
  rw [div_div_eq_mul_div,← div_mul_eq_mul_div]
  exact mul_mem (h (w j) (nw j) (dw j)) v.2

/-- One scalar makes the homogeneous coordinates integral and small.
It is the same scalar for every summand because the rows exchange
by the differential of the sum relation. -/
private theorem sum_scale (hk : k ≤ smallHeightField L)
    (hn : ↑(fun i => (n i : ℚ)) = (z : Hyperrat L).val)
    (nz : z ≠ 0) (hr : ↑(fun i => ((radical (n i) : ℤ) : ℚ)) = (r : Hyperrat L).val)
    (dv : v ∣ z) (dw : ∀ j, w j ∣ z)
    (nv : v ≠ 0) (nw : ∀ j, w j ≠ 0)
    (sum : ∑ j, w j = v) (free : AlgebraicIndependent k
      (fun i => (w (some i) : K) / v)) :
    ∃ t : K, t ≠ 0 ∧ ∀ j, t * (w j : K) ∈ A ∧
      growthRate (t * (w j : K)) ≤ growthRate (r : K) := by
  let y (j : Option σ) : K := (w j : K) / v
  have hw (j) : (w j : K) ≠ 0 := fun e => nw j (Subtype.ext e)
  have hv : (v : K) ≠ 0 := fun e => nv (Subtype.ext e)
  have ne (j) : y j ≠ 0 := div_ne_zero (hw j) hv
  have eq : ∑ j, y j = 1 := by
    have h : ∑ j, (w j : K) = v := by simpa using congrArg (integers L).subtype sum
    unfold y
    rw [← Finset.sum_div,h,div_self hv]
  obtain ⟨δ,short,move⟩ := short_sum (y := y) hk free ne
  let u := (r : K) * logJacobian δ (y ∘ some)
  have ur : (r : K) ≠ 0 := (ne_zero_iff hr).mpr
    (.of_forall fun _ => Int.cast_ne_zero.mpr radical_ne_zero)
  have good (I : σ → Option σ) : (r : K) * logJacobian δ (y ∘ I) ∈ A ∧
      growthRate ((r : K) * logJacobian δ (y ∘ I)) ≤ growthRate (r : K) := by
    refine ⟨minor_integral hn nz hr ne (ratio_support dv dw nv nw) short I,?_⟩
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le (minor_growth short I)
  refine ⟨u / w none,div_ne_zero (mul_ne_zero ur move) (hw none),?_⟩
  rintro (_|i)
  · rw [div_mul_cancel₀ _ (hw none)]
    exact good some
  have info := good (Function.update some i none)
  rw [exchange_sum eq ne] at info
  have e : u / (w none : K) * w (some i) =
      -((r : K) * (-(y (some i) / y none) * logJacobian δ (y ∘ some))) := by
    unfold y u
    field_simp [hv,hw]
    rfl
  rw [e,growthRate.map_neg]
  exact ⟨neg_mem info.1,info.2⟩

/-- In full relative dimension, one copy of each prime suffices
for the height of a primitive sum, regardless of the number of terms. -/
theorem sum_radical_bound (hk : k ≤ smallHeightField L)
    (hn : ↑(fun i => (n i : ℚ)) = (z : Hyperrat L).val)
    (nz : z ≠ 0) (hr : ↑(fun i => ((radical (n i) : ℤ) : ℚ)) = (r : Hyperrat L).val)
    (dv : v ∣ z) (dw : ∀ j, w j ∣ z)
    (nv : v ≠ 0) (nw : ∀ j, w j ≠ 0)
    (sum : ∑ j, w j = v) (gen : Ideal.span (range w) = ⊤)
    (free : AlgebraicIndependent k (fun i => (w (some i) : K) / v)) :
    (∀ j, growthRate (w j : K) ≤ growthRate (r : K)) ∧
    growthRate (v : K) ≤ growthRate (r : K) := by
  obtain ⟨t,nt,good⟩ := sum_scale hk hn nz hr dv dw nv nw sum free
  have ht := one_le_growthRate_of_mem_integers (primitive_scale gen (fun j => (good j).1)) nt
  have bound (j) : growthRate (w j : K) ≤ growthRate (r : K) := by
    have le := (good j).2
    rw [map_mul] at le
    exact (le_mul_of_one_le_left zero_le ht).trans le
  refine ⟨bound,?_⟩
  have eq : ∑ j, (w j : K) = v := by simpa using congrArg (integers L).subtype sum
  rw [← eq]
  exact growthRate.map_sum_le (fun j _ => bound j)

/-- The first-order version of the sum bound has no reference
to rational representatives, primes, or radicals in its statement. -/
theorem sum_cotangent_bound (hk : k ≤ smallHeightField L)
    (nv : v ≠ 0) (nw : ∀ j, w j ≠ 0)
    (sum : ∑ j, w j = v) (gen : Ideal.span (range w) = ⊤)
    (free : AlgebraicIndependent k (fun i => (w (some i) : K) / v))
    {a : A} (na : a ≠ 0)
    (covers : ∀ M : Ideal A, M.IsMaximal → (∀ b : B, algebraMap B A b ∈ M → b = 0) →
      v * ∏ j, w j ∈ M →
      (∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A y ≠ 0) → a ∈ M) :
    (∀ j, growthRate (w j : K) ≤ growthRate (a : K)) ∧
    growthRate (v : K) ≤ growthRate (a : K) := by
  let z := v * ∏ j, w j
  have nz : z ≠ 0 := mul_ne_zero nv (Finset.prod_ne_zero_iff.mpr fun j _ => nw j)
  obtain ⟨m,hm : ↑(fun i => (m i : ℚ)) = (z : K).val⟩ := z.2
  obtain ⟨r,hr⟩ := radical_germ hm nz
  have le := growth_of_cover hm nz hr na covers
  have dw (j) : w j ∣ z := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem w (Finset.mem_univ j)) _
  have bound := sum_radical_bound hk hm nz hr (dvd_mul_right _ _) dw nv nw sum gen free
  exact ⟨fun j => (bound.1 j).trans le,bound.2.trans le⟩

/-- If the other summands vanish at none of the selected points,
the radical of one summand must carry the entire height. -/
theorem unit_sum_bound (hk : k ≤ smallHeightField L) {f : σ → integers L}
    (hn : ↑(fun i => (n i : ℚ)) = (z : Hyperrat L).val)
    (nz : z ≠ 0) (hr : ↑(fun i => ((radical (n i) : ℤ) : ℚ)) = (r : Hyperrat L).val)
    (nf : ∀ i, f i ≠ 0) (sum : z + ∑ i, f i = 1)
    (free : AlgebraicIndependent k (fun i => (f i : K)))
    (units : ∀ M : Ideal A, M.IsMaximal → (∀ b : B, algebraMap B A b ∈ M → b = 0) →
      (∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A y ≠ 0) → ∀ i, f i ∉ M)
    (j : σ) : growthRate (f j : K) ≤ growthRate (r : K) := by
  let W : Option σ → A := fun j => Option.elim j z f
  have nw : ∀ i, W i ≠ 0 := by rintro (_|i); exact nz; exact nf i
  have add : ∑ i, W i = 1 := by rw [Fintype.sum_option]; exact sum
  have gen : Ideal.span (range W) = ⊤ := by
    rw [Ideal.eq_top_iff_one,← add]
    exact Ideal.sum_mem _ fun i _ => Ideal.subset_span (mem_range_self i)
  have hf : AlgebraicIndependent k (fun i => (W (some i) : K) / ((1 : A) : K)) := by
    simpa [W] using free
  have nr : r ≠ 0 := by
    have nonzero : (r : K) ≠ 0 := (ne_zero_iff hr).mpr
      (.of_forall fun _ => Int.cast_ne_zero.mpr radical_ne_zero)
    exact fun h => nonzero (congrArg Subtype.val h)
  have cov : ∀ M : Ideal A, M.IsMaximal → (∀ b : B, algebraMap B A b ∈ M → b = 0) →
      1 * ∏ i, W i ∈ M →
      (∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A y ≠ 0) → r ∈ M := by
    intro M maxM disj mem test
    rw [one_mul,Fintype.prod_option] at mem
    have mz : z ∈ M := by
      refine (maxM.isPrime.mem_or_mem mem).resolve_right ?_
      intro mult
      obtain ⟨i,_,mi⟩ := Ideal.IsPrime.prod_mem_iff.mp mult
      exact units M maxM disj test i mi
    exact (radical_by_fibres hn nz hr r).mp ⟨1,one_mem _,one_ne_zero,by simp⟩ M maxM disj mz test
  exact (sum_cotangent_bound hk one_ne_zero nw add gen hf nr cov).1 (some j)

end ArithmeticLine
