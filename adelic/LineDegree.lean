import New.Model.Adelic.Degree.SlopeInequality

/-!
# The exact degree of a rational line

A primitive integral column gives a copy of W in a finite power.
Compare its degree with that of W through the column and the
coordinate projections. Shrink the box on the zero subspace to
remove the additive loss in the slope inequality.
-/

noncomputable section

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice
  Filter Topology Discrete Finset
open scoped House

namespace ArithmeticLine

variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : AdelicModel K)

/-- A line in a finite power of the rank module. -/
def line (a : Matrix ι Unit (𝓞 K)) : A.M.Sub ι :=
  (⊤ : A.M.Sub Unit).map (a.mapAlgebraMap K)

theorem definable (a : Matrix ι Unit (𝓞 K)) :
    IsDefinableFrom A.steps (line A a) := IsDefinableFrom.top.map _

variable {S : A.M.Sub ι} {V : A.M.Sub κ}

theorem injective_on (t : Matrix κ ι K) (h : dim (S.map t) = dim S) :
    S.infKer t = ⊥ := by
  have d := dim_map_add_dim_infKer t S
  exact (eq_of_le_of_val_le bot_le
    (show dim (S.infKer t) ≤ dim (⊥ : A.M.Sub ι) by rw [dim_bot]; linarith)).symm

/-- Transport through an integral matrix. Divisibility by d on the
line earns the full average of log |d| at the infinite places. -/
theorem transfer (t : Matrix κ ι (𝓞 K)) (d : 𝓞 K) (hS : IsDefinableFrom A.steps S)
    (hV : IsDefinableFrom A.steps V) (s : dim S = 1) (v : dim V = 1)
    (image : S.map (t.mapAlgebraMap K) = V) {c : ℝ}
    (size : ∀ j, ∑ i, house (t j i : K) ≤ Real.exp c)
    (localMap : ∀ w, t ∈ (A.lattices w).reesHom S (0 : A.M.Filtration)
      ((0 : A.M.Filtration).shift (-(divisor d w : ℝ)))) :
    A.boxDeg 0 S + normalizedLogAbsNorm (d : K) ≤ A.boxDeg 0 V + c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := Real.exp (c+ε) - Real.exp c
  have pos : 0 < δ := sub_pos.mpr (Real.exp_lt_exp.mpr (lt_add_of_pos_right _ hε))
  have radii (j : κ) : (∑ i, house (t j i : K) * Real.exp ((0 : ι → ℝ) i)) +
      Real.exp (Real.log δ) ≤ Real.exp (c+ε) := by
    simp only [Pi.zero_apply, Real.exp_zero,mul_one,Real.exp_log pos]
    unfold δ
    linarith [size j]
  let d' := fun w => (divisor d w : ℝ)
  let T := (divisor d).support
  have law := A.slope_inequality (s := T) (l := 0) (u := fun _ => Real.log δ)
    (v := fun _ => c+ε) (t := t) (x := 0)
    (z := fun w => (0 : A.M.Filtration).shift (-d' w))
    hS (U := ⊥) .bot radii (fun w _ => localMap w)
  have ker : S.infComap (t.mapAlgebraMap K) (⊥ : A.M.Sub κ) = ⊥ :=
    injective_on A _ (by rw [image,s,v])
  have onto : S.mapSup (t.mapAlgebraMap K) (⊥ : A.M.Sub κ) = V := image
  have zero {μ : Type} [Fintype μ] (P : A.M.Sub μ) :
      A.lattices.pair T (.indicator P) 0 = 0 := by
    simp [GlobalLattices.pair, Filtration.pi_zero, CatZeroCone.BusemannPairing.zero_right]
  have shift : A.lattices.pair T (.indicator V) (fun w =>
      (0 : A.M.Filtration).shift (-d' w)) = 0 - normalizedLogAbsNorm (d : K) := by
    refine (A.lattices.pair_indicator_shift_neg T 0 d' V).trans ?_
    rw [zero,v,mul_one]
    exact congrArg (0 - ·)
      (normalizedLogAbsNorm_eq_sum_of_subset (u := d) (s := T) le_rfl).symm
  rw [ker,onto,A.adelicDeg_bot,A.adelicDeg_bot,AdelicModel.adelicDeg,AdelicModel.adelicDeg,
    zero,shift,AdelicModel.boxDeg_const hV,v] at law
  linarith

variable {a : Matrix ι Unit (𝓞 K)} {g : Matrix Unit ι (𝓞 K)}

theorem projected (t : Matrix Unit ι (𝓞 K)) (d : 𝓞 K)
    (hd : d ≠ 0) (h : t * a = d • (1 : Matrix Unit Unit (𝓞 K))) :
    (line A a).map (t.mapAlgebraMap K) = ⊤ := by
  have prod : t.mapAlgebraMap K * a.mapAlgebraMap K =
      (d : K) • (1 : Matrix Unit Unit K) := by
    unfold mapAlgebraMap
    rw [← Matrix.map_mul,h]
    ext i j
    simp [RingOfIntegers.coe_eq_algebraMap]
  have ne : (d : K) ≠ 0 := by exact_mod_cast hd
  rw [line,Sub.map_map, prod, Sub.map_smul_of_isUnit (isUnit_iff_ne_zero.mpr ne), Sub.map_one]

theorem dim_line (left : g * a = 1) : dim (line A a) = 1 := by
  have high (t : Matrix Unit ι K) (P : A.M.Sub ι) : dim (P.map t) ≤ dim P := by
    refine le_of_le_of_eq (le_add_of_nonneg_right ?_) (dim_map_add_dim_infKer t P)
    exact dim_bot.symm.trans_le (dim_mono bot_le)
  have low := high (g.mapAlgebraMap K) (line A a)
  rw [projected A g 1 one_ne_zero (by simpa using left),dim_top] at low
  have top := dim_map_add_dim_infKer (a.mapAlgebraMap K) (⊤ : A.M.Sub Unit)
  refine le_antisymm ?_ (by simpa using low)
  apply (le_of_le_of_eq (le_add_of_nonneg_right ?_) top).trans
  · simp
  exact dim_bot.symm.trans_le (dim_mono bot_le)

/-- The cost paid by the line relative to its source. -/
def loss (a : Matrix ι Unit (𝓞 K)) : ℝ :=
  A.boxDeg 0 (⊤ : A.M.Sub Unit) - A.boxDeg 0 (line A a)

/-- Any projection gives a lower bound, with the full product formula
for the scalar by which the projection acts. -/
theorem projection_bound (left : g * a = 1) (t : Matrix Unit ι (𝓞 K)) (d : 𝓞 K)
    (hd : d ≠ 0) (h : t * a = d • (1 : Matrix Unit Unit (𝓞 K)))
    {c : ℝ} (size : ∑ i, house (t () i : K) ≤ Real.exp c) :
    normalizedLogAbsNorm (d : K) - c ≤ loss A a := by
  have m (w) : t ∈ (A.lattices w).reesHom (line A a) (0 : A.M.Filtration)
      ((0 : A.M.Filtration).shift (-(divisor d w : ℝ))) := by
    apply (A.lattices w).mem_reesHom_map_of_mul_eq_one left
    rw [h]
    simpa only [pow_one,Nat.cast_one,one_mul] using
      (A.lattices w).pow_smul_mem_reesHom ((A.lattices w).mem_reesHom_self
        (S := (⊤ : A.M.Sub Unit)) (t := (1 : Matrix Unit Unit (𝓞 K)))
        (x := 0)) d 1
  unfold loss
  linarith [transfer A t d (definable A a) .top (dim_line A left) (by simp)
    (projected A t d hd h) (c := c) (fun _ => size) m]

/-- An upper bound from the column itself. -/
theorem column_bound (left : g * a = 1) {c : ℝ}
    (size : ∀ j, house (a j () : K) ≤ Real.exp c) : loss A a ≤ c := by
  have m (w) : a ∈ (A.lattices w).reesHom (⊤ : A.M.Sub Unit) (0 : A.M.Filtration)
      ((0 : A.M.Filtration).shift (-(divisor 1 w : ℝ))) := by
    simpa [RealFiltration.shift_zero] using
      (A.lattices w).mem_reesHom_self (t := a) (S := (⊤ : A.M.Sub Unit)) (x := 0)
  have h := transfer A a 1 .top (definable A a) (by simp) (dim_line A left) rfl
    (c := c) (fun j => by simpa using size j) m
  simpa [loss,sub_le_iff_le_add',add_comm] using h

/-- Each nonzero coordinate gives its own lower bound. -/
theorem coordinate (left : g * a = 1) (j : ι) (ne : a j () ≠ 0) :
    normalizedLogAbsNorm (a j () : K) ≤ loss A a := by
  let t := selectionMatrix (𝓞 K) (fun _ : Unit => j)
  have prod : t * a = a j () • (1 : Matrix Unit Unit (𝓞 K)) := by
    unfold t
    rw [selectionMatrix_mul]
    ext i k
    simp
  have size : ∑ i, house (t () i : K) ≤ Real.exp 0 := by
    have one : house (1 : K) = 1 := by simpa using (house_intCast (K := K) 1)
    have zero : house (0 : K) = 0 := by simpa using (house_intCast (K := K) 0)
    rw [sum_eq_single j]
    · simp [t,selectionMatrix,one]
    · intro i _ hi
      simp [t,selectionMatrix,hi,zero]
    simp
  simpa using projection_bound A left t _ ne prod size

variable (K) in
/-- The same integral column in any number field. -/
def column (z : ι → ℤ) : Matrix ι Unit (𝓞 K) := Matrix.of fun j _ => z j

theorem norm_int (n : ℤ) : normalizedLogAbsNorm (n : K) = Real.log |(n : ℝ)| := by
  rw [normalizedLogAbsNorm_eq_expect]
  simp

/-- A primitive integer column costs exactly the logarithm of its
largest absolute coordinate. The number field and the model are arbitrary. -/
theorem integer_bound {z : ι → ℤ} (left : g * column K z = 1) (c : ℝ) :
    loss A (column K z) ≤ c ↔ ∀ i, |(z i : ℝ)| ≤ Real.exp c := by
  constructor
  · intro le i
    by_cases zero : z i = 0
    · simp [zero,(Real.exp_pos c).le]
    have nz : (column K z) i () ≠ 0 := by simpa [column] using zero
    have l := (coordinate A left i nz).trans le
    apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr zero))).mp
    simpa only [column, Matrix.of_apply, RingOfIntegers.coe_eq_algebraMap,
      map_intCast,norm_int] using l
  intro h
  refine column_bound A left fun j => ?_
  simpa [column,RingOfIntegers.coe_eq_algebraMap] using h j

/-- A reduced numerator and denominator give a primitive column. -/
def coordinates (x : ℚ) : Fin 2 → ℤ := ![x.num, x.den]

theorem primitive (x : ℚ) : ∃ g : Matrix Unit (Fin 2) (𝓞 K), g * column K (coordinates x) = 1 := by
  obtain ⟨u,v,h⟩ := x.isCoprime_num_den
  refine ⟨Matrix.of fun _ i => ((![u,v] i : ℤ) : 𝓞 K),?_⟩
  ext i j
  simp [Matrix.mul_apply,Fin.sum_univ_two,column,coordinates]
  exact_mod_cast h

end ArithmeticLine
