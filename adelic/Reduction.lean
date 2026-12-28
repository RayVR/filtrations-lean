import Readout

/-!
# Reduction at each fixed place and depth

Every prescribed finite reduction of a graph can eventually equal
that of the constant one, even when the germ has a nonzero
differential. The set of such germs generates the full field.
-/

noncomputable section

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice
  Filter Topology Discrete Finset
open scoped House

namespace ArithmeticLine

variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : AdelicModel K)

open PlaceModule.IntegralStructure RealFiltration Asymptotics Hyperrat
open scoped NNReal

variable (v : HeightOneSpectrum (𝓞 K))

local notation "V" => (A.lattices v)

private theorem graph_val (x : ℚ) (n : ℕ) :
    val ((V).lattice (graph A (x : K)) n) = -(n : ℝ) := by
  obtain ⟨g,left⟩ := primitive (K := K) x
  rw [← graph_rat,val_lattice,dim_line A left]
  simp
  ring

/-- Two rational graphs have the same reduction at depth n just
when the cross difference lies in the n-th power of the prime. -/
theorem reduction_iff (x y : ℚ) (n : ℕ) :
    (V).lattice (graph A (x : K)) n = (V).lattice (graph A (y : K)) n ↔
    (x.num : 𝓞 K)*(y.den : 𝓞 K) - (x.den : 𝓞 K)*(y.num : 𝓞 K) ∈ v.asIdeal ^ n := by
  by_cases e : x = y
  · subst y
    simp [mul_comm]
  let P := (V).lattice (graph A (x : K)) n
  let Q := (V).lattice (graph A (y : K)) n
  let d := (x.num : 𝓞 K)*(y.den : 𝓞 K) - (x.den : 𝓞 K)*(y.num : 𝓞 K)
  have valP : val P = -(n : ℝ) := graph_val A v x n
  have valQ : val Q = -(n : ℝ) := graph_val A v y n
  have h := graph_contact A v e n
  rw [Multiplicity.pair_overlap,Multiplicity.overlap,val_ball,Int.cast_natCast,
    Fintype.card_fin,Nat.cast_ofNat] at h
  change val (P ⊓ Q) - -(n*2 : ℝ) = min (n : ℝ) (divisor d v : ℝ) at h
  have iff' : d ∈ v.asIdeal ^ n ↔ (n : ℝ) ≤ (divisor d v : ℝ) := by
    rw [coe_divisor, RingOfIntegers.coe_eq_algebraMap, ← v.le_ord_iff_mem_pow
      (K := K) (show d ≠ 0 from cross_ne e)]
    exact_mod_cast Iff.rfl
  change P = Q ↔ d ∈ v.asIdeal ^ n
  rw [iff']
  constructor
  · intro eq
    rw [eq,inf_idem,valQ] at h
    linarith [min_le_right (n : ℝ) (divisor d v : ℝ)]
  intro le
  rw [min_eq_left le] at h
  have hp : P ⊓ Q = P := eq_of_le_of_val_le inf_le_left (by linarith)
  have hq : P ⊓ Q = Q := eq_of_le_of_val_le inf_le_right (by linarith)
  exact hp.symm.trans hq

private theorem clear_denominator {d a b : ℕ} {x : ℚ}
    (eq : x = 1 + d * (a : ℚ) / (1 + d * (b : ℚ))) (J : Ideal (𝓞 K))
    (mem : (d : 𝓞 K) ∈ J) : (x.num : 𝓞 K) - (x.den : 𝓞 K) ∈ J := by
  have cross : (x.num : ℚ) * (1 + d * (b : ℚ)) =
      (x.den : ℚ) * (1 + d * (b : ℚ) + d * (a : ℚ)) := by
    have e := (Rat.num_div_den x).trans eq
    have h : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have k : (1 + d * (b : ℚ)) ≠ 0 := by positivity
    field_simp at e
    linear_combination e
  have e : (x.num : 𝓞 K) * (1 + (d : 𝓞 K) * (b : 𝓞 K)) =
      (x.den : 𝓞 K) * (1 + (d : 𝓞 K)*(b : 𝓞 K) + (d : 𝓞 K)*(a : 𝓞 K)) := by
    exact_mod_cast cross
  have z : Ideal.Quotient.mk J (d : 𝓞 K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr mem
  apply Ideal.Quotient.eq.mp
  simpa only [map_mul,map_add,map_one,z,zero_mul,add_zero,mul_one] using
    congrArg (Ideal.Quotient.mk J) e

variable {I : Type} {U : Ultrafilter I} {L : U.Scale} {u : Hyperrat L}

/-- Each reduction eventually equals that of one. No bound uniform
in the primes or depths occurs in this assertion. -/
theorem local_reduction (h : u ∈ sameLimits L) (n : ℕ) :
    ∀ᶠ i in U, (V).lattice (graph A (term u i : K)) n = (V).lattice (graph A 1) n := by
  obtain ⟨x,hx,_,local'⟩ := h
  have eq : term u =ᶠ[U] x := Germ.coe_eq.mp (coe_term.trans hx.symm)
  let d := v.asIdeal.absNorm ^ n
  have pos : 0 < d := pow_pos (lt_trans Nat.zero_lt_one
    (NumberField.HeightOneSpectrum.one_lt_absNorm v)) n
  have mem : (d : 𝓞 K) ∈ v.asIdeal ^ n := by
    unfold d
    rw [Nat.cast_pow]
    exact Ideal.pow_mem_pow v.asIdeal.absNorm_mem n
  filter_upwards [eq,local' d pos] with i hi hi'
  obtain ⟨a,b,he⟩ := hi'
  rw [hi,← Rat.cast_one (α := K),reduction_iff]
  simpa using clear_denominator he (v.asIdeal ^ n) mem

private theorem real_limit (hu : u ∈ sameLimits L) :
    Tendsto (fun i => (term u i : ℝ)) U (𝓝 1) := by
  obtain ⟨x,hx,h,_⟩ := hu
  have eq : x =ᶠ[U] term u := Germ.coe_eq.mp (hx.trans coe_term.symm)
  exact h.congr' (eq.mono fun i e => congrArg (Rat.cast (K := ℝ)) e)

/-- Even the full lattices at every fixed prime and depth, together
with the limiting real coordinate, can agree with one and leave
an arbitrary value for the derivative. -/
theorem reduction_motion (L : U.Scale) :
    ∃ u : Hyperrat L, Tendsto (fun i => (term u i : ℝ)) U (𝓝 1) ∧
      (∀ (w : HeightOneSpectrum (𝓞 K)) (n : ℕ), ∀ᶠ i in U,
        (A.lattices w).lattice (graph A (term u i : K)) n =
        (A.lattices w).lattice (graph A 1) n) ∧
      (¬ (fun i => axisHeight A (graph A (term u i : K))) =o[U] L.1) ∧
      ∀ y, ∃ D : Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L), D u = y := by
  obtain ⟨u,hu,large,d⟩ := local_motion A L
  refine ⟨u,real_limit hu,fun w n => local_reduction A w hu n,?_,d⟩
  simpa only [axes] using large

theorem avoids_of_motion {M : Type*} [AddCommGroup M] [Module (Hyperrat L) M]
    [Module (smallHeightField L) M] (D : Derivation (smallHeightField L) (Hyperrat L) M)
    (move : D u ≠ 0) : ∀ᶠ i in U, term u i ≠ 0 ∧ term u i ≠ 1 := by
  refine Eventually.and (Ultrafilter.eventually_not.mpr ?_) (Ultrafilter.eventually_not.mpr ?_)
  · intro z
    have eq : u = 0 := (Hyperrat.eq_iff (a := u) (b := 0) (y := fun _ => 0) coe_term
      (by rfl)).mpr z
    exact move (by rw [eq,D.map_zero])
  intro o
  have eq : u = 1 := (Hyperrat.eq_iff (a := u) (b := 1) (y := fun _ => 1) coe_term
    (by rfl)).mpr o
  exact move (by rw [eq,D.map_one_eq_zero])

/-- It suffices to check a derivation on a generating set of the field. -/
theorem vanish_on_generators {M : Type*} [AddCommGroup M] [Module (Hyperrat L) M]
    [Module (smallHeightField L) M] (D : Derivation (smallHeightField L) (Hyperrat L) M)
    {S : Set (Hyperrat L)} (gen : Subfield.closure S = ⊤)
    (vanish : ∀ u ∈ S, D u = 0) : D = 0 := by
  apply Derivation.ext
  intro y
  have hy : y ∈ Subfield.closure S := by rw [gen]; exact Subfield.mem_top _
  change D y = 0
  refine Subfield.closure_induction (motive := fun z _ => D z = 0)
    vanish (by simp) ?_ ?_ ?_ ?_ hy
  · intro x y _ _ hx hy
    rw [map_add,hx,hy,zero_add]
  · intro x _ hx
    rw [map_neg,hx,neg_zero]
  · intro x _ hx
    by_cases h : x = 0
    · simp [h]
    have eq := D.leibniz x x⁻¹
    rw [mul_inv_cancel₀ h, hx,smul_zero,add_zero,D.map_one_eq_zero] at eq
    simpa [inv_smul_smul₀ h] using congrArg (x⁻¹ • ·) eq.symm
  intro x y _ _ hx hy
  rw [D.leibniz,hx,hy,smul_zero,smul_zero,add_zero]

/-- No nonzero relative derivation, even with values in a vector
space, depends only on the limiting real coordinate and the
reductions at every fixed place and depth. -/
theorem no_local_derivation {M : Type*} [AddCommGroup M] [Module (Hyperrat L) M]
    [Module (smallHeightField L) M] (D : Derivation (smallHeightField L) (Hyperrat L) M)
    (descend : ∀ u : Hyperrat L, Tendsto (fun i => (term u i : ℝ)) U (𝓝 1) →
      (∀ (w : HeightOneSpectrum (𝓞 K)) (n : ℕ), ∀ᶠ i in U,
        (A.lattices w).lattice (graph A (term u i : K)) n =
        (A.lattices w).lattice (graph A 1) n) → D u = D 1) : D = 0 := by
  refine vanish_on_generators D (generate L) fun u hu => ?_
  exact (descend u (real_limit hu) (fun w n => local_reduction A w hu n)).trans
    D.map_one_eq_zero

end ArithmeticLine
