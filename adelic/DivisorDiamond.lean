import DivisorOrder

/-!
# Meet and join for divisor pairings

The orders at a prime are totally ordered. The gcd and lcm
only permute the two local terms. No additivity of a local
pairing in its second argument is necessary.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice RealFiltration CatZeroCone FiltrationPairing
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}

variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
  (v : HeightOneSpectrum (𝓞 F))

include hm hn in
theorem order_gcd :
    divisor (m.gcd n : 𝓞 F) v = min (divisor (m : 𝓞 F) v) (divisor (n : 𝓞 F) v) := by
  have pos := Nat.gcd_pos_of_pos_left n hm
  refine le_antisymm (le_min (order_at_prime hm (Nat.gcd_dvd_left _ _) v)
    (order_at_prime hn (Nat.gcd_dvd_right _ _) v)) ?_
  apply min_divisor_le_of_mem_span (Nat.cast_ne_zero.mpr pos.ne')
  refine Ideal.mem_span_pair.mpr ⟨(m.gcdA n : 𝓞 F),(m.gcdB n : 𝓞 F),?_⟩
  have h := congrArg (Int.castRingHom (𝓞 F)) (Nat.gcd_eq_gcd_ab m n)
  simpa [mul_comm] using h.symm

include hm hn in
theorem order_lcm :
    divisor (m.lcm n : 𝓞 F) v = max (divisor (m : 𝓞 F) v) (divisor (n : 𝓞 F) v) := by
  have eq : ((m.gcd n : 𝓞 F) * (m.lcm n : 𝓞 F)) = (m : 𝓞 F) * (n : 𝓞 F) := by
    exact_mod_cast Nat.gcd_mul_lcm m n
  have nz : (m : 𝓞 F) * (n : 𝓞 F) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne')
  have h := congrArg (fun a => divisor a v) eq
  rw [divisor_mul (eq.trans_ne nz),divisor_mul nz,Finsupp.add_apply,Finsupp.add_apply,
    order_gcd hm hn] at h
  exact add_left_cancel (h.trans (min_add_max _ _).symm)

include hm hn in
theorem pair_gcd_lcm (y x : X.M.Filtration) :
    (X.pairing (m.gcd n)).pair y x + (X.pairing (m.lcm n)).pair y x =
      (X.pairing m).pair y x + (X.pairing n).pair y x := by
  classical
  let supp (u : ℕ) := (divisor (u : 𝓞 F)).support
  let s := (supp (m.gcd n) ∪ supp (m.lcm n)) ∪ (supp m ∪ supp n)
  have a : (divisor (m.gcd n : 𝓞 F)).support ⊆ s :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have b : (divisor (m.lcm n : 𝓞 F)).support ⊆ s :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have c : (divisor (m : 𝓞 F)).support ⊆ s :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have d : (divisor (n : 𝓞 F)).support ⊆ s :=
    Finset.subset_union_right.trans Finset.subset_union_right
  rw [X.pair_eq_of_subset a,X.pair_eq_of_subset b,X.pair_eq_of_subset c,X.pair_eq_of_subset d]
  simp only [GlobalLattices.pair,Filtration.pow_unit,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [order_gcd hm hn,order_lcm hm hn]
  rcases le_total (divisor (m : 𝓞 F) w) (divisor (n : 𝓞 F) w) with l|r
  · rw [min_eq_left l,max_eq_right l]
  rw [min_eq_right r,max_eq_left r,add_comm]

include hm hn in
theorem excess_gcd_lcm (S D : X.M.Sub Unit) :
    let E (j : ℕ) := (X.pairing j).pair (indicator S) (indicator D) -
      Real.log j * dim (S ⊓ D)
    E (m.gcd n) + E (m.lcm n) = E m + E n := by
  have log : Real.log (m.gcd n) + Real.log (m.lcm n) = Real.log m + Real.log n := by
    have g := Nat.gcd_pos_of_pos_left n hm
    have l := Nat.lcm_pos hm hn
    rw [← Real.log_mul (by positivity) (by positivity),← Real.log_mul (by positivity)
      (by positivity),← Nat.cast_mul,← Nat.cast_mul,Nat.gcd_mul_lcm]
  dsimp only
  linear_combination pair_gcd_lcm (X := X) hm hn (indicator S) (indicator D) -
    dim (S ⊓ D) * log

end JetGeometry
