import IsolatePlace

/-!
# A pivot at a finite place

In the quotient by the nth power of a maximal ideal,
an entry of least order divides every entry. Work
with representatives in the ring of integers.
-/

noncomputable section
open ValuedModule RankModule Matrix MetricLattice
namespace HeightGeometry.Tower

variable {O I J H : Type} [CommRing O] {M : RankModule O}
  [Fintype I] [Fintype J] [Fintype H]
open NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
  {n : ℕ}

theorem principal_mod_power {a : 𝓞 F} {e : ℕ} (le : e ≤ n)
    (ha : a ∈ v.asIdeal^e) (low : a ∉ v.asIdeal^(e+1)) :
    Ideal.span {a} ⊔ v.asIdeal^n = v.asIdeal^e := by
  have mem : Ideal.span {a} ≤ v.asIdeal^e :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
  obtain ⟨I,eq⟩ := Ideal.dvd_iff_le.mpr mem
  have cop : IsCoprime I v.asIdeal := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra ne
    have h := v.isMaximal.eq_of_le ne le_sup_right
    have inc : I ≤ v.asIdeal := le_sup_left.trans_eq h.symm
    have contains : Ideal.span {a} ≤ v.asIdeal^(e+1) := by
      rw [eq,pow_succ]
      exact mul_le_mul_right inc _
    exact low (contains (Ideal.subset_span (Set.mem_singleton a)))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [eq,pow_add,← Ideal.mul_sup,Ideal.isCoprime_iff_sup_eq.mp (cop.pow_right (n := k)),
    Ideal.mul_top]

theorem entry_mod_power {a b : 𝓞 F} {e : ℕ} (le : e ≤ n)
    (ha : a ∈ v.asIdeal^e) (low : a ∉ v.asIdeal^(e+1)) (hb : b ∈ v.asIdeal^e) :
    ∃ c : 𝓞 F, b - a*c ∈ v.asIdeal^n := by
  rw [← principal_mod_power v le ha low] at hb
  obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hx
  exact ⟨c,by rwa [← eq,add_sub_cancel_left]⟩

omit [Fintype I] [Fintype J] in
theorem pivot (p : Matrix I J (𝓞 F))
    (h : ¬ ∀ i j, p i j ∈ v.asIdeal^n) :
    ∃ i j, p i j ∉ v.asIdeal^n ∧
      ∀ k l, ∃ c : 𝓞 F, p k l - p i j*c ∈ v.asIdeal^n := by
  classical
  let good (e : ℕ) := ∀ i j, p i j ∈ v.asIdeal^e
  let e := Nat.findGreatest good n
  have all : good e := Nat.findGreatest_spec (Nat.zero_le n) (by simp [good])
  have lt : e < n := lt_of_le_of_ne (Nat.findGreatest_le n) (fun u => h (u ▸ all))
  have fail : ¬ ∀ i j, p i j ∈ v.asIdeal^(e+1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self e) lt
  push Not at fail
  obtain ⟨i,j,low⟩ := fail
  exact ⟨i,j,fun m => low (Ideal.pow_le_pow_right lt m),
    fun k l => entry_mod_power v lt.le (all i j) low (all k l)⟩

end HeightGeometry.Tower
