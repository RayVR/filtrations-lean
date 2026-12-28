import OrderElements

/-!
# Two integral scalars that single out one place

The first scalar has exactly the chosen order.
The two generate the corresponding prime ideal power.
At every other prime at least one scalar is a unit.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))


theorem away_unit {a : 𝓞 F} (h : a ∉ v.asIdeal) : a ≠ 0 ∧ divisor a v = 0 := by
  refine ⟨fun e => h (e ▸ v.asIdeal.zero_mem),?_⟩
  obtain ⟨k,p,mem⟩ := exists_divisor_eq a v
  have z : k = 0 := by
    by_contra ne
    exact h ((Ideal.pow_le_self ne : v.asIdeal^k ≤ v.asIdeal) mem)
  rw [p,z,Nat.cast_zero]

theorem separate_places (n : ℕ) :
    ∃ a b : 𝓞 F, a ≠ 0 ∧ divisor a v = n ∧ b ∈ v.asIdeal^n ∧
      ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v →
        (a ≠ 0 ∧ divisor a w = 0) ∨ (b ≠ 0 ∧ divisor b w = 0) := by
  obtain ⟨a,ha,ord⟩ := positive_order v n
  obtain ⟨k,p,mem⟩ := exists_divisor_eq a v
  have same : k = n := by exact_mod_cast p.symm.trans ord
  subst k
  obtain ⟨b,g⟩ := IsDedekindDomain.exists_eq_span_pair mem ha
  have hb : b ∈ v.asIdeal^n := by
    rw [g]
    exact Ideal.subset_span (by simp)
  refine ⟨a,b,ha,ord,hb,?_⟩
  intro w ne
  by_cases u : a ∈ w.asIdeal
  · right
    apply away_unit
    intro t
    have incl : v.asIdeal^n ≤ w.asIdeal := by
      rw [g]
      exact Ideal.span_le.mpr (Set.pair_subset_iff.mpr ⟨u,t⟩)
    have le : v.asIdeal ≤ w.asIdeal := fun c hc =>
      w.isPrime.mem_of_pow_mem n (incl (Ideal.pow_mem_pow hc n))
    exact ne (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top le).symm)
  exact Or.inl (away_unit _ u)

end HeightGeometry.Tower
