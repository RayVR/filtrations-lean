import ShearPair

/-!
# The sum of the local errors tends to zero

At each place above p take the largest j with p^j ≤ k.
The depth tends to infinity. The indices of one fixed
presentation give a summable bound at all stages.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  PlaceModule PlaceModule.IntegralStructure RealFiltration CatZeroCone AdelicModel
  Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}
local notation "Places" => (HeightOneSpectrum (𝓞 F))

theorem factorial_depth (v : Places) (k b : ℕ) :
    (k.factorial : 𝓞 F) * b ∈ v.asIdeal ^ (Nat.log v.p k) := by
  rcases eq_or_ne k 0 with rfl | pos
  · simp
  let j := Nat.log v.p k
  obtain ⟨a,eq⟩ := Nat.dvd_factorial (pow_pos v.prime_p.pos j)
    (Nat.pow_log_le_self v.p pos)
  have mem : (v.p : 𝓞 F)^j ∈ v.asIdeal ^ j :=
    Ideal.pow_mem_pow (v.natCast_mem_iff.mpr dvd_rfl) j
  rw [eq,Nat.cast_mul,Nat.cast_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ mem)

variable {ι : Type} [Fintype ι] {S : X.M.Sub ι}
  (hs : IsDefinableFrom X.steps S) (p : Matrix Unit ι (𝓞 F))

include hs in
theorem local_tails :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ k : ℕ, ∀ T : Finset Places,
      ∑ v ∈ T, v.normalizedLogNorm * ((X.lattices v).index p S -
        (X.lattices v).truncatedIndex p S (Nat.log v.p k)) ≤ d k := by
  let H : X.Presentation (S.map (p.mapAlgebraMap F)) := ⟨⟨S,hs⟩,p,1,rfl⟩
  let total := fun v : Places => v.normalizedLogNorm * (X.lattices v).index p S
  let tail := fun (k : ℕ) (v : Places) => v.normalizedLogNorm * ((X.lattices v).index p S -
    (X.lattices v).truncatedIndex p S (Nat.log v.p k))
  have paid : Summable total := H.hasSum_index.summable
  have le (k : ℕ) (v : Places) : tail k v ≤ total v :=
    mul_le_mul_of_nonneg_left (sub_le_self _ ((X.lattices v).truncatedIndex_nonneg ..))
      v.normalizedLogNorm_pos.le
  have nonneg (k : ℕ) (v : Places) : 0 ≤ tail k v :=
    mul_nonneg v.normalizedLogNorm_pos.le (sub_nonneg.mpr (le_ciSup (H.hasFiniteIndex v) _))
  have lim (v : Places) : Tendsto (fun k => tail k v) atTop (𝓝 0) := by
    have big : Tendsto (Nat.log v.p) atTop atTop := by
      apply tendsto_atTop.2
      intro i
      exact (eventually_ge_atTop (v.p ^ i)).mono fun _ hk =>
        Nat.le_log_of_pow_le v.prime_p.one_lt hk
    have up : Tendsto (fun k => (X.lattices v).truncatedIndex p S (Nat.log v.p k))
        atTop (𝓝 ((X.lattices v).index p S)) :=
      (tendsto_atTop_ciSup ((X.lattices v).truncatedIndex_mono p S) (H.hasFiniteIndex v)).comp big
    simpa only [sub_self,mul_zero] using
      (up.const_sub ((X.lattices v).index p S)).const_mul v.normalizedLogNorm
  refine ⟨fun k => ∑' v, tail k v,?_,fun k T => ?_⟩
  · have sum := tendsto_tsum_of_dominated_convergence (f := tail) (g := fun _ => 0) paid lim
      (Eventually.of_forall fun k v => by rw [Real.norm_eq_abs,abs_of_nonneg (nonneg k v)]; exact le k v)
    simpa only [tsum_zero] using sum
  exact (Summable.of_nonneg_of_le (nonneg k) (le k) paid).sum_le_tsum T (fun v _ => nonneg k v)

end JetGeometry
