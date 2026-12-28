import OptimalSamples

/-!
# The common budget for rational primes

A rational prime accounts for all places above it.
These sets of places are disjoint. The budget holds for
any finite set of rational primes and any real depths.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open IsDedekindDomain Finset
open scoped House
local notation "U" => (hyperfilter ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))

open scoped fwdDiff
local notation "resp(" p "," y "," d "," t ")" =>
  (BusemannPairing.excess (FiltrationCone.divisorPairing X p) y ((t : ℝ≥0) • d))
local notation "R(" p "," y "," d "," t ")" =>
  (BusemannPairing.excess (FiltrationCone.divisorPairing X ((p : Nat.Primes) : ℕ)) y
    ((t : ℝ≥0) • d))
open HeightGeometry

theorem public_contacts (u : 𝓞 F) (y d : X) (t : ℝ≥0) :
    resp(u,y,d,t) =
      ∑ v ∈ (divisor u).support, contact v y d (divisor u v * t) := by
  simp only [BusemannPairing.excess,divisorPairing_pair subset_rfl,
    normalizedLogAbsNorm_eq_sum_of_subset (u := u) subset_rfl,contact,
    CatZeroCone.inner_smul_right,NNReal.coe_mul,Finset.sum_mul,← Finset.sum_sub_distrib,
    mul_sub,smul_smul]
  apply sum_congr rfl
  intro v _
  ring

theorem prime_budget {y d : X} {b : ℝ} (hy : HeightLE y b) (hd : HeightLE d 0)
    (s : Finset Nat.Primes) (t : Nat.Primes → ℝ≥0) :
    ∑ p ∈ s, R(p,y,d,t p) ≤ b := by
  classical
  let e (p : Nat.Primes) := divisor ((p : ℕ) : 𝓞 F)
  let V := fun p => (e p).support
  have disj : (s : Set Nat.Primes).PairwiseDisjoint V := by
    intro p _ q _ ne
    have cop : Nat.Coprime (p:ℕ) (q:ℕ) :=
      (Nat.coprime_primes p.property q.property).mpr (fun h => ne (Subtype.ext h))
    have one : IsCoprime ((p:ℕ) : 𝓞 F) ((q:ℕ) : 𝓞 F) := by
      simpa only [map_natCast] using cop.isCoprime.map (Int.castRingHom (𝓞 F))
    refine Finset.disjoint_left.mpr fun v hv hq => ?_
    exact (one.divisor_eq_zero_or v).elim (Finsupp.mem_support_iff.mp hv)
      (Finsupp.mem_support_iff.mp hq)
  let r := fun v => ∑ p ∈ s, e p v * t p
  have cap : ∑ v ∈ s.biUnion V, contact v y d (r v) ≤ b := by
    simpa using contact_budget (s.biUnion V) r hy hd
  rw [sum_biUnion disj] at cap
  refine le_trans (sum_le_sum fun p hp => ?_) cap
  rw [public_contacts]
  exact sum_le_sum fun v _ => contact_mono v y d (single_le_sum
    (f := fun j => e j v * t j) (fun _ _ => zero_le) hp)

theorem prime_isolated {y d : X} {b : ℝ} (hy : HeightLE y b) (hd : HeightLE d 0)
    {p : Nat.Primes} {a : ℝ≥0} (full : R(p,y,d,a) = b)
    {q : Nat.Primes} (ne : q ≠ p) (t : ℝ≥0) : R(q,y,d,t) = 0 := by
  have cap := prime_budget hy hd {q,p} (fun j => if j = p then a else t)
  have le : R(q,y,d,t) ≤ 0 := by simpa [ne,full] using cap
  exact le_antisymm le (sub_nonneg.mpr
    ((X.divisorPairing ((q:ℕ) : 𝓞 F)).inner_le _ _))

end JetGeometry
