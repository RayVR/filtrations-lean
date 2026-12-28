import ScaleIndex
import DivisorLift
import New.Model.Adelic.LocalPairing

/-!
# Contact at all primes of a moving integer

Two fixed presentations pay for all local losses. The error
bound is independent of the multiplier and its prime divisors.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice RealFiltration CatZeroCone FiltrationPairing
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}
  {A C D S : X.M.Sub Unit}
  (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (g : IsCompl A C)

local notation "W" => (splitLift A D C)
local notation "G" => (Sub.directSum A D)
local notation "p₀" => (scaleRow (0 : 𝓞 F))
local notation "p₁" => (scaleRow (1 : 𝓞 F))

include ha hc hd h g in
theorem place_divisibility (v : HeightOneSpectrum (𝓞 F)) (t : 𝓞 F)
    (nt : algebraMap (𝓞 F) F t ≠ 0) {i : ℕ} (mem : t ∈ v.asIdeal ^ i) :
    (i:ℝ) * dim C ≤ (X.lattices v).pairing.pair
        (indicator ((splitScale h _ nt).app C)) ((i:ℝ≥0) • indicator D) +
        ((X.lattices v).index p₀ W + (X.lattices v).index p₁ G) := by
  let L := X.lattices v
  have hw : IsDefinableFrom X.steps W := (ha.directSum hd).infComap _ hc
  let B : X.Presentation ((W).map ((p₀).mapAlgebraMap F)) :=
    ⟨⟨W,hw⟩,p₀,1,rfl⟩
  let J : X.Presentation ((G).map ((p₁).mapAlgebraMap F)) :=
    ⟨⟨G,ha.directSum hd⟩,p₁,1,rfl⟩
  let P : X.Presentation ((W).map ((scaleRow t).mapAlgebraMap F)) :=
    ⟨⟨W,hw⟩,scaleRow t,1,rfl⟩
  have loss := scaled_index L.toIntegralStructure h g (B.hasFiniteIndex v)
    (J.hasFiniteIndex v) t nt
  have hit := divisor_contact L.toIntegralStructure (C := C) h t i
    (L.pow_le_annihilator _ mem) nt (P.hasFiniteIndex v)
  exact hit.trans (add_le_add le_rfl loss)

include ha hc hd h g in
theorem sum_divisor_contact :
    ∃ E : ℝ, ∀ (n : ℕ) (pos : (n:F) ≠ 0) (m : ℕ), m ∣ n →
    Real.log m * dim C ≤ (X.pairing m).pair
      (indicator ((splitScale h _ pos).app C)) (indicator D) + E := by
  classical
  have hw : IsDefinableFrom X.steps W := (ha.directSum hd).infComap _ hc
  let B : X.Presentation ((W).map ((p₀).mapAlgebraMap F)) :=
    ⟨⟨W,hw⟩,p₀,1,rfl⟩
  let J : X.Presentation ((G).map ((p₁).mapAlgebraMap F)) :=
    ⟨⟨G,ha.directSum hd⟩,p₁,1,rfl⟩
  refine ⟨X.η B.A + B.p.hadamardSize - X.η B.kernel +
    (X.η J.A + J.p.hadamardSize - X.η J.kernel),?_⟩
  intro n pos m hm
  let u := (m : 𝓞 F)
  let t := (n : 𝓞 F)
  let s := (divisor u).support
  let Y := (splitScale h _ pos).app C
  have nt : algebraMap (𝓞 F) F t ≠ 0 := by simpa [t] using pos
  have atPrime (v : HeightOneSpectrum (𝓞 F)) :
      (divisor u v : ℝ) * dim C ≤
        (X.lattices v).pairing.pair (indicator Y) (divisor u v • indicator D) +
        ((X.lattices v).index p₀ W + (X.lattices v).index p₁ G) := by
    obtain ⟨i,ord,mem⟩ := exists_divisor_eq u v
    have mem' : t ∈ v.asIdeal ^ i := by
      obtain ⟨b,rfl⟩ := hm
      simp only [t,Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ mem
    rw [ord]
    simpa [Y,t] using place_divisibility ha hc hd h g v t nt mem'
  have orders : ∑ v ∈ s, v.normalizedLogNorm * (divisor u v : ℝ) = Real.log m := by
    simp [s,u,← normalizedLogAbsNorm_eq_sum_of_subset]
  rw [← orders, Finset.sum_mul, X.pair_eq_of_subset (u := u) (s := s) subset_rfl,
    GlobalLattices.pair]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add
    (B.sum_mul_index_le s)
    (J.sum_mul_index_le s)))
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [Filtration.pow_unit,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (atPrime v) v.normalizedLogNorm_pos.le

end JetGeometry
