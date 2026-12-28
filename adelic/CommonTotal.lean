import CommonLoss

/-!
# Total loss under simultaneous change of both flags

Only the common part of the two divisors contributes
a term that can grow. The bound is uniform in the flags
after truncation, and in both integers.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice Finset
  PlaceModule PlaceModule.IntegralStructure RealFiltration CatZeroCone AdelicModel
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}
  {A D : X.M.Sub Unit} (ha : IsDefinableFrom X.steps A) (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D)
local notation "p" => (scaleRow (1 : 𝓞 F))
local notation "G" => (Sub.directSum A D)

include ha hd h in
theorem common_total :
    ∃ E : ℝ, ∀ n : ℕ, ∀ hn : 0 < n, ∀ m : ℕ, 0 < m →
    ∀ (y x : X.M.Filtration) (B R : ℝ≥0),
    let u := y.truncate B
    let w := x.truncate R
    let f := splitScale h (n : F) (Nat.cast_ne_zero.mpr hn.ne')
    let j := f.subspaceHom (ι := Unit)
    |(X.pairing m).pair (u.map j) (w.map j) - (X.pairing m).pair u w| ≤
      (16 + 2 * R) * B * (E + Real.log (m.gcd n)) := by
  classical
  let H : X.Presentation ((G).map ((p).mapAlgebraMap F)) := ⟨⟨G,ha.directSum hd⟩,p,1,rfl⟩
  obtain ⟨E,bound⟩ := scalar_index_total X
  refine ⟨X.η H.A + H.p.hadamardSize - X.η H.kernel + E,?_⟩
  intro n hn m hm y x B R u w f j
  let s := (divisor (m : 𝓞 F)).support
  let J := fun v => (X.lattices v).index
    ((n : 𝓞 F) • (1 : Matrix Unit Unit (𝓞 F))) (⊤ : X.M.Sub Unit)
  let K := fun v => (X.lattices v).index p G
  let cost := fun v => K v + (J v - divisor (n : 𝓞 F) v) + divisor (m.gcd n : 𝓞 F) v
  have sum : ∑ v ∈ s, v.normalizedLogNorm * cost v ≤
      X.η H.A + H.p.hadamardSize - X.η H.kernel + E + Real.log (m.gcd n) := by
    simp only [cost,mul_add,sum_add_distrib]
    refine add_le_add (add_le_add (H.sum_mul_index_le s) (bound n hn s)) ?_
    simpa using sum_normalizedLogNorm_mul_divisor_le s (m.gcd n : 𝓞 F)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sum (by positivity))
  rw [X.pair_eq_of_subset (s := s) subset_rfl,X.pair_eq_of_subset (s := s) subset_rfl]
  simp only [GlobalLattices.pair,Filtration.pow_unit,← sum_sub_distrib,← mul_sub,mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun v _ => ?_
  rw [abs_mul,abs_of_nonneg v.normalizedLogNorm_pos.le,mul_left_comm _ v.normalizedLogNorm]
  exact mul_le_mul_of_nonneg_left (common_loss X n hn h ha hd v m hm y x B R)
    v.normalizedLogNorm_pos.le

end JetGeometry
