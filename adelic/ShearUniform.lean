import IndexTails

/-!
# One error bound for all divisors at a stage

For two truncated flags the sum of the absolute local
errors tends to zero. The same estimate works for any
finite set of places and all nonnegative local scales.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  PlaceModule PlaceModule.IntegralStructure RealFiltration CatZeroCone AdelicModel
  Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}
local notation "Places" => (HeightOneSpectrum (𝓞 F))

variable {A C D : X.M.Sub Unit}
  (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (g : IsCompl A C)
local notation "W" => (shearSource A C D)
local notation "p" => (sumRow (𝓞 F))
local notation "t(" k "," a ")" => (1 + (Nat.factorial k : F) * (a : F))

theorem factorial_shear_nonzero (k a : ℕ) : t(k,a) ≠ 0 := by
  exact_mod_cast (by positivity : 1 + k.factorial * a ≠ 0)

include ha hc hd h g in
theorem shear_uniform :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ k a : ℕ,
    ∀ (x y : X.M.Filtration) (B R : ℝ≥0) (T : Finset Places) (e : Places → ℝ≥0),
    let u := (splitScale h t(k,a) (factorial_shear_nonzero _ _)).subspaceHom (ι := Unit)
    let f := (splitScale g t(k,a) (factorial_shear_nonzero _ _)).subspaceHom (ι := Unit)
    let z := y.truncate B
    let w := x.truncate R
    ∑ v ∈ T, v.normalizedLogNorm * |(X.lattices v).pairing.pair (z.map u) (e v • w.map u) -
      (X.lattices v).pairing.pair (z.map f) (e v • w.map f)| ≤ 2 * B * (8 * d k) := by
  have hw := shear_source_defined ha hc hd
  let M : X.Presentation ((W).map ((p).mapAlgebraMap F)) := ⟨⟨W,hw⟩,p,1,rfl⟩
  obtain ⟨d,lim,total⟩ := local_tails (X := X) hw p
  refine ⟨d,lim,?_⟩
  intro k a x y B R T e u f z w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (total k T) (by norm_num : (0:ℝ) ≤ 8)) (by positivity))
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_left_comm 8 v.normalizedLogNorm,mul_left_comm _ v.normalizedLogNorm]
  apply mul_le_mul_of_nonneg_left _ v.normalizedLogNorm_pos.le
  let c : 𝓞 F := k.factorial * a
  have ne : 1 + algebraMap (𝓞 F) F c ≠ 0 := by
    simpa [c] using (factorial_shear_nonzero (F := F) k a)
  let L := X.lattices v
  have est := shear_probe L.toIntegralStructure h g (M.hasFiniteIndex v) c ne
    (Nat.log v.p k) (L.pow_le_annihilator _ (factorial_depth v k a))
    (e v • w) y ((isBounded_truncate x R).smul (e v)) B
  simpa [c,u,f,w,z,RealFiltration.map_smul] using est

include ha hc hd h g in
theorem shear_divisors :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ k a m : ℕ,
    ∀ (x y : X.M.Filtration) (B R : ℝ≥0),
    let u := (splitScale h t(k,a) (factorial_shear_nonzero _ _)).subspaceHom (ι := Unit)
    let f := (splitScale g t(k,a) (factorial_shear_nonzero _ _)).subspaceHom (ι := Unit)
    let z := y.truncate B
    let w := x.truncate R
    |(X.pairing m).pair (z.map u) (w.map u) -
      (X.pairing m).pair (z.map f) (w.map f)| ≤ 2 * B * (8 * d k) := by
  classical
  obtain ⟨d,lim,bound⟩ := shear_uniform ha hc hd h g
  refine ⟨d,lim,?_⟩
  intro k a m x y B R u f z w
  let T := (divisor (m : 𝓞 F)).support
  rw [X.pair_eq_of_subset (s := T) subset_rfl,X.pair_eq_of_subset (s := T) subset_rfl]
  simp only [GlobalLattices.pair,Filtration.pow_unit,← Finset.sum_sub_distrib,← mul_sub]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine le_trans ?_ (bound k a x y B R T (divisor (m : 𝓞 F)))
  refine Finset.sum_le_sum fun v _ => ?_
  rw [abs_mul,abs_of_nonneg v.normalizedLogNorm_pos.le]

end JetGeometry
