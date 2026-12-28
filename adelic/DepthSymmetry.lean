import ConjugatePairing
import BundleProjection
import FixedDepth

/-!
# Reductions of individual weights

The conjugated symmetry fixes the reduction of every
weight separately. This includes the residue field model
and the models modulo all fixed powers of the prime.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule RealFiltration
  PlaceModule PlaceModule.IntegralStructure CatZeroCone CatZeroCone.Ultralimit
  FiltrationCone MetricLatticeHom Filter Topology Discrete Discrete.PartitionProfile
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {A D : X.M.Sub Unit} (ha : IsDefinableFrom X.steps A) (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ+)
  {E : Type} [CommRing E] {σ : 𝓞 F →+* E}
  {ℓ : E →+* _ ⧸ ((X.lattices v).place.ballInterval n).annihilator}
  (above : ℓ.comp σ = algebraMap (𝓞 F) _)
local notation "L" => (X.lattices v)
local notation "r" => (IntegralStructure.reductionAlong (LocalLattices.toIntegralStructure L)
  (n : ℕ) above)
local notation "w" => (Reduction.subspaceHom (ι := Unit) r)
local notation "V" => (MetricLatticeHom.mapUltralimit w)

variable (g : ℕ → LocalPerm) (t : ℕ → F) (ht : ∀ k, t k ≠ 0)
  (cong : ∃ m : ℕ → ℕ, ∀ k, t k = 1 + k.factorial * (m k : F))
local notation "ρ" => (relabelEquiv X g)
local notation "T" => (splitEquiv h t ht)
local notation "Φ" => (Equiv.trans ρ (Equiv.trans T (Equiv.symm ρ)))
local notation "e" => (regularAction Φ (conjugate_regular X h g t ht))

theorem relabel_depth (y x : X) :
    dist (V (ρ y)) (V (ρ x)) = dist (V y) (V x) := by
  have left := ((w).represents_mapUltralimit (relabel_represents X g y.represents_out)).tendsto_dist
    ((w).represents_mapUltralimit (relabel_represents X g x.represents_out))
  have right := ((w).represents_mapUltralimit y.represents_out).tendsto_dist
    ((w).represents_mapUltralimit x.represents_out)
  refine tendsto_nhds_unique left (right.congr fun k => ?_)
  let u := Symmetry.ofLocalPerm (g k)
  let ψ := (L).place.quotientAction ℓ ((L).placeAction u)
  have eq (z : X.M.Filtration) : (g k • z).map w = (z.map w).map ψ.subspaceHom :=
    (r).map_action (isEquivariant_reductionAlong n above ((L).isEquivariant u)) z
  rw [eq,eq,(isConeEmbedding_map (ψ.subspaceHom (ι := Unit)) ψ.app_inf).isometry.dist_eq]

include ha hd cong in
theorem congruent_depth (x : X) :
    V (T (boundedPart x)) = V (boundedPart x) := by
  obtain ⟨m,hm⟩ := cong
  let u (k : ℕ) := 1 + (k.factorial : 𝓞 F) * m k
  have eq : t = fun k => (u k : F) := by
    funext k
    rw [hm]
    simp [u]
  subst t
  exact fixed_regular_depth ha hd h v n above u ht (eventual_congruence m v) x

theorem reduction_parts {N : Type*} [CompleteMetricLattice N]
    (p : MetricLatticeHom (X.M.Sub Unit) N) {x y : X} (reg : boundedPart x = x)
    (pure : boundedPart y = 0) :
    p.mapUltralimit (x ∔ y) = p.mapUltralimit x ∔ p.mapUltralimit y := by
  have u : boundedPart (p.mapUltralimit x) = p.mapUltralimit x := by
    rw [boundedPart_map,reg]
  have a := p.isNormPreservingContraction_mapUltralimit
  have zero : p.mapUltralimit 0 = 0 := CatZeroCone.norm_eq_zero.mp (by rw [a.map_norm]; simp)
  apply a.map_coneAdd_of_inner_le
  rw [boundedPart_pairing _ _ u,boundedPart_map,pure,zero,
    boundedPart_pairing y x reg,pure,CatZeroCone.inner_zero_right,CatZeroCone.inner_zero_right]

include ha hd cong in
theorem weight_depth (x : X) : V (e x) = V x := by
  have fixed : V (Φ (boundedPart x)) = V (boundedPart x) := by
    apply dist_eq_zero.mp
    rw [← relabel_depth v n above g]
    change dist (V (ρ ((ρ).symm (T (ρ (boundedPart x)))))) (V (ρ (boundedPart x))) = 0
    rw [Equiv.apply_symm_apply,← relabel_regular,congruent_depth ha hd h v n above t ht cong,
      dist_self]
  have reg : boundedPart (Φ (boundedPart x)) = Φ (boundedPart x) := by
    rw [conjugate_regular,boundedPart_fixed]
  change V (Φ (boundedPart x) ∔ singularPart x) = V x
  rw [reduction_parts (X := X) w reg (boundedPart_singularPart x),fixed,
    ← reduction_parts (X := X) w (boundedPart_fixed x) (boundedPart_singularPart x),← parts_sum]

include ha hd cong in
theorem weight_residue (x : X) : v.red (e x) = v.red x :=
  weight_depth ha hd h v 1
    (LocalLattices.exists_ringHom_comp_eq_algebraMap X.toAdelicModel v _).choose_spec
    g t ht cong x

end JetGeometry
