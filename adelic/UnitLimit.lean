import UnitPairing
import RelabelHeight
import BoundedPart

/-!
# Fixed prime pairings under a sequence of local units

For each fixed prime the local error on bounded probes
vanishes at any divergent scale. Pass to both limits of
truncations to obtain the identity on the regular component.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule RealFiltration
  CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {A D : X.M.Sub Unit} (ha : IsDefinableFrom X.steps A) (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (v : HeightOneSpectrum (𝓞 F))
  (t : ℕ → 𝓞 F) (pos : ∀ k, (t k : F) ≠ 0)
  (unit : ∀ᶠ k in hyperfilter ℕ, 1 - t k ∈ v.asIdeal)
local notation "e" => (splitEquiv h (fun k => (t k : F)) pos)
local notation "p" => (scaleRow (1 : 𝓞 F))
local notation "f" => (fun k => splitScale h (t k : F) (pos k))
variable {q : ℕ → ℝ≥0} (positive : ∀ k, 0 < q k)
  (large : Tendsto (fun k => (q k : ℝ)) (hyperfilter ℕ) atTop)
local notation "Bv" => (FiltrationPairing.atScales
  (PlaceModule.IntegralStructure.pairing (ι := Unit)
    (LocalLattices.toIntegralStructure (X.lattices v))) positive)
local notation "pair" => (BusemannPairing.pair Bv)

include ha hd in
theorem split_index : (X.lattices v).HasFiniteIndex p (A.directSum D) :=
  ⟨_,Set.forall_mem_range.mpr
    (X.truncatedIndex_le ⟨A.directSum D,ha.directSum hd⟩ p v)⟩

include ha hd unit large in
theorem unit_truncated (y x : X) (B R : ℝ≥0) :
    pair (e (y.truncate B)) (e (x.truncate R)) = pair (y.truncate B) (x.truncate R) := by
  let L := X.lattices v
  let Q : FiltrationPairing (X.M.Sub Unit) 1 := L.pairing
  let K := L.index p (A.directSum D)
  have hy := y.represents_out.truncate B
  have hx := x.represents_out.truncate R
  have one := Q.tendsto_atScales positive (actions_represent f hy)
    (actions_represent f hx)
  have two := Q.tendsto_atScales positive hy hx
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_tendsto_of_tendsto (one.sub two).abs
    (large.const_div_atTop (2 * B * (8*K))) ?_) (abs_nonneg _)
  filter_upwards [unit] with k hu
  rw [← sub_div,abs_div,abs_of_nonneg (q k).coe_nonneg]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have est := row_probe L h (split_index ha hd v) le_rfl (t := t k)
    (fun m => by rw [row_image_at_prime L A D m hu]; exact addition_defect L h (split_index ha hd v) m)
    (pos k)
    (q k • (x.out k).truncate R) (y.out k)
    ((isBounded_truncate _ _).smul _) B
  rw [RealFiltration.map_smul] at est
  exact est

theorem truncated_to_regular (Q : BusemannPairing X 1) (T V : X → X)
    (ce : Continuous T) (cv : Continuous V)
    (y x : X) (same : ∀ B R : ℝ≥0,
      Q.pair (T (y.truncate B)) (T (x.truncate R)) = Q.pair (V (y.truncate B)) (V (x.truncate R))) :
    Q.pair (T (boundedPart y)) (T (boundedPart x)) = Q.pair (V (boundedPart y)) (V (boundedPart x)) := by
  have c (z : X) : Continuous (fun w => Q.pair z w) :=
    (LipschitzWith.of_le_add_mul' (‖z‖ * 1) fun b d => by
      linarith only [Q.pair_sub_pair_le_mul_dist_right z b d]).continuous
  have first (R : ℝ≥0) :
      Q.pair (T (boundedPart y)) (T (x.truncate R)) = Q.pair (V (boundedPart y)) (V (x.truncate R)) := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((Q.continuous_pair _).continuousAt.tendsto.comp
        (ce.continuousAt.tendsto.comp (tendsto_boundedPart y)))
      ((Q.continuous_pair _).continuousAt.tendsto.comp
        (cv.continuousAt.tendsto.comp (tendsto_boundedPart y))) ?_
    exact .of_forall fun _ => same _ _
  refine tendsto_nhds_unique_of_eventuallyEq
    ((c _).continuousAt.tendsto.comp (ce.continuousAt.tendsto.comp (tendsto_boundedPart x)))
    ((c _).continuousAt.tendsto.comp (cv.continuousAt.tendsto.comp (tendsto_boundedPart x))) ?_
  exact .of_forall fun _ => first _

include ha hd unit large in
theorem unit_regular (y x : X) :
    pair (e (boundedPart y)) (e (boundedPart x)) = pair (boundedPart y) (boundedPart x) :=
  truncated_to_regular Bv e id (actions_embedding X f).isometry.continuous continuous_id y x
    (unit_truncated ha hd h v t pos unit positive large y x)

end JetGeometry
