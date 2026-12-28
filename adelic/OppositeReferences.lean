import WeightCopies

/-!
# A reference with an opposite

If both ends have height zero, a weight that splits
their sum has zero contact with either end. A complementary
pair in one copy has this property for every weight
in the other copy.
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
open MetricLattice CompleteMetricLattice
open Multiplicity (represents_indicators)
local notation "pt(" G ")" => (ofFamily U (fun k => indicator (G k)) : X)
local notation "join(" G "," s ")" => (ofFamily U
  (fun k => indicator (Finset.sup s (fun i => G i k))) : X)
open HeightGeometry
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "ref(" B ")" => (ofConst U (indicator B) : X)
open scoped fwdDiff
local notation "L" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 0))
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 1))
local notation "act" => (fun f : ℕ → X.M.Hom X.M => Ultralimit.map
  (𝒰 := hyperfilter ℕ) (fun k => RealFiltration.map
    (ValuedModule.Reduction.subspaceHom (ι := Unit) (ValuedModule.Hom.toReduction (f k)))))
local notation "even" => (act (fun _ => L))
local notation "cp(" B ")" => (Reduction.app (Hom.toReduction L) B)
local notation "pull(" σ ")" => (Equiv.symm (relabelEquiv X σ))
local notation "oddCopy" => (act (fun _ => R))
local notation "back(" B ")" => (RealFiltration.shift (indicator B) (-1))
local notation "inverseRef(" B ")" => (ofConst U back(B) : X)

theorem opposite_contact {d w y : X} (free : HeightLE d 0) (free' : HeightLE w 0)
    (opp : d ∔ w = 0) (eq : ⟪y,d⟫ + ⟪y,w⟫ = 0)
    (v : V) (t : ℝ≥0) : contact v y d t = 0 := by
  have hd : HeightLE (t • d) 0 := by simpa using free.smul t
  have hw : HeightLE (t • w) 0 := by simpa using free'.smul t
  have sharp : v.pairing.pair (t • w) (t • d) ≤ 1 * ⟪t • w,t • d⟫ := by
    rw [one_mul,no_contact hw hd]
  have law := v.pairing.pair_add_inner_le_pair_coneAdd_of_pair_le y sharp
  rw [← smul_coneAdd,opp,smul_zero,BusemannPairing.zero_right,one_mul,
    CatZeroCone.inner_comm (t • w),CatZeroCone.inner_smul_right] at law
  have same : v.pairing.pair y (t • d) = ⟪y,t • d⟫ := by
    refine le_antisymm ?_ (v.pairing.inner_le_pairing ..)
    rw [CatZeroCone.inner_smul_right]
    linarith only [law,congrArg ((t:ℝ) * ·) eq]
  rw [contact,same,sub_self,mul_zero]

omit [NumberField F] in
theorem complements_sum {M : RankModule F} {B A : M.Sub Unit} (h : IsCompl B A) :
    indicator B ∔ indicator A = RealFiltration.const 1 := by
  rw [indicator_coneAdd_indicator,h.inf_eq_bot,h.sup_eq_top]
  apply RealFiltration.ext
  intro a
  simp only [step_sup,step_smul two_ne_zero,step_indicator,RealFiltration.const,step_shift,
    step_zero,NNReal.coe_two]
  split_ifs <;> first | linarith | simp

theorem copy_opposite {A B : X.M.Sub Unit} (h : IsCompl A B) :
    ref(cp(B)) ∔ inverseRef(cp(A)) = 0 := by
  have pair := (copied_complement X (Symmetry.copy 0) h).symm
  rw [← isConeEmbedding_ofConst.map_coneAdd,RealFiltration.coneAdd_shift,complements_sum pair,
    RealFiltration.const,RealFiltration.shift_shift,add_neg_cancel,RealFiltration.shift_zero,
    isConeEmbedding_ofConst.map_zero]

theorem odd_splits {A B : X.M.Sub Unit} (h : IsCompl A B) (x : X.M.Filtration) :
    ⟪Symmetry.copy 1 • x,indicator cp(B)⟫ + ⟪Symmetry.copy 1 • x,back(cp(A))⟫ = 0 := by
  have pair := copied_complement X (Symmetry.copy 0) h
  have split : CatZeroCone.Splits (indicator cp(A)) (indicator cp(B)) (Symmetry.copy 1 • x) := by
    apply RealFiltration.splits_iff_forall_step.mpr
    intro a
    have dec := split_of_double pair (copy_complement_fixed X h 2 (by norm_num) (x.step a))
    rw [CatZeroCone.Splits,complements_sum pair,RealFiltration.inner_const_right,
      one_mul,mean_indicator,inner_indicator_indicator,inner_indicator_indicator]
    exact split_rank pair dec
  rw [CatZeroCone.Splits,complements_sum pair,RealFiltration.inner_const_right,one_mul] at split
  rw [RealFiltration.inner_shift,split]
  ring

theorem other_copy_zero {A B : X.M.Sub Unit} (h : IsCompl A B)
    (y : X) (v : V) (t : ℝ≥0) :
    contact v (oddCopy y) ref(cp(B)) t = 0 := by
  have out := actions_represent (fun _ => R) y.represents_out
  refine opposite_contact (constant_zero X _) (constant_zero X _) (copy_opposite h) ?_ v t
  have lim := (out.tendsto_inner (Represents.const (indicator cp(B)))).add
    (out.tendsto_inner (Represents.const back(cp(A))))
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr fun k => (odd_splits h (y.out k)).symm)

end JetGeometry
