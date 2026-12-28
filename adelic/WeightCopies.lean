import ComplementaryHeight
import ShearOrbit
import CopyCentralizer

/-!
# Transport of weights, heights and contacts to the first copy

Every prescribed countable family admits a single relabelling
that agrees with this copy. This suffices for all height and
contact tests on any two weights.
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
local notation "atPerm(" g ")" => (fun k => GaussianModel.action X.toGaussianModel
  (Symmetry.ofLocalPerm ((g : ℕ → LocalPerm) k)))

theorem actions_join (f : ℕ → X.M.Hom X.M) (y z : X) :
    act f (y ⊔ z) = act f y ⊔ act f z := by
  refine (actions_represent f (y.represents_out.sup z.represents_out)).unique
    ((actions_represent f y.represents_out).sup (actions_represent f z.represents_out))
    fun k => ?_
  apply RealFiltration.ext
  intro a
  simp only [step_map,step_sup]
  exact (f k).app_sup ((y.out k).step a) ((z.out k).step a)

theorem scale_exact {r : ℝ≥0} (hp : 0 < r) {y : X} (c : ℝ) :
    HeightLE (r • y) c ↔ HeightLE y (c / (r:ℝ)) := by
  constructor
  · intro h
    simpa only [mul_zero,inv_smul_smul₀ hp.ne',NNReal.coe_inv,inv_mul_eq_div] using h.smul r⁻¹
  intro h
  simpa only [mul_zero,mul_div_cancel₀ _ (NNReal.coe_pos.mpr hp).ne'] using h.smul r

theorem relabel_contact (σ : ℕ → LocalPerm) (v : V) (y d : X) (t : ℝ≥0) :
    contact v (relabelEquiv X σ y) (relabelEquiv X σ d) t = contact v y d t := by
  have emb : IsConeEmbedding (relabelEquiv X σ) := actions_embedding X atPerm(σ)
  rw [contact,contact,← emb.map_smul,emb.map_inner]
  exact congrArg (fun a : ℝ => v.normalizedLogNorm * (a - ⟪y,t • d⟫))
    (relabel_pairing X σ v NNReal.factorial_pos y (t • d))

theorem inverse_contact (σ : ℕ → LocalPerm) (v : V) (y d : X) (t : ℝ≥0) :
    contact v ((relabelEquiv X σ).symm y) ((relabelEquiv X σ).symm d) t = contact v y d t := by
  rw [← relabel_contact σ,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem copy_height (y : X) (b : ℝ) : HeightLE (even y) b ↔ HeightLE y b := by
  obtain ⟨σ,_,eq⟩ := copy_weights X 0 (fun _ => y)
  have same : relabelEquiv X σ y = even y := eq 0
  rw [← same,relabel_height]

theorem copy_contact (v : V) (y d : X) (t : ℝ≥0) :
    contact v (even y) (even d) t = contact v y d t := by
  obtain ⟨σ,_,eq⟩ := copy_weights X 0 (fun i => if i = 0 then d else y)
  have hy : relabelEquiv X σ y = even y := eq 1
  have hd : relabelEquiv X σ d = even d := eq 0
  rw [← hy,← hd,relabel_contact]

theorem copy_indicator (S : ℕ → X.M.Sub Unit) :
    even pt(S) = pt(fun k => (L).app (S k)) := by
  refine (actions_represent (fun _ => L) (represents_indicators S)).unique
    (represents_indicators _) fun k => ?_
  exact RealFiltration.map_indicator _ _

theorem copy_limit {y : X} {T : ℕ → ℕ → X.M.Sub Unit}
    (lim : Tendsto (fun n => pt(T n)) atTop (𝓝 y)) :
    Tendsto (fun n => pt(fun k => (L).app (T n k))) atTop (𝓝 (even y)) := by
  have cont : Continuous (even : X → X) := (actions_embedding X _).isometry.continuous
  exact (cont.continuousAt.tendsto.comp lim).congr (fun n => copy_indicator (T n))

end JetGeometry
