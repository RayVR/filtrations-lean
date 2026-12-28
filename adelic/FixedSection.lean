import WeightCopies

/-!
# Effect of a shear on a sum with a fixed component

The change fixes the whole second support. The first
component can move outside the closure of all finite heights.
Intersection with the first support detects that fact.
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

theorem fixed_section {A D : X.M.Sub Unit} (h : IsCompl A D) (t : ℕ → F)
    (ht : ∀ k, t k ≠ 0) {T : ℕ → ℕ → X.M.Sub Unit}
    (inside : ∀ n k, T n k ≤ A) {y : X}
    (lim : Tendsto (fun n => pt(T n)) atTop (𝓝 y)) : splitEquiv h t ht y = y := by
  let f := fun k => splitScale h (t k) (ht k)
  have cont : Continuous (splitEquiv h t ht) := (actions_embedding X f).isometry.continuous
  refine tendsto_nhds_unique (cont.continuousAt.tendsto.comp lim) (lim.congr fun n => ?_)
  symm
  refine (actions_represent f (represents_indicators (T n))).unique
    (represents_indicators (T n)) fun k => ?_
  rw [RealFiltration.map_indicator]
  exact congrArg indicator (splitScale_fixed h (ht k) (.inl (inside n k)))

theorem section_join {A D : X.M.Sub Unit} (h : IsCompl A D) (t : ℕ → F)
    (ht : ∀ k, t k ≠ 0) (z y : X) (fixed : splitEquiv h t ht y = y) :
    splitEquiv h t ht (z ⊔ y) = splitEquiv h t ht z ⊔ y :=
  (actions_join (X := X) (fun k => splitScale h (t k) (ht k)) z y).trans
    (congrArg (splitEquiv h t ht z ⊔ ·) fixed)

theorem section_infinite (σ : ℕ → LocalPerm) {r : ℝ≥0} (hr : 0 < r)
    {x y w : X} (free : HeightLE w 0) (proj : (x ⊔ y) ⊓ w = x)
    (out : x ∉ closure {u : X | ∃ b, HeightLE u b}) :
    r • (relabelEquiv X σ).symm (x ⊔ y) ∉ closure {u : X | ∃ b, HeightLE u b} := by
  let ρ := relabelEquiv X σ
  let f := fun z : X => ρ (r⁻¹ • z) ⊓ w
  have cont : Continuous f := ((relabel_continuous X σ).comp
    (show Continuous (fun z : X => r⁻¹ • z) by fun_prop)).inf continuous_const
  intro mem
  have self : Set.MapsTo f {u : X | ∃ b, HeightLE u b} {u : X | ∃ b, HeightLE u b} := by
    rintro z ⟨b,hb⟩
    have scaled : HeightLE (r⁻¹ • z) (↑r⁻¹ * b) := by simpa using hb.smul r⁻¹
    have base := (relabel_height X σ _ _).mpr scaled
    refine ⟨↑r⁻¹ * b,fun Λ => ?_⟩
    simpa using lipschitzHeight_inf_le.trans (add_le_add (base Λ) (free Λ))
  apply out
  have eq : f (r • (relabelEquiv X σ).symm (x ⊔ y)) = x := by
    dsimp only [f,ρ]
    rw [inv_smul_smul₀ hr.ne',Equiv.apply_symm_apply,proj]
  exact eq ▸ self.closure cont mem

theorem fixed_contacts {P : ℕ → X} {e : X ≃ X} (keep : PreservesPrimeData X P e)
    {d : X} (fix : e d = d) (z : X) (v : V) (t : ℝ≥0) :
    contact v (e z) d t = contact v z d t := by
  have emb := keep.2.2.1
  have same : e (t • d) = t • d := by rw [emb.map_smul,fix]
  rw [contact,contact,← same,keep.2.2.2.2.1,emb.map_inner,same]

end JetGeometry
