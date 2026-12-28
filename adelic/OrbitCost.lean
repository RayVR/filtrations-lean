import SectionShift

/-!
# Price of the first component

The fixed reference sees only the second component.
The total height includes the first at full price.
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

theorem split_support {A C D E : X.M.Sub Unit} (h : IsCompl A D) (sub : C ⊔ D ≤ E)
    (t : ℕ → F) (ht : ∀ k, t k ≠ 0) :
    ∃ S : ℕ → X.M.Sub Unit, (∀ k, S k ≤ E) ∧
      splitEquiv h t ht ref(C) = pt(S) := by
  refine ⟨fun k => (splitScale h (t k) (ht k)).app C,
    fun k => (splitScale_interval h (ht k)).2.trans sub,?_⟩
  exact (splitEquiv_indicator h t ht C).unique (represents_indicators _) fun _ => rfl

theorem first_component_cost (σ : ℕ → LocalPerm) {E G : X.M.Sub Unit}
    (he : IsDefinableFrom X.steps E) (hg : IsDefinableFrom X.steps G) (sep : IsCompl E G)
    {x : X} (support : ∃ S : ℕ → X.M.Sub Unit, (∀ k, S k ≤ cp(E)) ∧ x = pt(S))
    {y : X} (inside : (∃ T : ℕ → ℕ → X.M.Sub Unit, (∀ n k, T n k ≤ G) ∧
      Tendsto (fun n => pt(T n)) atTop (𝓝 y)))
    {r : ℝ≥0} (hr : 0 < r) {a u : ℝ} (paid : ∀ c, HeightLE x c ↔ a ≤ c)
    (visible : ∀ c, HeightLE (r • y) c ↔ u ≤ c) (c : ℝ) :
    HeightLE (r • pull(σ) (x ⊔ even y)) c ↔ (r:ℝ) * a + u ≤ c := by
  obtain ⟨S,hs,rfl⟩ := support
  obtain ⟨T,ht,lim⟩ := inside
  have rp := NNReal.coe_pos.mpr hr
  have base (b : ℝ) : HeightLE (even y) b ↔ u / (r:ℝ) ≤ b := by
    rw [copy_height,div_le_iff₀' rp,← visible,scale_exact hr,mul_div_cancel_left₀ _ rp.ne']
  have sum := complementary_height (X := X) (copy_definable he) (copy_definable hg)
    (copied_complement X (Symmetry.copy 0) sep) hs
    (fun n k => (L).isLax.monotone (ht n k)) (copy_limit lim) paid base
  rw [scale_exact hr,relabel_inverse_height,sum,le_div_iff₀' rp,mul_add,mul_div_cancel₀ _ rp.ne']

theorem first_component_outside (σ : ℕ → LocalPerm) {E G : X.M.Sub Unit}
    (he : IsDefinableFrom X.steps E) (sep : IsCompl E G)
    {x : X} (support : ∃ S : ℕ → X.M.Sub Unit, (∀ k, S k ≤ cp(E)) ∧ x = pt(S))
    {y : X} (inside : (∃ T : ℕ → ℕ → X.M.Sub Unit, (∀ n k, T n k ≤ G) ∧
      Tendsto (fun n => pt(T n)) atTop (𝓝 y))) {r : ℝ≥0} (hr : 0 < r)
    (out : x ∉ closure {u : X | ∃ b, HeightLE u b}) :
    r • pull(σ) (x ⊔ even y) ∉ closure {u : X | ∃ b, HeightLE u b} := by
  obtain ⟨S,hs,rfl⟩ := support
  obtain ⟨T,ht,lim⟩ := inside
  have proj := complementary_parts (X := X) (copied_complement X (Symmetry.copy 0) sep)
    hs (fun n k => (L).isLax.monotone (ht n k)) (copy_limit lim)
  exact section_infinite σ hr (indicator_zero_height (copy_definable he)) proj.1 out

theorem visible_contact (σ : ℕ → LocalPerm) {B C E G : X.M.Sub Unit}
    (he : IsDefinableFrom X.steps E) (hg : IsDefinableFrom X.steps G) (sep : IsCompl E G)
    (inc : B ≤ G) (sub : C ≤ E) {y : X} (inside : (∃ T : ℕ → ℕ → X.M.Sub Unit, (∀ n k, T n k ≤ G) ∧
      Tendsto (fun n => pt(T n)) atTop (𝓝 y)))
    (r : ℝ≥0) (v : V) (t : ℝ≥0) :
    contact v (r • pull(σ) (ref(cp(C)) ⊔ even y)) (pull(σ) ref(cp(B))) t =
      contact v (r • y) ref(B) t := by
  obtain ⟨T,ht,lim⟩ := inside
  have eq : contact v (ref(cp(C)) ⊔ even y) ref(cp(B)) t =
      contact v (even y) ref(cp(B)) t :=
    unobserved_contact (X := X) (copy_definable he) (copy_definable hg)
      (copied_complement X (Symmetry.copy 0) sep) ((L).isLax.monotone inc)
      (S := fun _ => cp(C)) (fun _ => (L).isLax.monotone sub)
      (fun n k => (L).isLax.monotone (ht n k)) (copy_limit lim) v t
  have refEq : even ref(B) = ref(cp(B)) := copy_indicator (X := X) (fun _ => B)
  rw [contact_scale,inverse_contact,eq,← refEq,copy_contact,contact_scale]

end JetGeometry
