import FixedSection
import CenteredHeight

/-!
# The centered points are fixed

An isometry that fixes the original profile points and
preserves all marked norms fixes every centered point.
The proof uses only evaluation away from the marks and
continuity. In particular it applies to every digit point.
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

theorem fixed_generated_path {e : X → X} (iso : IsConeEmbedding e)
    (initial : ∀ u : PartitionProfile, e (ofConst U (X.filtration u)) = ofConst U (X.filtration u))
    (marks : ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (z : I → X),
      ‖hnFiltration ν (e ∘ z)‖ = ‖hnFiltration ν z‖)
    {x : ℝ≥0 → X} (hx : IsGeneratedPath (fun u => ofConst U (X.filtration u) : _ → X) x)
    (t : ℝ≥0) : e (x t) = x t := by
  induction hx with
  | ray u => rw [iso.map_smul,initial]
  | smul b _ ih => rw [Pi.smul_apply,iso.map_smul,ih]
  | @fibre I inst ν s z off _ ih =>
    let p := Function.Embedding.refl (OnePoint F)
    have same {J : Type} [Fintype J] (a : J ↪ OnePoint F) (w : J → X) :
        ‖hnFiltration (a.trans p) (e ∘ w)‖^2 = ‖hnFiltration (a.trans p) w‖^2 :=
      congrArg (· ^ 2) (marks (a.trans p) w)
    have eq : e ∘ (fun i => z i t) = fun i => z i t := funext fun i => ih i
    have tr := fibre_from_norms (p := p) (q := p) (f := e) same ν (fun i => z i t) off
    rw [eq] at tr
    exact tr.symm

theorem fixes_centered {e : X → X}
    (initial : ∀ u : PartitionProfile, e (ofConst U (X.filtration u)) = ofConst U (X.filtration u))
    (marks : ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (z : I → X),
      ‖hnFiltration ν (e ∘ z)‖ = ‖hnFiltration ν z‖)
    (x : X) [IsCentered x] : e x = x := by
  have iso : IsConeEmbedding e := by
    apply weights_from_norms (p := Function.Embedding.refl (OnePoint F))
      (q := Function.Embedding.refl (OnePoint F))
    intro I _ ν z
    exact congrArg (· ^ 2) (marks ν z)
  have mem : x ∈ centeredPoints (fun u => ofConst U (X.filtration u) : _ → X) := IsCentered.mem
  refine closure_minimal (t := {z | e z = z}) ?_
    (isClosed_eq iso.isometry.continuous continuous_id) mem
  rintro _ ⟨y,hy,rfl⟩
  exact fixed_generated_path iso initial marks hy 1

theorem prime_centered {P : ℕ → X} {e : X ≃ X} (keep : PreservesPrimeData X P e)
    (x : X) [IsCentered x] : e x = x :=
  fixes_centered (fun u => keep.1 (X.filtration u)) keep.2.2.2.1 x

theorem prime_digit {P : ℕ → X} {e : X ≃ X} (keep : PreservesPrimeData X P e)
    {I : Type} [Fintype I] (a : I → DigitProfile) (W : SampleSpace → I → 𝓞 F) :
    e (X.digitPoint a W) = X.digitPoint a W :=
  prime_centered keep _

theorem centered_contacts {P : ℕ → X} {e : X ≃ X} (keep : PreservesPrimeData X P e)
    (x : X) [IsCentered x] (z : X) (v : V) (t : ℝ≥0) :
    contact v (e z) x t = contact v z x t :=
  fixed_contacts keep (prime_centered keep x) z v t

end JetGeometry
