import OrbitFamily
import CenteredReference

/-!
# Prescribed contact data on an orbit of unbounded height

The reference and all bijections are fixed before the table
of measurements is given. Each table admits a realization of
least height. Its images attain every higher finite height.
A further image lies outside the closure of the finite heights.

All bijections fix the reference. They preserve simultaneous
marked norms, all joint divisor tests and the contact curves
with the reference at every nonnegative real depth.
The same reference gives zero on all centered weights.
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

variable (X) in
theorem profile_orbit (P : ℕ → X) :
    ∃ d : X, HeightLE d 0 ∧
    (∀ (x : X) [IsCentered x] (v : V) (t : ℝ≥0), contact v x d t = 0) ∧
    let keep (e : X ≃ X) := PreservesPrimeData X P e ∧ e d = d ∧
      (∀ (x : X) [IsCentered x], e x = x) ∧
      (∀ (m : ℕ → ℕ) (y w : X),
        (movingDivisor X m).pair (e y) (e w) = (movingDivisor X m).pair y w) ∧
      ∀ (y : X) (v : V) (t : ℝ≥0), contact v (e y) d t = contact v y d t
    ∃ (φ : ℝ≥0 → X ≃ X) (ψ : X ≃ X), (∀ a, keep (φ a)) ∧ keep ψ ∧
    ∀ (f : V → ℕ → ℝ) (b : ℝ), (∀ v, f v 0 = 0) → (∀ v, Monotone (f v)) →
      (∀ v, Antitone (Δ_[1] (f v))) → (∀ (s : Finset V) (n : ℕ), ∑ v ∈ s, f v n ≤ b) →
    ∃ (u : ℝ) (r : ℝ≥0) (z : X), 0 < r ∧ ¬ IsCentered z ∧
      (∀ c, (∀ (s : Finset V) (n : ℕ), ∑ v ∈ s, f v n ≤ c) ↔ u ≤ c) ∧
      (∀ v (n : ℕ), contact v z d n = f v n) ∧
      (∀ c, HeightLE z c ↔ u ≤ c) ∧
      (∀ (a : ℝ≥0) c, HeightLE (φ a z) c ↔ (r:ℝ) * a + u ≤ c) ∧
      ψ z ∉ closure {x : X | ∃ b, HeightLE x b} := by
  obtain ⟨B,hb,E,G,A,C,D,he,hg,sep,inc,ha,hc,hd,h,g,sub,width,⟨Z,dual⟩,place⟩ :=
    samples_in_section X
  obtain ⟨σ,original,φ,ψ,keepφ,keepψ,move⟩ :=
    orbit_family P ha hb hc hd he hg sep inc sub h g width
  have free := indicator_zero_height (X := X) hb
  have target := indicator_zero_height (X := X) (copy_definable hb)
  refine ⟨_,(relabel_inverse_height X σ _ 0).mpr target,?_,?_⟩
  · exact fun x _ v t => centered_zero dual original x v t
  intro keep
  refine ⟨φ,ψ,?_,?_,?_⟩
  · intro a
    obtain ⟨⟨prime,all⟩,fixed⟩ := keepφ a
    exact ⟨prime,fixed,fun x _ => prime_centered prime x,all,fixed_contacts prime fixed⟩
  · obtain ⟨⟨prime,all⟩,fixed⟩ := keepψ
    exact ⟨prime,fixed,fun x _ => prime_centered prime x,all,fixed_contacts prime fixed⟩
  intro f b zero mono anti bd
  obtain ⟨u,bound,least⟩ := table_minimum bd
  obtain ⟨r,y,hr,inside,hy,read⟩ := place f u zero mono anti bound
  have price := minimum_readout least free hr hy read
  have range := move y r hr inside u price
  refine ⟨u,r,_,hr,?_,fun c => ⟨least c,fun le s n => (bound s n).trans le⟩,?_,range⟩
  · intro centered
    apply range.2.2
    rw [prime_centered keepψ.1.1]
    exact centered_height_closure _
  intro v n
  exact (visible_contact σ he hg sep inc (le_sup_left.trans sub) inside r v n).trans (read v n)

end JetGeometry
