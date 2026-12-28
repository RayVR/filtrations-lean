import PlaceCutoff

/-!
# Concentrate all height at one finite place

The upper bound equals the contact at the target depth.
Monotonicity fixes the rest of that ray. The two-place
budget forces zero contact at every other finite place.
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
local notation "e(" t "," k ")" => (⌊(t : ℝ≥0) * (Nat.factorial k : ℝ≥0)⌋₊)
variable (v : HeightOneSpectrum (𝓞 F))
local notation "L" => (LocalLattices.toIntegralStructure (X.lattices v))
local notation "c(" i "," S "," D ")" =>
  (BusemannPairing.pair (FiltrationPairing.toBusemannPairing
    (PlaceModule.IntegralStructure.pairing (L)))
    (indicator S) (((i:ℕ):ℝ≥0) • indicator D) - ((i:ℕ):ℝ) * dim (S ⊓ D))
variable {A C D : X.M.Sub Unit}
    (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
    (hd : IsDefinableFrom X.steps D) (h : IsCompl A D) (g : IsCompl A C)
local notation "w" => (dim C - dim (C ⊓ D))

theorem contact_bound {y d : X} {b : ℝ} (hy : HeightLE y b) (hd : HeightLE d 0)
    (t : ℝ≥0) : contact v y d t ≤ b := by
  simpa using contact_budget {v} (fun _ => t) hy hd

theorem contact_elsewhere {y d : X} {b : ℝ} (hy : HeightLE y b) (hd : HeightLE d 0)
    {a : ℝ≥0} (eq : contact v y d a = b) {q : V} (ne : q ≠ v) (t : ℝ≥0) :
    contact q y d t = 0 := by
  classical
  have cap := contact_budget {q,v} (fun j => if j = v then a else t) hy hd
  exact le_antisymm (by simpa [ne,eq] using cap) (contact_nonneg q y d t)

include ha hc hd h g in
theorem place_cell (a : ℝ≥0) :
    ∃ Y : ℕ → X.M.Sub Unit, (∀ k, Y k ≤ C ⊔ D) ∧
      HeightLE pt(Y) ((a:ℝ) * v.normalizedLogNorm * w) ∧
      (∀ t : ℝ≥0, contact v pt(Y) ref(D) t =
        (min t a : ℝ≥0) * v.normalizedLogNorm * w) ∧
      ∀ q : V, q ≠ v → ∀ t : ℝ≥0, contact q pt(Y) ref(D) t = 0 := by
  choose u nz mem small using fun k => ideal_representative v e(a,k)
  have ne (k : ℕ) : (u k : F) ≠ 0 := by simpa using nz k
  let Y := fun k => (splitScale h _ (ne k)).app C
  have cost := place_price (X := X) v ha hc hd h u ne a small
  have free := indicator_zero_height (X := X) hd
  have eq := place_cutoff (X := X) v ha hc hd h g u ne mem (le_refl a)
  refine ⟨Y,fun k => (splitScale_interval h (ne k)).2,cost,?_,
    fun _ neq t => contact_elsewhere v cost free eq neq t⟩
  intro t
  rcases le_total t a with lo|hi
  · rw [min_eq_left lo]
    exact place_cutoff (X := X) v ha hc hd h g u ne mem lo
  rw [min_eq_right hi]
  exact le_antisymm (contact_bound v cost free t)
    (eq.symm.trans_le (contact_mono v _ _ hi))

end JetGeometry
