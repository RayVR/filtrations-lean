import RegularAction
import UnitLimit
import CongruentRates

/-!
# All fixed finite primes at any divergent scale

The scalars are eventually one modulo each prime.
Finite permutations also keep the pairings. The action
on the regular component therefore preserves each pairing
on the whole cone.
-/

noncomputable section
open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)

local notation "act" => (fun f : ℕ → X.M.Hom X.M => Ultralimit.map
  (𝒰 := hyperfilter ℕ) (fun k => RealFiltration.map
    (ValuedModule.Reduction.subspaceHom (ι := Unit) (ValuedModule.Hom.toReduction (f k)))))
local notation "localAt" => (fun (g : ℕ → LocalPerm) (k : ℕ) =>
  GaussianModel.action X.toGaussianModel (Symmetry.ofLocalPerm (g k)))
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 1))
local notation "oddMap" => (act (fun _ => R))

variable {A D : X.M.Sub Unit} (h : IsCompl A D)
  (g : ℕ → LocalPerm) (t : ℕ → F) (ht : ∀ k, t k ≠ 0)
local notation "ρ" => (relabelEquiv X g)
local notation "T" => (splitEquiv h t ht)
local notation "Φ" => (Equiv.trans ρ (Equiv.trans T (Equiv.symm ρ)))
variable (ha : IsDefinableFrom X.steps A) (hd : IsDefinableFrom X.steps D)
  (cong : ∃ m : ℕ → ℕ, ∀ k, t k = 1 + k.factorial * (m k : F))
  (v : HeightOneSpectrum (𝓞 F))
variable {q : ℕ → ℝ≥0} (positive : ∀ k, 0 < q k)
  (large : Tendsto (fun k => (q k : ℝ)) (hyperfilter ℕ) atTop)
local notation "Bv" => (FiltrationPairing.atScales
  (PlaceModule.IntegralStructure.pairing (ι := Unit)
    (LocalLattices.toIntegralStructure (X.lattices v))) positive)
local notation "pair" => (BusemannPairing.pair Bv)

theorem relabel_pairing (y x : X) : pair (ρ y) (ρ x) = pair y x := by
  let L := X.lattices v
  let Q : FiltrationPairing (X.M.Sub Unit) 1 := L.pairing
  have left := Q.tendsto_atScales positive (relabel_represents X g y.represents_out)
    (relabel_represents X g x.represents_out)
  refine tendsto_nhds_unique left
    ((Q.tendsto_atScales positive y.represents_out x.represents_out).congr fun k => ?_)
  rw [← smul_comm (g k) (q k)]
  exact congrArg (· / (q k : ℝ))
    (L.pairing_action (L.isEquivariant (.ofLocalPerm (g k))) (y.out k) (q k • x.out k)).symm

theorem relabel_regular (x : X) : boundedPart (ρ x) = ρ (boundedPart x) :=
  actions_regular (X := X) (localAt g) x

theorem split_regular (x : X) : boundedPart (T x) = T (boundedPart x) :=
  actions_regular (X := X) (fun k => splitScale h (t k) (ht k)) x

theorem conjugate_regular (x : X) : boundedPart (Φ x) = Φ (boundedPart x) := by
  change boundedPart ((ρ).symm (T (ρ x))) = (ρ).symm (T (ρ (boundedPart x)))
  rw [inverse_regular ρ (relabel_regular X g),split_regular,relabel_regular]

include ha hd cong large in
theorem congruent_pairing (y x : X) :
    pair (T (boundedPart y)) (T (boundedPart x)) = pair (boundedPart y) (boundedPart x) := by
  obtain ⟨m,hm⟩ := cong
  let u (k : ℕ) := 1 + (k.factorial : 𝓞 F) * m k
  have eq : t = fun k => (u k : F) := by
    funext k
    rw [hm]
    simp [u]
  have unit : ∀ᶠ k in hyperfilter ℕ, 1 - u k ∈ v.asIdeal := by
    simpa only [pow_one] using eventual_congruence m v 1
  subst t
  exact unit_regular ha hd h v u ht unit positive large _ _

include ha hd cong large in
theorem conjugate_pairing (y x : X) :
    let e := regularAction Φ (conjugate_regular X h g t ht)
    pair (e y) (e x) = pair y x := by
  refine regular_pairing Φ (conjugate_regular X h g t ht) _ positive (fun a b => ?_) y x
  change pair ((ρ).symm (T (ρ (boundedPart a)))) ((ρ).symm (T (ρ (boundedPart b)))) =
    pair (boundedPart a) (boundedPart b)
  rw [← relabel_pairing X g v positive ((ρ).symm _) ((ρ).symm _),
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,← relabel_regular,← relabel_regular,
    congruent_pairing X h t ht ha hd cong v positive large,
    relabel_regular,relabel_regular,relabel_pairing]

end JetGeometry
