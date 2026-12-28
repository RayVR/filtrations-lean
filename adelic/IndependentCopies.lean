import UniformResidues

/-!
# The inner product on independent copies

First take a fibre with two marks in a Gaussian model.
Additivity across the two copies gives the interchange
law for four centered points. Reduction then gives the
same law in the filtration cone. Polarization gives the
inner product on the two copies.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open ParabolicBundle LimitBundleFiltration ValuedModule RealFiltration RankModule
open scoped NNReal RealInnerProductSpace Matrix OnePoint
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)
open EntropyCone Metric
local notation "path" => (fun u => ofConst U (X.filtration u) : _ → X)
local notation "c₀" => (Symmetry.copy 0)
local notation "c₁" => (Symmetry.copy 1)

theorem copies_mod_p {p : ℕ} [Fact p.Prime] {G : GaussianModel 𝔽̄_[p]}
    (x y u w : G.M.Filtration)
    [IsCentered x] [IsCentered y] [IsCentered u] [IsCentered w] :
    (c₀ • x ∔ c₁ • y) ∔ (c₀ • u ∔ c₁ • w) =
      (c₀ • x ∔ c₀ • u) ∔ (c₁ • y ∔ c₁ • w) := by
  let ν : Fin 2 ↪ OnePoint 𝔽̄_[p] := ⟨![(0 : 𝔽̄_[p]), ∞], by simp⟩
  have left (i : Fin 2) : IsCentered (![x,u] i) := by
    fin_cases i <;> simp <;> infer_instance
  have right (i : Fin 2) : IsCentered (![y,w] i) := by
    fin_cases i <;> simp <;> infer_instance
  simpa [hnFiltration_fin_two] using
    fibre_hnFiltration_copy_coneAdd ν ∞ ![x,u] ![y,w]

theorem copies_interchange (x y u w : X)
    [IsCentered x] [IsCentered y] [IsCentered u] [IsCentered w] :
    (c₀ • x ∔ c₁ • y) ∔ (c₀ • u ∔ c₁ • w) =
      (c₀ • x ∔ c₀ • u) ∔ (c₁ • y ∔ c₁ • w) := by
  obtain ⟨a,la,ca⟩ := exists_represents_copy (G := X) (ξ := x) IsCentered.mem 0
  obtain ⟨b,lb,cb⟩ := exists_represents_copy (G := X) (ξ := y) IsCentered.mem 1
  obtain ⟨c,lc,cc⟩ := exists_represents_copy (G := X) (ξ := u) IsCentered.mem 0
  obtain ⟨d,ld,cd⟩ := exists_represents_copy (G := X) (ξ := w) IsCentered.mem 1
  have embeds := X.isConeEmbedding_reduce
  apply embeds.isometry.injective
  simp only [embeds.map_coneAdd]
  apply ((la.coneAdd lb).coneAdd (lc.coneAdd ld)).unique
    ((la.coneAdd lc).coneAdd (lb.coneAdd ld))
  intro q
  exact copies_mod_p (a q) (b q) (c q) (d q)

theorem copies_inner (x y u w : X)
    [IsCentered x] [IsCentered y] [IsCentered u] [IsCentered w] :
    ⟪c₀ • x ∔ c₁ • y, c₀ • u ∔ c₁ • w⟫ = ⟪x,u⟫ + ⟪y,w⟫ := by
  have eq := congrArg (fun t : X => ‖t‖ ^ 2) (copies_interchange x y u w)
  simp only [← group_smul_coneAdd, norm_coneAdd_sq, centered_orthogonal,
    norm_group_smul] at eq
  linarith only [eq]

end JetGeometry
