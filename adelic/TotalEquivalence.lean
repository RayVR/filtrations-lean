import ContactRecovery

/-!
# Total contact and the local pairings determine each other

The statement includes every finite power of the
generic module.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable (B : AdelicModel F) (f : A.M.Hom B.M)
  {I : Type} [Fintype I] {n : ℕ} [NeZero n]
local notation "L'" => (LocalLattices.toIntegralStructure (B.lattices v))
local notation "r" => (reduction L n)
local notation "r'" => (reduction L' n)

def SamePairings : Prop := ∀ (w : HeightOneSpectrum (𝓞 F)) {I : Type} [Fintype I]
    (y x : RealFiltration (A.M.Sub I)),
  (A.lattices w).pairing.pair y x =
    (B.lattices w).pairing.pair (y.map f.subspaceHom) (x.map f.subspaceHom)

variable {A B f}

theorem SameTotals.pairings (h : SameTotals A B f) : SamePairings A B f := by
  intro w I _ y x
  exact cofinal_pairing (v := w) y x
    (Eventually.frequently (Eventually.of_forall fun _ => SameTotals.indices w h))

theorem SamePairings.contacts (h : SamePairings A B f) (k : ℕ+) : Contacts A v B f k := by
  apply Windows.contacts
  intro I _ y x _ _
  exact h v y x

theorem SamePairings.totals (h : SamePairings A B f) : SameTotals A B f := by
  intro I _ S T
  apply iSup_congr
  intro k
  apply tsum_congr
  intro w
  rw [SamePairings.contacts w h k S T]

theorem totals_iff_pairings : SameTotals A B f ↔ SamePairings A B f :=
  ⟨SameTotals.pairings,SamePairings.totals⟩

end HeightGeometry.Tower
