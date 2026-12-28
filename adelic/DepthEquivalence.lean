import PairingTransport

/-!
# Information at one depth

All two-indicator contacts, all truncated indices and
all pairings with jumps in the prescribed interval
contain exactly the same information.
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

def Contacts (n : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] (S T : A.M.Sub I), excess L S T n = excess L' (f.app S) (f.app T) n

def Windows (n : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] (y x : RealFiltration (A.M.Sub I)), 0 ≤ x → x ≤ const n →
    (L).pairing.pair y x = (L').pairing.pair (y.map f.subspaceHom) (x.map f.subspaceHom)

variable {A v B f}

theorem Contacts.indices (h : Contacts A v B f n) : Indices A v B f n := by
  classical
  intro I J _ _ p U
  have e := h (U.directSum (⊥ : A.M.Sub I))
    ((⊤ : A.M.Sub (J ⊕ I)).infKer ((p.mapAlgebraMap F).fromCols 1))
  have a : f.app (U.directSum (⊥ : A.M.Sub I)) = (f.app U).directSum (⊥ : B.M.Sub I) :=
    (f.isLax.map_directSum _ _).trans (by rw [Reduction.app_bot])
  rw [a,Hom.app_infKer,Reduction.app_top,graph_index,graph_index] at e
  exact e

omit [NeZero n] in
theorem Windows.contacts (h : Windows A v B f n) : Contacts A v B f n := by
  intro I _ S T
  obtain ⟨l,u⟩ := jump_bounds T (n:ℝ≥0)
  rw [NNReal.coe_natCast] at u
  have e := h (RealFiltration.indicator S) _ l u
  rw [RealFiltration.map_indicator,RealFiltration.map_smul,RealFiltration.map_indicator] at e
  rw [excess,excess,e,← Hom.app_inf,f.dim_app]
  rfl

theorem windows_iff_indices : Windows A v B f n ↔ Indices A v B f n :=
  ⟨fun h => Contacts.indices (Windows.contacts h),by intro h I _ y x lo hi; exact h.bounded y x lo hi⟩

theorem contacts_iff_indices : Contacts A v B f n ↔ Indices A v B f n :=
  ⟨Contacts.indices,fun h => Windows.contacts (windows_iff_indices.mpr h)⟩

end HeightGeometry.Tower
