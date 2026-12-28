import ReductionFormula

/-!
# Transfer of finite systems of subspace constraints

A block of independent equations describes a product
of solution spaces. A further equation gives a relative
preimage. A linear image gives a sum. Dimensions test
whether two such spaces are incident.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable (B : AdelicModel F) (f : A.M.Hom B.M)
  {I : Type} [Fintype I] {n : ℕ} [NeZero n]
local notation "L'" => (LocalLattices.toIntegralStructure (B.lattices v))
local notation "r" => (reduction L n)
local notation "r'" => (reduction L' n)

local notation "R" => (adicQuotient (𝓞 F) P n)
local notation "R'" => (adicQuotient (𝓞 F) (LocalLattices.place (B.lattices v)) n)
variable {J H E T : Type} [Fintype J] [Fintype H] [Fintype E] [Fintype T]

variable {A B v f}
  {X : (adicQuotient (𝓞 F) (LocalLattices.place (A.lattices v)) n).Sub I}
  {Y : (adicQuotient (𝓞 F) (LocalLattices.place (B.lattices v)) n).Sub I}
  {Z : (adicQuotient (𝓞 F) (LocalLattices.place (A.lattices v)) n).Sub J}
  {V : (adicQuotient (𝓞 F) (LocalLattices.place (B.lattices v)) n).Sub J}

theorem Related.combine (h : Related A v B f X Y) (k : Related A v B f Z V)
    (t : Matrix J I (𝓞 F)) :
    Related A v B f (X.mapSup t Z) (Y.mapSup t V) ∧
      Related A v B f (X.infComap t Z) (Y.infComap t V) := by
  obtain ⟨C,D,_,_,U,u,p,rfl,rfl⟩ := h
  obtain ⟨G,N,_,_,S,w,q,rfl,rfl⟩ := k
  let b := Matrix.fromBlocks u 0 0 w
  let a := (t*p).fromCols q
  have e : ((r).app (U.directSum S)).infKer b =
      (((r).app U).infKer u).directSum (((r).app S).infKer w) := by
    rw [(r).isLax.map_directSum,Sub.infKer_directSum_fromBlocks]
  have g : ((r').app (f.app (U.directSum S))).infKer b =
      (((r').app (f.app U)).infKer u).directSum (((r').app (f.app S)).infKer w) := by
    rw [f.isLax.map_directSum,(r').isLax.map_directSum,Sub.infKer_directSum_fromBlocks]
  constructor
  · refine ⟨C ⊕ G,D ⊕ N,inferInstance,inferInstance,U.directSum S,b,a,?_,?_⟩
    · rw [e]
      exact Sub.map_directSum_mul_fromCols _ _ _ _ _
    rw [g]
    exact Sub.map_directSum_mul_fromCols _ _ _ _ _
  refine ⟨C ⊕ G,(D ⊕ N) ⊕ J,inferInstance,inferInstance,U.directSum S,b.fromRows a,p.fromCols 0,?_,?_⟩
  · rw [Sub.infKer_fromRows,e]
    exact Sub.map_infKer_directSum _ _ _ _ _
  rw [Sub.infKer_fromRows,g]
  exact Sub.map_infKer_directSum _ _ _ _ _

variable {X' : (adicQuotient (𝓞 F) (LocalLattices.place (A.lattices v)) n).Sub I}
  {Y' : (adicQuotient (𝓞 F) (LocalLattices.place (B.lattices v)) n).Sub I}

theorem Related.lattice (h : Related A v B f X Y) (k : Related A v B f X' Y') :
    Related A v B f (X ⊔ X') (Y ⊔ Y') ∧ Related A v B f (X ⊓ X') (Y ⊓ Y') := by
  classical
  simpa only [Sub.mapSup_one,Sub.infComap_one] using h.combine k 1

theorem Related.order (h : Related A v B f X Y) (k : Related A v B f X' Y')
    (hi : Indices A v B f n) : X ≤ X' ↔ Y ≤ Y' := by
  have criterion {O : Type} [CommRing O] {M : RankModule O} (S T : M.Sub I) :
      S ≤ T ↔ dim (S ⊔ T) = dim T := by
    refine ⟨fun w => by rw [sup_eq_right.mpr w],fun w => ?_⟩
    exact le_sup_left.trans_eq (MetricLattice.eq_of_le_of_val_le le_sup_right w.le).symm
  rw [criterion,criterion,(h.lattice k).1.rank hi,k.rank hi]

theorem Related.hom (h : Related A v B f X Y) (k : Related A v B f Z V)
    (hi : Indices A v B f n) (t : Matrix J I (𝓞 F)) :
    t ∈ X.hom Z ↔ t ∈ Y.hom V := by
  rw [← Sub.map_le_iff_mem_hom,← Sub.map_le_iff_mem_hom,(h.map t).order k hi]

end HeightGeometry.Tower
