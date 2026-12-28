import TotalEquivalence

/-!
# Linear formulas on reductions of arbitrary subspaces

One formula uses a reduced source, equations and an
output matrix. The source may be a direct sum of many
generic spaces. A pair of formulas with the same data
describes one relation between two models.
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

def Related (X : (R).Sub I) (Y : (R').Sub I) : Prop :=
  ∃ (J E : Type) (_ : Fintype J) (_ : Fintype E)
      (U : A.M.Sub J) (k : Matrix E J (𝓞 F)) (p : Matrix I J (𝓞 F)),
    (((r).app U).infKer k).map p = X ∧ (((r').app (f.app U)).infKer k).map p = Y

theorem of_image (U : A.M.Sub J) (p : Matrix I J (𝓞 F)) :
    Related A v B f (((r).app U).map p) (((r').app (f.app U)).map p) := by
  have e {O : Type} [CommRing O] {M : RankModule O} (S : M.Sub J) :
      S.infKer (0 : Matrix Unit J O) = S := by
    apply Sub.ext
    intro x
    simp [Sub.mem_infKer]
  exact ⟨J,Unit,_,_,U,0,p,by rw [e],by rw [e]⟩

theorem of_reduction (U : A.M.Sub I) :
    Related A v B f ((r).app U) ((r').app (f.app U)) := by
  classical
  simpa only [Sub.map_one] using of_image A v B f (n := n) U (1 : Matrix I I (𝓞 F))

theorem of_rees (x : RealFiltration (A.M.Sub I)) (t : ℝ) :
    Related A v B f (((L).reesFiltration x n).step t)
      (((L').reesFiltration (x.map f.subspaceHom) n).step t) := by
  obtain ⟨J,_,U,p,h,k⟩ := rees_row A v B f (n := n) x t
  rw [h,k]
  exact of_image A v B f U p

variable {A B v f}
  {X : (adicQuotient (𝓞 F) (LocalLattices.place (A.lattices v)) n).Sub I}
  {Y : (adicQuotient (𝓞 F) (LocalLattices.place (B.lattices v)) n).Sub I}
  {Z : (adicQuotient (𝓞 F) (LocalLattices.place (A.lattices v)) n).Sub J}
  {V : (adicQuotient (𝓞 F) (LocalLattices.place (B.lattices v)) n).Sub J}

theorem Related.rank (h : Related (n := n) (I := I) A v B f X Y) (hi : Indices A v B f n) :
    dim (M := R) (ι := I) X = dim (M := R') (ι := I) Y := by
  obtain ⟨_,_,_,_,U,k,p,rfl,rfl⟩ := h
  rw [dim_map_infKer,dim_map_infKer,hi.maps,hi.maps]

theorem Related.map (h : Related (n := n) (I := I) A v B f X Y) (t : Matrix J I (𝓞 F)) :
    Related (n := n) (I := J) A v B f (X.map t) (Y.map t) := by
  obtain ⟨W,D,_,_,U,k,p,rfl,rfl⟩ := h
  exact ⟨W,D,_,_,U,k,t*p,by rw [Sub.map_map],by rw [Sub.map_map]⟩

theorem Related.infKer (h : Related (n := n) (I := I) A v B f X Y) (t : Matrix J I (𝓞 F)) :
    Related (n := n) (I := I) A v B f (X.infKer t) (Y.infKer t) := by
  have e {O : Type} [CommRing O] {M : RankModule O} {H E : Type} [Fintype H] [Fintype E]
      (S : M.Sub H)
      (k : Matrix E H O) (p : Matrix I H O) (t : Matrix J I O) :
      (S.infKer (k.fromRows (t*p))).map p = ((S.infKer k).map p).infKer t := by
    apply Sub.ext
    intro x
    rw [Sub.infKer_fromRows,Sub.mem_map,Sub.mem_infKer,Sub.mem_map]
    simp only [Sub.mem_infKer,onTuples_mul]
    constructor
    · rintro ⟨y,⟨u,l⟩,rfl⟩
      exact ⟨⟨y,u,rfl⟩,l⟩
    rintro ⟨⟨y,u,rfl⟩,l⟩
    exact ⟨y,⟨u,l⟩,rfl⟩
  obtain ⟨W,D,_,_,U,k,p,rfl,rfl⟩ := h
  exact ⟨W,D ⊕ J,_,_,U,k.fromRows (t*p),p,e _ _ _ _,e _ _ _ _⟩

end HeightGeometry.Tower
