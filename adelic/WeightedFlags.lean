import FlagPair

/-!
# Real weights on flags of subspaces

A level contains the basis vectors of weight at least
the specified threshold. Any pair of weighted flags
admits a common basis.
-/

noncomputable section
open Set Module

namespace HeightGeometry.Flags
variable {k V I : Type} [Field k] [AddCommGroup V] [Module k V]

def levels (b : Basis I k V) (x : I → ℝ) (t : ℝ) : Submodule k V :=
  Submodule.span k (b '' {i | t ≤ x i})

def Flag (I k V : Type) [Field k] [AddCommGroup V] [Module k V] :=
  {F : ℝ → Submodule k V // ∃ (b : Basis I k V) (x : I → ℝ), F = levels b x}

def flag (b : Basis I k V) (x : I → ℝ) : Flag I k V :=
  ⟨levels b x,b,x,rfl⟩

variable (b : Basis I k V) (x : I → ℝ)

theorem levels_mono : Antitone (levels b x) := by
  intro t u h
  exact Submodule.span_mono (image_mono fun i hi => h.trans hi)

theorem levels_coord (i : I) (t : ℝ) : b i ∈ levels b x t ↔ t ≤ x i := by
  rw [levels,b.mem_span_image,b.repr_self]
  simp

theorem coords_unique {y : I → ℝ} (eq : flag b x = flag b y) : x = y := by
  have h : levels b x = levels b y := congrArg Subtype.val eq
  funext i
  have le (t : ℝ) : t ≤ x i ↔ t ≤ y i := by
    rw [← levels_coord b x,← levels_coord b y,h]
  exact le_antisymm ((le _).mp le_rfl) ((le _).mpr le_rfl)

theorem reweight (a : Basis I k V)
    (sp : ∀ L ∈ range (levels b x), Submodule.span k (a '' {i | a i ∈ L}) = L) :
    ∃ y, flag b x = flag a y := by
  have h (i : I) : (b.repr (a i)).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr ((map_ne_zero_iff _ b.repr.injective).mpr (a.ne_zero i))
  let y := fun i => (b.repr (a i)).support.inf' (h i) x
  refine ⟨y,Subtype.ext ?_⟩
  change levels b x = levels a y
  funext t
  have E : {i | a i ∈ levels b x t} = {i | t ≤ y i} := by
    ext i
    simp only [Set.mem_ofPred_eq,levels,b.mem_span_image,y,Finset.le_inf'_iff]
    rfl
  exact (sp _ ⟨t,rfl⟩).symm.trans (by rw [E]; rfl)

variable [Finite I]

theorem levels_finite : (range (levels b x)).Finite := by
  let f : Set I → Submodule k V := fun s => Submodule.span k (b '' s)
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨{i | t ≤ x i},rfl⟩

theorem levels_top : ⊤ ∈ range (levels b x) := by
  obtain ⟨t,ht⟩ := (Set.finite_range x).bddBelow
  have eq : {i | t ≤ x i} = univ := eq_univ_of_forall fun i => ht ⟨i,rfl⟩
  exact ⟨t,by rw [levels,eq,image_univ,b.span_eq]⟩

theorem levels_bot : ⊥ ∈ range (levels b x) := by
  obtain ⟨t,ht⟩ := (Set.finite_range x).bddAbove
  have eq : {i | t+1 ≤ x i} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
    exact not_le.mpr (lt_of_le_of_lt (ht ⟨i,rfl⟩) (lt_add_one _))
  exact ⟨t+1,by rw [levels,eq,image_empty,Submodule.span_empty]⟩

theorem common (F G : Flag I k V) :
    ∃ (a : Basis I k V) (s t : I → ℝ), F = flag a s ∧ G = flag a t := by
  obtain ⟨_,b,x,rfl⟩ := F
  obtain ⟨_,c,y,rfl⟩ := G
  let _ := Module.Finite.of_basis b
  obtain ⟨a,ha⟩ := basis_pair (levels_finite b x) (levels_mono b x).isChain_range
    (levels_top b x) (levels_finite c y) (levels_mono c y).isChain_range (levels_bot c y) b
  obtain ⟨s,hs⟩ := reweight b x a (fun L h => ha L (Or.inl h))
  obtain ⟨t,ht⟩ := reweight c y a (fun L h => ha L (Or.inr h))
  exact ⟨a,s,t,hs,ht⟩

end HeightGeometry.Flags
