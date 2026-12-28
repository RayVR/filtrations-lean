import WeightedFlags

/-!
# The contrasts of a projective line

Give a line weight one and the quotient weight minus one.
Any two distinct such flags are opposite in the apartment
of a basis formed from their representatives.
-/

noncomputable section
open Module Set

namespace HeightGeometry.Flags
variable {k : Type} [Field k]

def vector : Option k → k × k
  | none => (0,1)
  | some t => (1,t)

theorem basis_lines {a b : Option k} (ne : a ≠ b) :
    ∃ e : Basis (Fin 2) k (k × k), e 0 = vector a ∧ e 1 = vector b := by
  let v := ![vector a,vector b]
  have ind : LinearIndependent k v := by
    rw [linearIndependent_fin2]
    change vector b ≠ 0 ∧ ∀ r : k, r • vector b ≠ vector a
    constructor
    · cases b <;> simp [vector]
    intro r eq
    have p := congrArg Prod.fst eq
    have q := congrArg Prod.snd eq
    cases a <;> cases b <;> simp [vector] at p q ne
    · simp [p] at q
    · exact ne ((one_mul _).symm.trans (p ▸ q)).symm
  have card : Fintype.card (Fin 2) = finrank k (k × k) := by
    rw [Module.finrank_prod,Module.finrank_self,Fintype.card_fin]
  let e := basisOfLinearIndependentOfCardEqFinrank ind card
  have h : (e : Fin 2 → k × k) = v := coe_basisOfLinearIndependentOfCardEqFinrank ind card
  exact ⟨e,by rw [h]; rfl,by rw [h]; rfl⟩

def contrast (i : Fin 2) : ℝ := if i = 0 then 1 else -1

def contrastLevels (a : Option k) (t : ℝ) : Submodule k (k × k) :=
  if t ≤ -1 then ⊤ else if t ≤ 1 then Submodule.span k {vector a} else ⊥

theorem sign_levels {a : Option k} {b : Basis (Fin 2) k (k × k)}
    {x : Fin 2 → ℝ} {i : Fin 2} (bi : b i = vector a)
    (sign : ∀ j, x j = if j = i then 1 else -1) :
    contrastLevels a = levels b x := by
  funext t
  unfold contrastLevels levels
  split_ifs with lo hi
  · have eq : {j | t ≤ x j} = univ := by
      refine eq_univ_of_forall fun j => ?_
      rw [Set.mem_ofPred_eq,sign]
      split_ifs <;> linarith only [lo]
    rw [eq,image_univ,b.span_eq]
  · have eq : {j | t ≤ x j} = {i} := by
      ext j
      by_cases e : j = i <;> simp [sign,e,hi,lo]
    rw [eq,image_singleton,bi]
  have eq : {j | t ≤ x j} = ∅ := by
    ext j
    by_cases e : j = i <;> simp [sign,e,hi,lo]
  rw [eq,image_empty,Submodule.span_empty]

def lineFlag (a : Option k) : Flag (Fin 2) k (k × k) :=
  ⟨contrastLevels a,by
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨e,l,_⟩ := basis_lines hb.symm
    exact ⟨e,contrast,sign_levels l (fun _ => rfl)⟩⟩

theorem contrasts {a b : Option k} (ne : a ≠ b) :
    ∃ e : Basis (Fin 2) k (k × k),
      lineFlag a = flag e contrast ∧ lineFlag b = flag e (-contrast) := by
  obtain ⟨e,l,r⟩ := basis_lines ne
  refine ⟨e,Subtype.ext (sign_levels l (fun _ => rfl)),Subtype.ext (sign_levels r ?_)⟩
  intro i
  fin_cases i <;> norm_num [contrast]

end HeightGeometry.Flags
