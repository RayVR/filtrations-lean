import FinitePrices
import New.Model.Adelic.Main

/-!
# A dual formula for the possible invariant heights

These are the heights allowed by the construction from lattices.
The final adelic model retains only some of these inequalities.
The price of a system of integral equations includes its index
at a finite set of primes.
-/

noncomputable section
open NumberField Discrete ValuedModule GaussianModel GaussianModel.Definable
  FreeAbelianGroup

namespace HeightGeometry.Prices

variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K}
  (L : GlobalLattices G)

/-- The conditions in the existence theorem for the auxiliary height. -/
def Allowed (η : G.Definable → ℝ) : Prop :=
  (∀ A B c, L.Builds A B c → η B ≤ η A + c) ∧
    (∀ A B, η (A.directSum B) = η A + η B) ∧
    ∀ (g : LocalPerm) A, η (g • A) = η A

/-- An equation can be used with either sign. A cost can only be added. -/
inductive Quote : FreeAbelianGroup G.Definable × ℝ → Prop
  | build {A B : G.Definable} {c : ℝ} :
    L.Builds A B c → Quote (of B - of A,c)
  | empty (z : ℤ) : Quote (z • of zero,0)
  | sum (A B : G.Definable) (z : ℤ) :
    Quote (z • (of (A.directSum B) - of A - of B),0)
  | perm (g : LocalPerm) (A : G.Definable) (z : ℤ) :
    Quote (z • (of (g • A) - of A),0)

/-- Finite additions of the listed requests. -/
def equations : AddSubmonoid (FreeAbelianGroup G.Definable × ℝ) :=
  AddSubmonoid.closure {p | Quote L p}

variable {L} {η : G.Definable → ℝ}

theorem Allowed.empty (h : Allowed L η) : η zero = 0 := by
  have lo := h.1 _ _ _ (GlobalLattices.builds_right (A := zero) (B := zero))
  have hi := h.1 _ _ _ (.map _ (GlobalLattices.zero_directSum_eq_map zero))
  linarith only [lo,hi,h.2.1 zero zero]

theorem allowed_iff : Allowed L η ↔ Supports (equations L) (lift η) := by
  rw [equations,supports_closure]
  constructor
  · intro h v c proof
    suffices ∀ p, Quote L p → lift η p.1 ≤ p.2 from this _ proof
    intro p hp
    cases hp with
    | build built =>
      simp only [map_sub,lift_apply_of]
      exact sub_le_iff_le_add'.mpr (h.1 _ _ _ built)
    | empty => simp [h.empty]
    | sum => simp [h.2.1]
    | perm => simp [h.2.2]
  intro cost
  refine ⟨fun A B c built => ?_,fun A B => ?_,fun g A => ?_⟩
  · have le := cost _ _ (Quote.build (L := L) built)
    rw [map_sub,lift_apply_of,lift_apply_of,sub_le_iff_le_add'] at le
    exact le
  · have lo := cost _ _ (Quote.sum (L := L) A B (-1))
    have hi := cost _ _ (Quote.sum (L := L) A B 1)
    simp only [neg_smul,one_smul,map_sub,map_neg,lift_apply_of] at lo hi
    linarith only [lo,hi]
  have lo := cost _ _ (Quote.perm (L := L) g A (-1))
  have hi := cost _ _ (Quote.perm (L := L) g A 1)
  simp only [neg_smul,one_smul,map_sub,map_neg,lift_apply_of] at lo hi
  linarith only [lo,hi]

theorem quote_mem {p} (h : Quote L p) : p ∈ equations L := AddSubmonoid.subset_closure h

variable (L)

theorem equations_total : Total (equations L) := by
  have zeroL : (of (zero : G.Definable),(0:ℝ)) ∈ equations L := by
    simpa using quote_mem (Quote.empty (L := L) 1)
  have zeroR : (-of (zero : G.Definable),(0:ℝ)) ∈ equations L := by
    simpa using quote_mem (Quote.empty (L := L) (-1))
  apply total_of_generators
  · intro A
    obtain ⟨c,hc⟩ := L.exists_builds zero A
    exact ⟨c,by simpa using (equations L).add_mem (quote_mem (.build (L := L) hc)) zeroL⟩
  intro A
  obtain ⟨c,hc⟩ := L.exists_builds A zero
  refine ⟨c,?_⟩
  have eq : of (zero : G.Definable) - of A + -of zero = -of A := by abel
  simpa only [Prod.mk_add_mk,add_zero,eq] using (equations L).add_mem
    (quote_mem (.build (L := L) hc)) zeroR

variable {L}

/-- Invariance and additivity impose no extra consistency condition. -/
theorem equations_consistent :
    Consistent (equations L) ↔ ∀ c, L.Builds zero zero c → 0 ≤ c := by
  constructor
  · intro ok c h
    exact ok c (by simpa using quote_mem (.build (L := L) h))
  intro h
  obtain ⟨η,hη⟩ := L.exists_invariant_height h
  exact (supports_iff (equations_total L)).mp ⟨_,allowed_iff.mp hη⟩

theorem sharp_height (base : ∀ c, L.Builds zero zero c → 0 ≤ c)
    (x : FreeAbelianGroup G.Definable) :
    ∃ η : G.Definable → ℝ, Allowed L η ∧ lift η x = supportValue (equations L) x := by
  simpa only [allowed_iff] using sharp_named _ (equations_total L)
    (equations_consistent.mpr base) x

theorem height_certificates (base : ∀ c, L.Builds zero zero c → 0 ≤ c)
    (x : FreeAbelianGroup G.Definable) (b : ℝ) :
    (∀ η, Allowed L η → lift η x ≤ b) ↔
      ∀ ε : ℝ, 0 < ε → ∃ c ∈ averages (equations L) x, c < b+ε := by
  simpa only [allowed_iff] using named_certificates _ (equations_total L)
    (equations_consistent.mpr base) x b

end HeightGeometry.Prices
