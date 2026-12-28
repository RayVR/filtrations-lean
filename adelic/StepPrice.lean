import AdelicPrices

/-!
# Change only the price of adding a product of steps

The ordinary price list contains all the equation and coordinate
operations. Retain it and also permit the smaller price c per step.
-/

noncomputable section
open NumberField ValuedModule RankModule Matrix Discrete Gaussian
open GaussianModel.Definable GlobalLattices
namespace HeightGeometry.Prices
variable {K : Type} [Field K] [NumberField K]
 {G : GaussianModel K} (L : GlobalLattices G) (c : ℝ)

/-- Chains that can add a product of k steps at cost kc. -/
inductive StepPrice : G.Definable → G.Definable → ℝ → Prop
  | usual {A B t} : L.Builds A B t → StepPrice A B t
  | steps {J : Type} [Fintype J] {A} (U : J → G.steps) :
      StepPrice A (A.directSum (box U)) (Fintype.card J * c)
  | trans {A B C s t} : StepPrice A B s → StepPrice B C t → StepPrice A C (t+s)

variable {L c} {A B : G.Definable} {t : ℝ}

theorem StepPrice.beside (a : StepPrice L c A B t) (E : G.Definable) :
    StepPrice L c (A.directSum E) (B.directSum E) t := by
  induction a with
  | usual b => exact .usual (b.directSum E)
  | @steps J _ X U => simpa only [zero_add] using
      (StepPrice.steps (L := L) (c := c) (A := directSum X E) U).trans (.usual .swap)
  | trans _ _ i j => exact .trans i j

theorem StepPrice.translate (a : StepPrice L c A B t) (g : LocalPerm) :
    StepPrice L c (g • A) (g • B) t := by
  induction a with
  | usual b => exact .usual (b.smul g)
  | steps U =>
    rw [smul_directSum,smul_box]
    exact .steps _
  | trans _ _ i j => exact .trans i j

local instance : Zero G.Definable := ⟨zero⟩
local instance : Add G.Definable := ⟨directSum⟩

theorem price_list (ok : ∀ x, StepPrice L c zero zero x → 0 ≤ x) :
    IsPriceList (StepPrice L c) where
  trans := .trans
  add_right u E := u.beside E
  add_right_comm _ _ _ := .usual .swap
  zero_add B := ⟨.usual (.map _ (zero_directSum_eq_map B)),.usual builds_right⟩
  exists_price A B := by
    obtain ⟨b,h⟩ := L.exists_builds A B
    exact ⟨b,.usual h⟩
  bddBelow := ⟨0,ok⟩

theorem invariant_price (ok : ∀ x, StepPrice L c zero zero x → 0 ≤ x) :
    ∃ η, Allowed L η ∧ ∀ {J : Type} [Fintype J] (U : J → G.steps),
      η (box U) ≤ Fintype.card J * c := by
  have moves (g : LocalPerm) f (a : f ∈ additiveValues (StepPrice L c)) :
      f ∘ (g • ·) ∈ additiveValues (StepPrice L c) :=
    comp_mem_additiveValues a (zero := mk_congr (Reduction.app_bot _))
      (add := fun _ _ => smul_directSum ..) (keeps := fun _ _ _ b => b.translate g)
  have finite (s : Finset LocalPerm) :
      ∃ D : Subgroup LocalPerm, Finite D ∧ ∀ g ∈ s, g ∈ D := by
    obtain ⟨I,b⟩ : ∃ I, ∀ g ∈ s, g.1 ∈ localPermsOn I :=
      (s.eventually_all.2 fun g _ => g.eventually_mem_localPermsOn).exists
    exact ⟨(localPermsOn I).subgroupOf localPerms,inferInstance,b⟩
  have k := price_list ok
  obtain ⟨η,⟨⟨_,b⟩,a⟩,h⟩ : ∃ f ∈ additiveValues (StepPrice L c),
      ∀ g : LocalPerm, f ∘ (g • ·) = f :=
    k.isCompact_additiveValues.exists_forall_comp_smul_eq convex_additiveValues
      k.additiveValues_nonempty moves finite
  refine ⟨η,⟨fun _ _ _ x => b _ _ _ (.usual x),a,fun g => congrFun (h g)⟩,?_⟩
  intro J _ U
  have v := b zero _ _ (.steps U)
  exact le_of_add_le_add_left (by rw [← a]; exact v)

end HeightGeometry.Prices
