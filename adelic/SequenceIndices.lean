import SequenceFlat

/-!
# Relabelling finite subsets of the sequence

An injection moves a profile to its image and assigns
level zero to the unused sites. This rule composes.
One local permutation therefore moves any given finite
set of sums to the required copies.
-/

noncomputable section
open Discrete Discrete.PartitionProfile CatZeroCone
open scoped CatZeroCone RealInnerProductSpace NNReal
namespace HeightGeometry.Frame

variable {K : Type} [Field K] {G : GaussianModel K} {x y z w : G.M.Filtration}
local notation "C(" i "," x ")" => (Symmetry.copy i • x)
local notation "R(" a "," x ")" => (Symmetry.rotation a • x)
local notation "self(" x ")" =>
  (GaussianModel.IsSelfSimilar (G := G) (fun c : ℝ≥0 => c • x))
local notation "dot(" a "," i ")" => ((UnitPair.toFun a i : ℝ≥0) : ℝ)
local notation "emb(" x "," y ")" => (C(0,x) ∔ C(1,y))

namespace ProfileSum
open Set Function Filter
variable {e f : ℕ ↪ ℕ} {σ τ : Symmetry}


def Carries (e : ℕ ↪ ℕ) (σ : Symmetry) : Prop :=
  ∀ (p : PartitionProfile) t ω ω', (σ • p) t ω ω' ↔
    p t (relabel e ω) (relabel e ω') ∧
      (t ≤ 0 → sitePartition (range (relabelSite e))ᶜ ω ω')

theorem Carries.id : Carries (.refl ℕ) 1 := by
  intro p t ω ω'
  rw [one_smul]
  exact (and_iff_left (fun _ => sitePartition_iff.mpr fun j h => (h ⟨j,rfl⟩).elim)).symm

theorem Carries.branch (a : Fin 2) : Carries (indexCopy a) (Symmetry.copy a) := by
  intro p t ω ω'
  have other : (range (siteCopy a))ᶜ = range (siteCopy a.rev) :=
    Set.ext <| forall_site.2 fun b n => by
      fin_cases a <;> fin_cases b <;> simp [siteCopy_inj,-Prod.exists]
  change _ ↔ _ ∧ (t ≤ 0 → sitePartition (range (siteCopy a))ᶜ ω ω')
  rw [copy_smul_iff,other,sitePartition_iff,forall_mem_range,funext_iff]
  rfl

theorem chained (e f : ℕ ↪ ℕ) (ω ω' : SampleSpace) :
    sitePartition (range (relabelSite (e.trans f)))ᶜ ω ω' ↔
    sitePartition (range (relabelSite e))ᶜ (relabel f ω) (relabel f ω') ∧
    sitePartition (range (relabelSite f))ᶜ ω ω' := by
  simp only [sitePartition_iff]
  constructor
  · intro h
    refine ⟨fun j off => h (relabelSite f j) ?_,fun j off => h j ?_⟩
    · rintro ⟨k,equal⟩
      exact off ⟨k,(relabelSite f).injective equal⟩
    rintro ⟨k,equal⟩
    exact off ⟨relabelSite e k,equal⟩
  rintro ⟨a,b⟩ j off
  by_cases m : j ∈ range (relabelSite f)
  · obtain ⟨k,rfl⟩ := m
    apply a k
    rintro ⟨i,rfl⟩
    exact off ⟨i,rfl⟩
  exact b j m

theorem Carries.trans (a : Carries e σ) (b : Carries f τ) :
    Carries (e.trans f) (τ * σ) := by
  intro p t ω ω'
  rw [mul_smul,b,a,chained,imp_and,and_assoc]
  rfl

theorem Carries.transport (a : Carries e σ) (b : Carries (e.trans f) τ)
    (u : ProfileSum G x) :
    ∀ᶠ D in atTop, relabelOn f D • σ • x = τ • x := by
  induction u with
  | atom p =>
    simp only [GaussianModel.symmetry_smul_filtration,GaussianModel.smul_filtration]
    have eq : ∀ᶠ D in atTop, relabelOn f D • σ • p = τ • p := by
      refine eventually_relabelOn_smul _ (fun t ω ω' => ?_)
      rw [b,a,chained,imp_and,and_assoc]
      rfl
    exact eq.mono fun D h => congrArg G.filtration h
  | join _ _ u v =>
    filter_upwards [u,v] with D h k
    rw [group_smul_coneAdd,group_smul_coneAdd,group_smul_coneAdd,h,k]

def index : ℕ → ℕ ↪ ℕ
  | 0 => indexCopy 0
  | i+1 => (index i).trans (indexCopy 1)

theorem site_index (i : ℕ) : Carries (index i) (place i) := by
  induction i with
  | zero => exact Carries.branch 0
  | succ i h => exact h.trans (Carries.branch 1)

theorem positions : Injective (fun p : ℕ × ℕ => index p.1 p.2) := by
  have split {i j : Fin 2} {a b : ℕ} (e : indexCopy i a = indexCopy j b) :
      i = j ∧ a = b := Prod.mk.inj (parity.injective (a₁ := (i,a)) (a₂ := (j,b)) e)
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  change index i a = index j b at e
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact Prod.ext rfl (split e).2
    | succ j => exact (Fin.zero_ne_one (split e).1).elim
  | succ i ih =>
    cases j with
    | zero => exact (Fin.zero_ne_one (split e).1.symm).elim
    | succ j =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ih (j := j) (split e).2)
      rfl

end ProfileSum
end HeightGeometry.Frame
