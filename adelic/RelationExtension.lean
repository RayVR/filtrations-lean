import InvariantTests

/-!
# Bounded combinations of unbounded observables

A prescribed table of values may include unbounded
observables. A mean should vanish on the span of the
differences between the observables and the table. For
the bounded part of the mean, only bounded elements
of this span impose restrictions.
-/

noncomputable section
open Filter

namespace HeightGeometry.Means

variable {I A J : Type*} {l : Filter I} {T : A → I → I}
  {μ : (I → ℝ) →ₗ[ℝ] ℝ} {u : J → I → ℝ}
variable {B : (I → ℝ) → Prop}

private theorem extend {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U W : Submodule ℝ E) (f : E →ₗ[ℝ] ℝ)
    (zero : ∀ x ∈ U, x ∈ W → f x = 0) :
    ∃ g : E →ₗ[ℝ] ℝ, (∀ x ∈ U, g x = f x) ∧ W ≤ g.ker := by
  let q := W.mkQ.comp U.subtype
  obtain ⟨s,hs⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  obtain ⟨h,hh⟩ := ((f.comp U.subtype).comp s).exists_extend
  refine ⟨h.comp W.mkQ,?_,?_⟩
  · intro x hx
    let a : U := ⟨x,hx⟩
    let b := s (q.rangeRestrict a)
    have eq : W.mkQ b.val = W.mkQ x :=
      congrArg Subtype.val (LinearMap.congr_fun hs (q.rangeRestrict a))
    have hw : b.val - x ∈ W := by
      rw [← W.ker_mkQ, LinearMap.mem_ker, map_sub, eq, sub_self]
    have same : f b.val = f x := sub_eq_zero.mp
      ((map_sub f b.val x).symm.trans (zero _ (U.sub_mem b.property hx) hw))
    exact (LinearMap.congr_fun hh (q.rangeRestrict a)).trans same
  intro x hx
  have eq : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hx
  rw [LinearMap.mem_ker,LinearMap.comp_apply,eq,map_zero]

theorem adjust (keeps : ∀ a, Tendsto (T a) l l) (hb : ∀ f, B f → l.BoundedAtFilter f)
    (h : Allowed l T B μ) {W : Submodule ℝ (I → ℝ)}
    (zero : ∀ f ∈ W, l.BoundedAtFilter f → μ f = 0) :
    ∃ ν, Allowed l T B ν ∧ W ≤ ν.ker ∧ ∀ f, l.BoundedAtFilter f → ν f = μ f := by
  obtain ⟨ν,eq,vanish⟩ := extend (l.boundedFilterSubmodule ℝ (β := ℝ)) W μ
    (fun f bd hf => zero f hf bd)
  refine ⟨ν,⟨⟨?_⟩,?_,?_⟩,vanish,eq⟩
  · intro f a b mem
    rw [eq f mem.boundedAtFilter]
    exact h.1.mem_Icc mem
  · intro a f hf
    rw [eq (f ∘ T a) (hf.comp_tendsto (keeps a)),eq _ hf]
    exact h.2.1 a f hf
  intro b h'
  rw [eq _ (hb _ h')]
  exact h.2.2 b h'

/-- A signed test is a bounded linear relation. -/
abbrev Relations (l : Filter I) (W : Submodule ℝ (I → ℝ)) :=
  {f : I → ℝ // f ∈ W ∧ l.BoundedAtFilter f}

theorem relations_iff (comm : ∀ a a', (T a).Commute (T a')) (keeps : ∀ a, Tendsto (T a) l l)
    (z : B 0)
    (add : ∀ f g, B f → B g → ∃ b, B b ∧ b ≤ f + g)
    (comp : ∀ a f, B f → B (f ∘ T a)) (hb : ∀ f, B f → l.BoundedAtFilter f)
    (W : Submodule ℝ (I → ℝ)) {ε : ℝ} (pos : 0 < ε) :
    (∃ μ, Allowed l T B μ ∧ W ≤ μ.ker) ↔
    ∀ b, B b → ∀ d : List (Relations l W × List A),
      ∃ᶠ i in l, -ε ≤ b i + sample T Subtype.val d i := by
  rw [← test_iff comm keeps z add comp hb (fun j : Relations l W => j.property.2) pos]
  constructor
  · rintro ⟨ν,h,w⟩
    exact ⟨ν,h,fun j => (LinearMap.mem_ker.mp (w j.property.1)).ge⟩
  rintro ⟨ν,h,w⟩
  have zero : ∀ f ∈ W, l.BoundedAtFilter f → ν f = 0 := by
    intro f hf b
    apply le_antisymm _ (w ⟨f,hf,b⟩)
    have le : 0 ≤ ν (-f) := w ⟨-f,W.neg_mem hf,b.neg⟩
    rwa [map_neg,neg_nonneg] at le
  obtain ⟨ν',h',zero',_⟩ := adjust keeps hb h zero
  exact ⟨ν',h',zero'⟩

end HeightGeometry.Means
