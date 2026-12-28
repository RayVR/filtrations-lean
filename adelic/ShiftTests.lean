import Lib.Analysis.RealVariable.FilterMean

/-!
# Simultaneous inequalities for an invariant mean

Take a finite list of lower bounds on observables. Translate
each observable by its own word of symmetries. The test below
uses sums of these translates. It keeps all the bounds on one
mean, even when their index set is infinite.
-/

noncomputable section
open Filter

namespace HeightGeometry.Means

variable {I A J : Type*} {l : Filter I} {T : A → I → I}
  {μ : (I → ℝ) →ₗ[ℝ] ℝ} {u : J → I → ℝ}

/-- Invariance is required on the bounded functions only. -/
def Invariant (l : Filter I) (T : A → I → I) (μ : (I → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ a f, l.BoundedAtFilter f → μ (f ∘ T a) = μ f

/-- A word acts from left to right. -/
def shift (T : A → I → I) : List A → I → I
  | [] => id
  | a :: w => shift T w ∘ T a

/-- Sum the observables after the specified changes of coordinates. -/
def sample (T : A → I → I) (u : J → I → ℝ) (d : List (J × List A)) : I → ℝ :=
  (d.map fun p => u p.1 ∘ shift T p.2).sum

theorem sample_add (d e : List (J × List A)) :
    sample T u (d ++ e) = sample T u d + sample T u e := by simp [sample]

theorem sample_shift (a : A) (d : List (J × List A)) :
    sample T u d ∘ T a = sample T u (d.map fun p => (p.1,a :: p.2)) := by
  induction d with
  | nil => rfl
  | cons p d ih =>
    ext i
    simpa only [sample, List.map_cons, List.sum_cons, Pi.add_apply, shift,
      Function.comp_apply, add_right_inj] using congrFun ih i

theorem shift_tendsto (keeps : ∀ a, Tendsto (T a) l l) (w : List A) :
    Tendsto (shift T w) l l := by
  induction w with
  | nil => exact tendsto_id
  | cons a _ ih => exact ih.comp (keeps a)

theorem Invariant.word (inv : Invariant l T μ) (keeps : ∀ a, Tendsto (T a) l l)
    {f} (hf : l.BoundedAtFilter f) (w : List A) :
    μ (f ∘ shift T w) = μ f := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    exact (inv a (f ∘ shift T w) (hf.comp_tendsto (shift_tendsto keeps w))).trans ih

theorem bounded_sample (keeps : ∀ a, Tendsto (T a) l l)
    (hu : ∀ j, l.BoundedAtFilter (u j)) (d : List (J × List A)) :
    l.BoundedAtFilter (sample T u d) := by
  induction d with
  | nil => exact (l.boundedFilterSubmodule ℝ (β := ℝ)).zero_mem
  | cons p d ih => exact ((hu p.1).comp_tendsto (shift_tendsto keeps p.2)).add ih

theorem Invariant.eval (inv : Invariant l T μ) (keeps : ∀ a, Tendsto (T a) l l)
    (hu : ∀ j, l.BoundedAtFilter (u j)) (d : List (J × List A)) :
    μ (sample T u d) = (d.map fun p => μ (u p.1)).sum := by
  induction d with
  | nil => exact map_zero μ
  | cons p d ih =>
    change μ (u p.1 ∘ shift T p.2 + sample T u d) = _
    rw [map_add,inv.word keeps (hu p.1),ih,List.map_cons,List.sum_cons]

theorem sample_nonneg (inv : Invariant l T μ) (keeps : ∀ a, Tendsto (T a) l l)
    (hu : ∀ j, l.BoundedAtFilter (u j)) (ge : ∀ j, 0 ≤ μ (u j)) (d : List (J × List A)) :
    0 ≤ μ (sample T u d) := by
  rw [inv.eval keeps hu]
  exact List.sum_nonneg (by simp only [List.forall_mem_map]; exact fun p _ => ge p.1)

/-- A nonnegative mean forces arbitrarily close lower tests. -/
theorem frequent (hm : l.IsGeneralizedLimit μ) {f} (hf : l.BoundedAtFilter f)
    (ge : 0 ≤ μ f) {ε : ℝ} (pos : 0 < ε) :
    ∃ᶠ i in l, -ε ≤ f i := by
  intro h
  have le := hm.le_apply (f := -f) (a := ε) hf.neg (h.mono fun i hi => by
    change ε ≤ -f i
    linarith [not_le.mp hi])
  rw [map_neg] at le
  linarith

end HeightGeometry.Means
