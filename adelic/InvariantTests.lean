import ShiftTests

/-!
# A single base inequality and a finite sample

The base tests include zero and admit a lower bound for
the sum of any two tests. A block sum gives this property
in the application to log volumes.
-/

noncomputable section
open Filter

namespace HeightGeometry.Means

variable {I A J : Type*} {l : Filter I} {T : A → I → I}
  {μ : (I → ℝ) →ₗ[ℝ] ℝ} {u : J → I → ℝ}
variable {B : (I → ℝ) → Prop}

/-- The admissible means on the given base tests. -/
def Allowed (l : Filter I) (T : A → I → I) (B : (I → ℝ) → Prop)
    (μ : (I → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  l.IsGeneralizedLimit μ ∧ Invariant l T μ ∧ ∀ b, B b → 0 ≤ μ b

theorem test_iff (comm : ∀ a a', (T a).Commute (T a')) (keeps : ∀ a, Tendsto (T a) l l)
    (z : B 0)
    (add : ∀ f g, B f → B g → ∃ b, B b ∧ b ≤ f + g)
    (comp : ∀ a f, B f → B (f ∘ T a)) (hb : ∀ f, B f → l.BoundedAtFilter f)
    (hu : ∀ j, l.BoundedAtFilter (u j)) {ε : ℝ} (pos : 0 < ε) :
    (∃ μ, Allowed l T B μ ∧ ∀ j, 0 ≤ μ (u j)) ↔
    ∀ b, B b → ∀ d : List (J × List A), ∃ᶠ i in l, -ε ≤ b i + sample T u d i := by
  constructor
  · rintro ⟨ν,⟨lim,inv,ge⟩,gu⟩ b h d
    exact frequent lim ((hb b h).add (bounded_sample keeps hu d))
      (by rw [map_add]; exact add_nonneg (ge b h) (sample_nonneg inv keeps hu gu d)) pos
  intro often
  let C : AddSubmonoid (I → ℝ) :=
    { carrier := {f | ∃ b, B b ∧ ∃ d : List (J × List A), b + sample T u d ≤ f}
      zero_mem' := ⟨0,z,[],by simp [sample]⟩
      add_mem' := by
        rintro f g ⟨b,h,d,le⟩ ⟨c,k,e,le'⟩
        obtain ⟨r,hr,lt⟩ := add b c h k
        refine ⟨r,hr,d ++ e,?_⟩
        rw [sample_add]
        exact (add_le_add_left lt _).trans (by rw [add_add_add_comm]; exact add_le_add le le') }
  have closed : ∀ a, ∀ f ∈ C, f ∘ T a ∈ C := by
    rintro a f ⟨b,h,d,le⟩
    refine ⟨_,comp a b h,d.map fun p => (p.1,a :: p.2),?_⟩
    rw [← sample_shift]
    exact fun i => le (T a i)
  have freq : ∀ f ∈ C, ∃ᶠ i in l, -ε ≤ f i := by
    rintro f ⟨b,h,d,le⟩
    exact (often b h d).mono fun i hi => hi.trans (le i)
  obtain ⟨ν,lim,nonneg,inv⟩ :=
    exists_isGeneralizedLimit_nonneg_invariant comm keeps C closed freq
  exact ⟨ν,⟨lim,inv,fun b h => nonneg b ⟨b,h,[],by simp [sample]⟩ (hb b h)⟩,
    fun j => nonneg _ ⟨0,z,[(j,[])],by simp [sample,shift]⟩ (hu j)⟩

end HeightGeometry.Means
