import DegreeBoundary

/-!
# How large must the sets of allowed points be?

Suppose each stage has its own set of allowed points. There
is an exact threshold for the ability to decide finite degree
from the values at all allowed moving points. The threshold
does not change if every fixed local test is available.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration Filter Topology CatZeroCone
open scoped RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {U : ℕ → Set (OnePoint F)}

/-- On a large set of indices there must be infinitely many
points to choose from. The other indices do not matter. -/
theorem allowed_distance (large : ∀ᶠ n in hyperfilter ℕ, (U n).Infinite)
    (Ω Ψ : LimitBundleFiltration A) :
    ∃ s : ℕ → OnePoint F, (∀ᶠ n in hyperfilter ℕ, s n ∈ U n) ∧
      dist (movingFibre s Ω) (movingFibre s Ψ) = dist Ω Ψ := by
  classical
  let V := fun n => if (U n).Infinite then U n else Set.univ
  have inf (n) : (V n).Infinite := by
    unfold V
    split
    · assumption
    · exact Set.infinite_univ
  obtain ⟨s,ok,eq⟩ := moving_distance Ω Ψ inf
  refine ⟨s,?_,eq⟩
  filter_upwards [large] with n hn
  simpa [V,hn] using ok n

/-- The moving fibres suffice to decide finite degree exactly
when the allowed sets are infinite on an ultrafilter member.
The necessity holds even with every fixed local test. -/
theorem sampling_threshold (A : FiltrationCone F) (U : ℕ → Set (OnePoint F)) :
    (∀ᶠ n in hyperfilter ℕ, (U n).Infinite) ↔
      ∀ Ω Ψ : LimitBundleFiltration A, Ω.HasFiniteDegree →
        (∀ s, Ω.fibre s = Ψ.fibre s ∧
          ∀ z : A, localParabolicDegree s z Ω = localParabolicDegree s z Ψ) →
        (∀ s : ℕ → OnePoint F, (∀ᶠ n in hyperfilter ℕ, s n ∈ U n) →
          movingFibre s Ω = movingFibre s Ψ) → Ψ.HasFiniteDegree := by
  classical
  constructor
  · intro large Ω Ψ finite _ same
    obtain ⟨s,ok,eq⟩ := allowed_distance large Ω Ψ
    have equal := dist_eq_zero.mp (eq.symm.trans (dist_eq_zero.mpr (same s ok)))
    exact equal ▸ finite
  intro decides
  by_contra small
  have finite : ∀ᶠ n in hyperfilter ℕ, (U n).Finite :=
    (Ultrafilter.eventually_not.mpr small).mono fun _ h => not_not.mp h
  let T := fun n => if h : (U n).Finite then h.toFinset else ∅
  obtain ⟨Ω,member,bound,_,size,orth,_⟩ := orthogonal_curve A one_pos
  have ne : Ω.fibre (0 : F) ≠ Ω.fibre OnePoint.infty := by
    intro eq
    have zero := orth (0 : F) OnePoint.infty (by simp)
    rw [eq,inner_self,norm_fibre,size] at zero
    exact (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne' zero
  obtain ⟨Y,all,keep,_⟩ := degree_boundary T member ne
  let a := fun _ : ℕ => false
  apply (all a).2.2.1
  refine decides Ω (Y a) bound (fun s => ?_) fun s ok => (keep a s ?_).symm
  · obtain ⟨eq,tests⟩ := (all a).2.2.2.2 s
    exact ⟨eq.symm,fun z => (tests z).symm⟩
  filter_upwards [finite,ok] with n hn mem
  simpa only [T,dite_eq_left hn,Set.Finite.mem_toFinset] using mem

end JetGeometry
