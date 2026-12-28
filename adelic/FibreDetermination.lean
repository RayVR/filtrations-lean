import FibreAgreement

/-!
# Exactly the infinite subsets determine a filtration

This holds on the closed cone even after fixing a positive
degree and the squared norm log 2. At a finite set of m points,
use the interval (D/m,2D/m] before the pullback of degree m.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone Filter Topology

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {S : Set (OnePoint F)} {Ω Ψ : LimitBundleFiltration A}

/-- The two filtrations need only agree on an infinite subset.
No common support, degree bound or choice of parameters is needed. -/
theorem determined_by_fibres (many : S.Infinite)
    (left : Ω ∈ hnClosure A) (right : Ψ ∈ hnClosure A)
    (same : ∀ s ∈ S, Ω.fibre s = Ψ.fibre s) : Ω = Ψ := by
  have lim := closure_distance (X := A) (by
    intro I _ ν z s off t le
    exact adelic_full_contact z off le) left right
  by_contra ne
  have pos := lim.eventually_const_lt (dist_pos.mpr ne)
  obtain ⟨s,hs,h⟩ := ((frequently_cofinite_iff_infinite.mpr many).and_eventually pos).exists
  exact (dist_pos.mp h) (same s hs)

/-- Even an observer with access to the fibres, local degrees,
global degree and norm can fail on any finite set. -/
theorem finite_indistinguishable (A : FiltrationCone F) {D : ℝ} (pos : 0 < D)
    (small : S.Finite) :
    ∃ Ω Ψ : LimitBundleFiltration A, Ω ∈ hnClosure A ∧ Ψ ∈ hnClosure A ∧
      Ω.HasFiniteDegree ∧ Ψ.HasFiniteDegree ∧ Ω.degree = D ∧ Ψ.degree = D ∧
      ‖Ω‖^2 = Real.log 2 ∧ ‖Ψ‖^2 = Real.log 2 ∧ Ω ≠ Ψ ∧
      (∀ s ∈ S, Ω.fibre s = Ψ.fibre s) ∧
      (∀ s ∈ S, ∀ y : A, localParabolicDegree s y Ω = localParabolicDegree s y Ψ) ∧
      ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F), (∀ i, ν i ∈ S) →
        ∀ x : I → A, parabolicDegree ν x Ω = parabolicDegree ν x Ψ := by
  classical
  let T := insert OnePoint.infty small.toFinset
  have nonempty : T.Nonempty := Finset.insert_nonempty ..
  have count : (0:ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr nonempty
  obtain ⟨_,_,family⟩ := finite_agreement A (div_pos pos count)
  obtain ⟨f,h,far⟩ := family T nonempty
  have deg (b) : (f b).degree = D := (h b).2.2.1.trans (mul_div_cancel₀ D count.ne')
  have inside (s) (hs : s ∈ S) : s ∈ T := Finset.mem_insert_of_mem (small.mem_toFinset.mpr hs)
  obtain ⟨_,apart,_,equal⟩ := far 0 1 zero_ne_one
  have ne : f 0 ≠ f 1 := by
    intro eq
    rw [eq,dist_self] at apart
    linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  refine ⟨f 0,f 1,(h 0).1,(h 1).1,(h 0).2.1,(h 1).2.1,deg 0,deg 1,
    (h 0).2.2.2.1,(h 1).2.2.2.1,ne,?_,fun s hs => equal s (inside s hs),?_⟩
  · intro s hs
    exact ((h 0).2.2.2.2 s (inside s hs)).trans ((h 1).2.2.2.2 s (inside s hs)).symm
  intro I _ ν mem x
  rw [parabolicDegree,parabolicDegree,deg,deg]
  exact congrArg (· - D) (Finset.sum_congr rfl fun i _ => equal _ (inside _ (mem i)) (x i))

/-- Fix the degree in advance. For every finite sample there are
still globally separated solutions with exactly that degree. -/
theorem determination_iff (A : FiltrationCone F) {D : ℝ} (pos : 0 < D)
    (S : Set (OnePoint F)) :
    S.Infinite ↔
      ∀ Ω Ψ : LimitBundleFiltration A, Ω ∈ hnClosure A → Ψ ∈ hnClosure A → Ω.HasFiniteDegree → Ψ.HasFiniteDegree →
        Ω.degree = D → Ψ.degree = D → ‖Ω‖^2 = Real.log 2 → ‖Ψ‖^2 = Real.log 2 →
        (∀ s ∈ S, Ω.fibre s = Ψ.fibre s) → Ω = Ψ := by
  refine ⟨fun many _ _ h k _ _ _ _ _ _ => determined_by_fibres many h k,?_⟩
  intro separate small
  obtain ⟨Ω,Ψ,h,k,f,g,d,e,a,b,ne,eq,_⟩ := finite_indistinguishable A pos small
  exact ne (separate Ω Ψ h k f g d e a b eq)

end JetGeometry
