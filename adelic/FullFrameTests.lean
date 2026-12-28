import ReducedFrame

/-!
# The same degree in every frame

At a prime of good reduction, two filtrations with equal
geometric degree have identical reduced degrees in every
fixed or moving projective frame.
-/
noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration FiltrationCone
open CatZeroCone Matrix Filter
open scoped MatrixGroups

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω Ψ : LimitBundleFiltration A}

variable (𝔭 : HeightOneSpectrum (𝓞 F))

/-- The degree in a fixed frame depends only on its determinant test. -/
theorem fixed_frames (finite : Ω.HasFiniteDegree) (finite' : Ψ.HasFiniteDegree)
    (degree : Ω.degree = Ψ.degree)
    (good : (𝔭.redBundleFiltration Ω).degree = Ω.degree)
    (good' : (𝔭.redBundleFiltration Ψ).degree = Ψ.degree) (G : GL (Fin 2) F) :
    (𝔭.redBundleFiltration (Ω.pullback (RationalMap.mobius G))).degree =
      (𝔭.redBundleFiltration (Ψ.pullback (RationalMap.mobius G))).degree := by
  have left := frame_reduction 𝔭 G finite good
  have right := frame_reduction 𝔭 G finite' good'
  by_cases h : integralFrame 𝔭 G
  · exact (left.1 h).trans (degree.trans (right.1 h).symm)
  exact (left.2 h).trans (right.2 h).symm

/-- Moving affine coordinates do not distinguish two inputs of the same
degree if both have good reduction in the original chart. -/
theorem moving_frames (finite : Ω.HasFiniteDegree) (finite' : Ψ.HasFiniteDegree)
    (degree : Ω.degree = Ψ.degree)
    (good : (𝔭.redBundleFiltration Ω).degree = Ω.degree)
    (good' : (𝔭.redBundleFiltration Ψ).degree = Ψ.degree)
    (u w : ℕ → F) (nw : ∀ n, w n ≠ 0) :
    (𝔭.redBundleFiltration (varying (fun n => affineLine (u n) _ (nw n)) Ω)).degree =
      (𝔭.redBundleFiltration (varying (fun n => affineLine (u n) _ (nw n)) Ψ)).degree := by
  have test (Λ : LimitBundleFiltration A) (fin : Λ.HasFiniteDegree)
      (eq : (𝔭.redBundleFiltration Λ).degree = Λ.degree) :=
    full_disc 𝔭 (Ω := Λ) (a := u) (c := fun _ => 0) (d := fun _ => 1) nw
      (fun _ => one_ne_zero)
      (show (𝔭.redBundleFiltration (Λ.pullback (affineLine 0 1 one_ne_zero))).degree = Λ.degree
        by rw [standard_chart fin,eq]) fin
  have left := test Ω finite good
  have right := test Ψ finite' good'
  by_cases h : ∀ᶠ n in hyperfilter ℕ, 𝔭.valuation F (w n) = 𝔭.valuation F 1 ∧
      𝔭.valuation F (u n-0) ≤ 𝔭.valuation F 1
  · exact (left.1 h).trans (degree.trans (right.1 h).symm)
  exact (left.2 h).trans (right.2 h).symm

open CatZeroCone.Ultralimit MetricLatticeHom

/-- A single sequence of affine coordinates computes the degree in a moving
projective frame for every input. The affine coordinates depend only on the
frame and the prime. -/
theorem moving_factor (γ : ℕ → GL (Fin 2) F) :
    ∃ (a b : ℕ → F) (nb : ∀ n, b n ≠ 0), ∀ {Λ : LimitBundleFiltration A},
      Λ.HasFiniteDegree →
      (𝔭.redBundleFiltration (varying (fun n => RationalMap.mobius (γ n)) Λ)).degree =
        (𝔭.redBundleFiltration (varying (fun n => affineLine (a n) _ (nb n)) Λ)).degree := by
  classical
  choose T G H up down row using fun n => frame_row 𝔭 (γ n)
  let B (n : ℕ) := γ n * (G n)⁻¹
  let a (n : ℕ) := B n 0 1 / B n 1 1
  let b (n : ℕ) := B n 0 0 / B n 1 1
  have split (n) : ∃ nb : b n ≠ 0, ∀ s, RationalMap.mobius (γ n) s =
      affineLine (a n) _ nb (RationalMap.mobius (G n) s) :=
    (affine_factor (γ n) (G n) (row n)).2
  choose nb comp using split
  refine ⟨a,b,nb,?_⟩
  intro Λ finite
  let f (n) := RationalMap.mobius (γ n)
  let g (n) := affineLine (a n) _ (nb n)
  let h (n) := RationalMap.mobius (H n)
  let r := A.reductionAt 𝔭
  have eq : 𝔭.redBundleFiltration (varying f Λ) =
      varying h (𝔭.redBundleFiltration (varying g Λ)) := by
    obtain ⟨ξ,_,rep,_,bound⟩ := finite.degreeLE
    have left := represents_mapUltralimit r.subbundleHom (represents_varying f rep)
    have right := represents_varying (X := A.LimitFibre 𝔭) h
      (represents_mapUltralimit r.subbundleHom (represents_varying g rep))
    apply left.unique right
    intro n
    have e : (ξ n).map (Subbundle.pullback (f n)) =
        ((ξ n).map (Subbundle.pullback (g n))).map (Subbundle.pullback (RationalMap.mobius (G n))) :=
      RealFiltration.ext fun t =>
        pullback_comp _ _ _ (Eventually.of_forall (comp n)) ((bound n).1.stepsIn t)
    change ((ξ n).map (Subbundle.pullback (f n))).map r.subbundleHom = _
    rw [e]
    exact filtration_transport r (T n) (G n) (H n) (up n) (down n) ((bound n).1.pullback _)
  rw [eq]
  have fin := (degreeLE_iff.mp (varying_degree_le g (fun _ => rfl) finite)).1
  have red := (𝔭.parabolicDegree_le_redBundleFiltration fin (s := fun _ : Empty => OnePoint.infty)
    (fun _ => by contradiction) 0).1
  exact (varying_degree h (fun n => RationalMap.mobius (H n)⁻¹) (fun _ => rfl) (fun _ => rfl)
    (fun _ => Eventually.of_forall fun _ => by simp [h]) red).2

/-- The degree comparison allows an arbitrary projective frame at each index. -/
theorem moving_projective (finite : Ω.HasFiniteDegree) (finite' : Ψ.HasFiniteDegree)
    (degree : Ω.degree = Ψ.degree)
    (good : (𝔭.redBundleFiltration Ω).degree = Ω.degree)
    (good' : (𝔭.redBundleFiltration Ψ).degree = Ψ.degree) (γ : ℕ → GL (Fin 2) F) :
    (𝔭.redBundleFiltration (varying (fun n => RationalMap.mobius (γ n)) Ω)).degree =
      (𝔭.redBundleFiltration (varying (fun n => RationalMap.mobius (γ n)) Ψ)).degree := by
  obtain ⟨a,b,nb,e⟩ := moving_factor (A := A) 𝔭 γ
  rw [e finite,e finite']
  exact moving_frames 𝔭 finite finite' degree good good' a b nb

end JetGeometry
