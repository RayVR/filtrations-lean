import ArithmeticGradient
import SubbundleMinimum

/-!
# The Lipschitz height from norms

A lower bound on the public Lipschitz height is equivalent to
the existence of a feasible point in a prescribed ball for each
positive quadratic parameter. The constraints use single moving
subspaces. There is no assumption of finite height on the input.
-/

noncomputable section
open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit FiltrationCone
  Filter Topology Finset RealFiltration ValuedModule MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Rate

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {q : ℕ → ℝ≥0} {x y : X} {a b : ℝ}
  {w : ℕ → X.M.Filtration} {R : ℕ}

open Multiplicity (represents_indicators)
local notation "U" => (hyperfilter ℕ)
local notation "C(" r ")" => (ofConst U (RealFiltration.const r) : X)
local notation "pt(" S ")" => (ofFamily U (fun k => indicator (S k)) : X)
local notation "level(" z "," R "," j ")" =>
  (ofFamily U (fun k => indicator (RealFiltration.step (z k) ((j : ℕ) + (1:ℝ) - (R : ℕ)))) : X)


local notation "q₀" => (fun k : ℕ => (Nat.factorial k : ℝ≥0))
local notation "allX" => (ofConst U (indicator (⊤ : X.M.Sub Unit)) : X)
variable {Λ : ℝ≥0} {T : X → ℝ} {t : ℝ}
local notation "L(" x "," t "," y ")" => (⟪y,x⟫ + t * T (y))

theorem gradient_mass (hT : IsLocalSum Λ T) (x p : X)
    (all : ∀ (y : X) (b : ℝ), At q₀ y b → L(x,t,y) - t*b ≤ ⟪y,p⟫) :
    L(x,t,allX) = ⟪allX,p⟫ := by
  have move (r : ℝ) : (0 : X).shift r = C(r) :=
    (Represents.zero.shift r).unique (Represents.const _) fun _ => rfl
  have eq := move_local hT 0 0 1
  rw [move,move,show T 0 = 0 by simpa using hT.map_smul 0 0] at eq
  have law (r : ℝ) := all _ _ (constant_at (X := X) NNReal.factorial_pos large_factorial r)
  simp only [JetGeometry.inner_constant,mul_zero,sub_zero] at law
  rw [Layers.full_indicator,JetGeometry.inner_constant,JetGeometry.inner_constant]
  linarith only [law 1,law (-1),congrArg (fun u => t*u) eq]

theorem closed_envelope [hT : IsLocalSum Λ T] (x : X) (h : At q₀ y b) :
    lipschitzHeight Λ x T ≤ b - T y + Λ * dist y x := by
  have cont := hT.lipschitzWith.continuous
  have cl : IsClosed {p : X × ℝ | lipschitzHeight Λ x T ≤ p.2 - T p.1 + Λ * dist p.1 x} :=
    isClosed_le continuous_const (by fun_prop)
  have sub : heightWitnesses X ⊆ {p : X × ℝ |
      lipschitzHeight Λ x T ≤ p.2 - T p.1 + Λ * dist p.1 x} := by
    rintro ⟨z,c⟩ hz
    exact lipschitzHeight_le hz
  exact closure_minimal sub cl (height_iff_closure.mp ((factorial ..).mp h))

theorem envelope_norm [hT : IsLocalSum Λ T] (x : X) (a : ℝ) :
    a ≤ lipschitzHeight Λ x T ↔
      ∀ t : ℝ, 0 < t → ∃ p : X,
        L(x,t,allX) = ⟪allX,p⟫ ∧
        (∀ (A : ℕ → X.M.Sub Unit) (c : ℕ → ℝ) (b : ℝ), Tendsto c U (𝓝 b) →
        (∀ k, IsDefinableFrom X.steps (A k) ∧ -X.boxDeg 0 (A k) / k.factorial ≤ c k) →
          L(x,t,pt(A)) - t*b ≤ ⟪pt(A),p⟫) ∧
        ‖p‖^2 ≤ ‖x‖^2 + (t*Λ)^2 - 2*t*a := by
  constructor
  · intro le t ht
    obtain ⟨p,b,hp,eq,all⟩ := arithmetic_gradient hT x ht
    have mass := gradient_mass hT x p all
    refine ⟨p,mass,(arithmetic_support hT x ht p mass).mp all,?_⟩
    have h := le.trans (closed_envelope (T := T) (Λ := Λ) x hp)
    have c := two_mul_le_add_sq (t*(Λ:ℝ)) (dist p x)
    rw [dist_sq_eq p x] at c
    linarith only [eq,c,mul_le_mul_of_nonneg_left h ht.le]
  intro ball
  apply le_ciInf
  rintro ⟨⟨y,b⟩,mem⟩
  have h : At q₀ y b := (factorial ..).mpr (height_iff_closure.mpr (subset_closure mem))
  change a ≤ b - T y + Λ * dist y x
  rw [← sub_le_iff_le_add']
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq (NNReal.coe_nonneg Λ) dist_nonneg fun r => ?_
  obtain eq | pos := eq_zero_or_pos r
  · simp [eq]
  have ht := NNReal.coe_pos.mpr pos
  obtain ⟨p,mass,single,le⟩ := ball r ht
  have bound := (arithmetic_support hT x ht p mass).mpr single _ _ h
  rw [dist_sq_eq]
  linarith only [le,bound,dist_sq_eq y p,sq_nonneg (dist y p)]

end HeightGeometry.Rate
