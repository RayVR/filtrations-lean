import EpigraphMinimum
import LayerSupport

/-!
# A minimum norm point for arithmetic height

Use the actual closed height, which can be infinite.
The parameter t is the cost of one unit of height.
The linear inequalities on moving subspaces characterize the
point by its norm, with a squared distance bound for competitors.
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

local notation "allX" => (ofConst U (indicator (⊤ : X.M.Sub Unit)) : X)
variable {T : X → ℝ}
  (cont : Continuous T)
  (hom : ∀ (s : ℝ≥0) (p : X), T (s • p) = s * T p)
  (layers : ∀ {N : ℕ} {v : ℕ → X.M.Filtration} {p : X}, Represents v p →
    (∀ k, (v k).HasIntegerJumps N) →
    T p + N * T (ofConst (hyperfilter ℕ) (indicator (⊤ : X.M.Sub Unit))) =
      ∑ i ∈ range (2*N), T (ofFamily (hyperfilter ℕ)
        (fun k => indicator ((v k).step ((i:ℝ)+1-N)))))
variable (hq : ∀ k, 0 < q k) (large : Tendsto q U atTop)

variable {t : ℝ}

include cont hom hq large in
theorem height_gradient (ht : 0 < t) {C : ℝ} (bound : ∀ y, T y ≤ C*‖y‖)
    (add : ∀ (u v : X) (c d : ℝ), At q u c → At q v d →
      At q (u ∔ v) (c+d + (T (u ∔ v)-T u-T v)/t)) :
    ∃ (p : X) (a : ℝ), At q p a ∧ T p - t*a = ‖p‖^2 ∧
      ∀ (y : X) (b : ℝ), At q y b → T y - t*b ≤ ⟪y,p⟫ := by
  let E (y : X) (b : ℝ) := At q y ((b+T y)/t)
  have cl : IsClosed {p : X × ℝ | E p.1 p.2} :=
    (closed q X).preimage (show Continuous (fun p : X × ℝ => (p.1,(p.2+T p.1)/t)) by fun_prop)
  have zero : E 0 0 := by
    have eq : T 0 = 0 := by simpa using hom 0 0
    simpa only [E,eq,zero_add,zero_div] using const_at_zero q X
  have smul (y : X) (b : ℝ) (s : ℝ≥0) (hy : E y b) : E (s • y) (s*b) := by
    unfold E at *
    rw [hom,← mul_add,div_eq_mul_inv,mul_assoc]
    simpa only [div_eq_mul_inv] using hy.smul s
  have plus (u v : X) (c d : ℝ) (l : E u c) (r : E v d) : E (u ∔ v) (c+d) := by
    unfold E at l r ⊢
    convert add u v _ _ l r using 1
    ring
  have lb (y : X) (b : ℝ) (h : E y b) : -b ≤ C*‖y‖ := by
    have pos := (le_div_iff₀ ht).mp (nonneg hq large h)
    linarith [bound y]
  obtain ⟨p,hit,all⟩ := epigraph_gradient E cl zero smul plus lb
  refine ⟨_,_,hit,?_,fun y b h => ?_⟩
  · field_simp
    ring
  have e : E y (t*b-T y) := by
    simpa [E,ht.ne',mul_div_cancel_left₀] using h
  rw [CatZeroCone.inner_comm]
  simpa only [neg_sub] using all y _ e

include cont hom layers hq large in
theorem height_support (ht : 0 < t) (p : X) (top : T allX = ⟪allX,p⟫) :
    (∀ y b, At q y b → T y - t*b ≤ ⟪y,p⟫) ↔
      ∀ (A : ℕ → X.M.Sub Unit) (c : ℕ → ℝ) (b : ℝ), Tendsto c U (𝓝 b) →
        (∀ k, IsDefinableFrom X.steps (A k) ∧ -X.boxDeg 0 (A k) / q k ≤ c k) →
          T pt(A) - t*b ≤ ⟪pt(A),p⟫ := by
  let G (y : X) := (T y - ⟪y,p⟫)/t
  have ct : Continuous G := by unfold G; fun_prop
  have scale (s : ℝ≥0) (y : X) : G (s • y) = s*G y := by
    unfold G
    rw [hom,CatZeroCone.inner_smul_left]
    ring
  have law {N : ℕ} {v : ℕ → X.M.Filtration} {y : X} (rep : Represents v y)
      (hw : ∀ k, (v k).HasIntegerJumps N) :
      G y + N*G allX = ∑ i ∈ range (2*N), G level(v,N,i) := by
    unfold G
    rw [← sum_div,sum_sub_distrib,← layers rep hw,← Layers.inner_layers rep hw p]
    ring
  have z : G allX = 0 := by simp [G,top]
  have iff (y : X) (b : ℝ) : G y ≤ b ↔ T y - t*b ≤ ⟪y,p⟫ := by
    unfold G
    rw [div_le_iff₀' ht,sub_le_comm]
  simp_rw [← iff]
  exact support_test ct scale law hq large z

theorem height_minimum {p : X} (hit : At q p a) (full : T p - t*a = ‖p‖^2)
    {z : X} (other : ∀ y b, At q y b → T y - t*b ≤ ⟪y,z⟫) :
    ‖p‖^2 + dist p z ^ 2 ≤ ‖z‖^2 := by
  rw [dist_sq_eq]
  linarith only [full,other _ _ hit]

end HeightGeometry.Rate
