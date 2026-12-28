import HeightMinimum

/-!
# The variational problem at the scale of the public height

Center the quadratic penalty at an arbitrary input. A local
change of lattices contributes a linear term on each chain.
The arithmetic optimizer and its dual use the same point.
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

theorem large_factorial : Tendsto q₀ U atTop :=
  NNReal.tendsto_coe_atTop.mp (by simpa using tendsto_factorial_hyperfilter)

theorem local_sum_layers (hT : IsLocalSum Λ T)
    (rep : Represents w x) (hw : ∀ k, (w k).HasIntegerJumps R) :
    T x + R*T allX = ∑ i ∈ range (2*R), T level(w,R,i) := by
  obtain ⟨s,u,_,rfl⟩ := hT
  exact test_layers NNReal.factorial_pos s u rep hw

theorem arithmetic_gradient (hT : IsLocalSum Λ T) (x : X) (ht : 0 < t) :
    ∃ (p : X) (a : ℝ), At q₀ p a ∧ L(x,t,p) - t*a = ‖p‖^2 ∧
      ∀ (y : X) (b : ℝ), At q₀ y b → L(x,t,y) - t*b ≤ ⟪y,p⟫ := by
  let G (y : X) := L(x,t,y)
  have ct : Continuous G := by
    have cont := hT.lipschitzWith.continuous
    unfold G
    fun_prop
  have smul (s : ℝ≥0) (y : X) : G (s • y) = s * G y := by
    unfold G
    rw [hT.map_smul,CatZeroCone.inner_smul_left]
    ring
  have bd (y : X) : G y ≤ (‖x‖+t*Λ)*‖y‖ := by
    have z : T 0 = 0 := by simpa using hT.map_smul 0 0
    have h := hT.lipschitzWith.le_add_mul y 0
    rw [z,zero_add,← CatZeroCone.norm_def] at h
    unfold G
    linarith only [inner_le_norm_mul_norm y x,mul_le_mul_of_nonneg_left h ht.le]
  refine height_gradient ct smul NNReal.factorial_pos large_factorial ht bd ?_
  intro u v c d hu hv
  obtain ⟨s,z,_,rfl⟩ := hT
  have sub := sum NNReal.factorial_pos large_factorial s z hu hv
  refine sub.mono ?_
  rw [← sub_le_iff_le_add',le_div_iff₀ ht]
  unfold G
  simp only [test,HeightOneSpectrum.pairing]
  linarith only [inner_add_inner_le x u v,CatZeroCone.inner_comm u x,
    CatZeroCone.inner_comm v x,CatZeroCone.inner_comm (u ∔ v) x]

theorem arithmetic_support (hT : IsLocalSum Λ T) (x : X) (ht : 0 < t) (p : X)
    (top : L(x,t,allX) = ⟪allX,p⟫) :
    (∀ (y : X) (b : ℝ), At q₀ y b → L(x,t,y) - t*b ≤ ⟪y,p⟫) ↔
      ∀ (A : ℕ → X.M.Sub Unit) (c : ℕ → ℝ) (b : ℝ), Tendsto c U (𝓝 b) →
        (∀ k, IsDefinableFrom X.steps (A k) ∧ -X.boxDeg 0 (A k) / k.factorial ≤ c k) →
          L(x,t,pt(A)) - t*b ≤ ⟪pt(A),p⟫ := by
  let G (y : X) := L(x,t,y)
  have ct : Continuous G := by
    have cont := hT.lipschitzWith.continuous
    unfold G
    fun_prop
  have smul (s : ℝ≥0) (y : X) : G (s • y) = s * G y := by
    unfold G
    rw [hT.map_smul,CatZeroCone.inner_smul_left]
    ring
  have law {N : ℕ} {v : ℕ → X.M.Filtration} {y : X} (rep : Represents v y)
      (hw : ∀ k, (v k).HasIntegerJumps N) :
      G y + N*G allX = ∑ i ∈ range (2*N), G level(v,N,i) := by
    unfold G
    rw [sum_add_distrib,← Finset.mul_sum,← local_sum_layers hT rep hw,← Layers.inner_layers rep hw]
    ring
  simpa only [NNReal.coe_natCast] using
    height_support ct smul law NNReal.factorial_pos large_factorial ht p top

end HeightGeometry.Rate
