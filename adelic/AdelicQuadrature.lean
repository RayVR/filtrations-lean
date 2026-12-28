import AdelicTransform

/-!
# The arithmetic gradient from exchange

The degree of a definable subspace is the input. The exchange law
and the upper bound give the gradient and its supporting inequality.
The envelope then uses the same independent rank tests.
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

variable (s : Finset (HeightOneSpectrum (𝓞 F))) (u : HeightOneSpectrum (𝓞 F) → X)
local notation "T₀" => (test NNReal.factorial_pos s u)
local notation "localAt(" k ")" => (fun i => (Nat.factorial k : ℝ≥0) • Ultralimit.out (u i) k)
local notation "Γ(" x "," t ")" => (fun (k : ℕ) (A : X.M.Sub Unit) =>
  ⟪indicator A,Ultralimit.out x k⟫ + t *
    (AdelicModel.adelicDeg (FiltrationCone.toAdelicModel X) s 0 localAt(k) A / (Nat.factorial k:ℝ)))
local notation "P(" x "," t ")" =>
  degreeSupport (Set.ofPred (fun A => IsDefinableFrom X.steps A)) Γ(x,t)
local notation "D₀" => (Set.ofPred (fun A => IsDefinableFrom X.steps A))
local notation "q₀" => (fun k : ℕ => (Nat.factorial k : ℝ≥0))
variable {t : ℝ} {Λ : ℝ≥0}

local notation "E(" x "," t ")" => Degree.witnesses D₀ Γ(x,t)
local notation "L(" x "," t "," y ")" => (⟪y,x⟫ + t*T₀ y)

theorem adelic_exact (hT : IsLocalSum Λ T₀) (x : X) (ht : 0 < t) :
    ∃ p ∈ P(x,t), (∃ a : ℝ, At q₀ p a ∧
        ‖x‖^2 - ‖p‖^2 = dist p x ^ 2 + 2*t*(a - T₀ p)) ∧
      (∀ (y : X) (a : ℝ), At q₀ y a → L(x,t,y) - t*a ≤ ⟪p,y⟫) ∧
      ∀ b : ℝ, FlagBound D₀ Γ(x,t) b → ‖p‖^2 ≤ b := by
  have bound (y : X) (c : ℝ) (h : (y,c) ∈ closure E(x,t)) : -c ≤ (‖x‖+t*Λ)*‖y‖ := by
    have le := nonneg NNReal.factorial_pos large_factorial ((adelic_epigraph s u x ht y c).mp h)
    rw [le_div_iff₀ ht,zero_mul] at le
    have z : T₀ 0 = 0 := by simpa using hT.map_smul 0 0
    have lip := hT.lipschitzWith.le_add_mul y 0
    rw [z,zero_add,← CatZeroCone.norm_def] at lip
    linarith only [le,mul_le_mul_of_nonneg_left lip ht.le,inner_le_norm_mul_norm y x]
  have zero (k : ℕ) : Γ(x,t) k ⊥ = 0 := by simp [inner_indicator_bot]
  obtain ⟨p,mem,hit,all,sharp⟩ := Degree.gradient_of_linear (D := D₀)
    ValuedModule.IsDefinableFrom.top ValuedModule.IsDefinableFrom.bot
    (fun _ ha _ hb => ValuedModule.IsDefinableFrom.inf ha hb)
    (fun _ ha _ hb => ValuedModule.IsDefinableFrom.sup ha hb)
    ((base_exchange s u).tilt x ht) zero bound
  have high (y : X) (a : ℝ) (h : At q₀ y a) : L(x,t,y) - t*a ≤ ⟪p,y⟫ := by
    have ok : (y,t*a-L(x,t,y)) ∈ closure E(x,t) := by
      rw [adelic_epigraph s u x ht,sub_add_cancel,mul_div_cancel_left₀ _ ht.ne']
      exact h
    simpa only [neg_sub] using all y _ ok
  refine ⟨p,mem,⟨_,(adelic_epigraph s u x ht p _).mp hit,?_⟩,high,sharp⟩
  rw [dist_sq_eq]
  field_simp
  ring

theorem rank_bound_iff_support (hT : IsLocalSum Λ T₀) (x : X) (ht : 0 < t) :
    RankBound D₀ Γ(x,t) b ↔ ∃ p ∈ P(x,t), ‖p‖^2 ≤ b := by
  obtain ⟨p,mem,_,_,sharp⟩ := adelic_exact s u hT x ht
  have bot (k : ℕ) : Γ(x,t) k ⊥ = 0 := by simp [inner_indicator_bot]
  exact ⟨fun h => ⟨p,mem,sharp _ (h.nested bot)⟩,
    fun ⟨_,h,le⟩ => rank_bound_of_member h le⟩

theorem height_from_ranks [hT : IsLocalSum Λ T₀] (x : X) (a : ℝ) :
    a ≤ lipschitzHeight Λ x T₀ ↔
      ∀ t : ℝ, 0 < t → RankBound D₀ Γ(x,t) (‖x‖^2 + (t*Λ)^2 - 2*t*a) := by
  constructor
  · intro le t ht
    obtain ⟨p,mem,⟨b,hp,eq⟩,_,_⟩ := adelic_exact s u hT x ht
    have h := le.trans (closed_envelope (T := T₀) (Λ := Λ) x hp)
    apply rank_bound_of_member mem
    linarith only [eq,two_mul_le_add_sq (t*(Λ:ℝ)) (dist p x),
      mul_le_mul_of_nonneg_left h ht.le]
  intro ball
  apply le_ciInf
  rintro ⟨⟨y,b⟩,mem⟩
  have h : At q₀ y b := (factorial ..).mpr (height_iff_closure.mpr (subset_closure mem))
  change a ≤ b - T₀ y + Λ * dist y x
  rw [← sub_le_iff_le_add']
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq (NNReal.coe_nonneg Λ) dist_nonneg fun r => ?_
  obtain eq | pos := eq_zero_or_pos r
  · simp [eq]
  have ht := NNReal.coe_pos.mpr pos
  obtain ⟨p,_,_,high,sharp⟩ := adelic_exact s u hT x ht
  have zero (k : ℕ) : Γ(x,(r:ℝ)) k ⊥ = 0 := by simp [inner_indicator_bot]
  have small := sharp _ ((ball r ht).nested zero)
  have bound := high _ _ h
  rw [dist_sq_eq]
  linarith only [small,bound,dist_sq_eq p y,sq_nonneg (dist p y)]

end HeightGeometry.Rate
