import DegreeSupport
import AdelicStage

/-!
# Arithmetic height from the same support set

The degree at a stage is the adelic degree of a single subspace,
multiplied by the parameter and augmented by its pairing with the
input. The point of least norm minimizes a quadratic perturbation
of height. The norms alone determine the Lipschitz envelope.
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
local notation "allX" => (ofConst U (indicator (⊤ : X.M.Sub Unit)) : X)
local notation "q₀" => (fun k : ℕ => (Nat.factorial k : ℝ≥0))
variable {t : ℝ} {Λ : ℝ≥0}

theorem adelic_mass (x : X) (t : ℝ) :
    Tendsto (fun k => Γ(x,t) k ⊤) U (𝓝 (⟪allX,x⟫ + t*T₀ allX)) := by
  have h := stage_local_limit s u (fun _ => ⊤)
  have lb := tendsto_factorial_hyperfilter.const_div_atTop (X.boxDeg 0 (⊤ : X.M.Sub Unit))
  have lim := ((Represents.const (indicator (⊤ : X.M.Sub Unit))).tendsto_inner x.represents_out).add
    ((lb.add h).const_mul t)
  simpa only [AdelicModel.adelicDeg,add_div,zero_add] using! lim

theorem adelic_member (x p : X) (ht : 0 < t) :
    p ∈ P(x,t) ↔
      ⟪allX,x⟫ + t*T₀ allX = ⟪allX,p⟫ ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in U, ∀ A : X.M.Sub Unit, IsDefinableFrom X.steps A →
      (⟪indicator A,x.out k⟫ - ⟪indicator A,p.out k⟫)/t +
        X.adelicDeg s 0 localAt(k) A / k.factorial ≤ ε) := by
  have top : ⟪allX,p⟫ = p.mean := by rw [Layers.full_indicator,CatZeroCone.inner_comm]; rfl
  constructor
  · rintro ⟨limit,all⟩
    refine ⟨(tendsto_nhds_unique (adelic_mass s u x t) limit).trans top.symm,fun ε pos => ?_⟩
    filter_upwards [all (ε*t) (mul_pos pos ht)] with k hk
    intro A ok
    rw [← le_sub_iff_add_le,div_le_iff₀ ht]
    exact (by linarith only [hk A ok])
  rintro ⟨h,all⟩
  refine ⟨?_,fun ε pos => ?_⟩
  · rw [← top,← h]
    exact adelic_mass s u x t
  filter_upwards [all (ε/t) (div_pos pos ht)] with k hk
  intro A ok
  have h := hk A ok
  rw [← le_sub_iff_add_le,div_le_iff₀ ht,sub_mul,div_mul_cancel₀ _ ht.ne'] at h
  linarith only [h]

theorem adelic_support (x p : X) (ht : 0 < t) (hT : IsLocalSum Λ T₀) :
    p ∈ P(x,t) ↔ ∀ (y : X) (b : ℝ), At q₀ y b →
      ⟪y,x⟫ + t*T₀ y - t*b ≤ ⟪y,p⟫ := by
  rw [adelic_member s u x p ht,← uniform_adelic s u x p ht]
  constructor
  · exact fun h => (arithmetic_support hT x ht p h.1).mpr h.2
  intro all
  have eq := gradient_mass hT x p all
  exact ⟨eq,(arithmetic_support hT x ht p eq).mp all⟩

theorem adelic_minimum (x : X) (ht : 0 < t) (hT : IsLocalSum Λ T₀) :
    ∃ p ∈ P(x,t), (∀ z ∈ P(x,t), ‖p‖^2 + dist p z ^ 2 ≤ ‖z‖^2) ∧
      ∃ a : ℝ, At q₀ p a ∧
        ‖x‖^2 - ‖p‖^2 = dist p x ^ 2 + 2*t*(a - T₀ p) := by
  obtain ⟨p,c,hp,hit,all⟩ := arithmetic_gradient hT x ht
  refine ⟨p,(adelic_support s u x p ht hT).mpr all,fun z hz => ?_,c,hp,?_⟩
  · exact height_minimum (T := fun y => ⟪y,x⟫ + t*T₀ y) hp hit
      ((adelic_support s u x z ht hT).mp hz)
  rw [dist_sq_eq]
  linarith only [hit]

theorem height_from_support [hT : IsLocalSum Λ T₀] (x : X) (a : ℝ) :
    a ≤ lipschitzHeight Λ x T₀ ↔
      ∀ t : ℝ, 0 < t → ∃ p ∈ P(x,t), ‖p‖^2 ≤ ‖x‖^2 + (t*Λ)^2 - 2*t*a := by
  rw [envelope_norm]
  refine forall_congr' fun t => forall_congr' fun ht => exists_congr fun p => ?_
  rw [adelic_member s u x p ht,← uniform_adelic s u x p ht,and_assoc]

end HeightGeometry.Rate
