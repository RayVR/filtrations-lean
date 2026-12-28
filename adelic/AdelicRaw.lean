import DegreeBounds
import AdelicStage

/-!
# The arithmetic degree before passage to the limit

The closed epigraph records the entire height after the change
of lattices, including the domain of finite height.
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

theorem score_at_flag (x : X) (t : ℝ) (k : ℕ) {v : X.M.Filtration}
    (fin : v.IsFinite) :
    lovasz (Γ(x,t) k) v = ⟪v,x.out k⟫ +
      t * ((X.lattices.pair s v localAt(k) - X.height v) / (k.factorial:ℝ)) := by
  rw [X.pair_sub_height fin,inner_eq_lovasz]
  simp only [div_eq_inv_mul]
  rw [← lovasz_const_mul,← lovasz_const_mul,← fin.lovasz_add]
  rfl

private theorem local_limit (x : X) (t : ℝ) (rep : Represents w y) :
    Tendsto (fun k : ℕ => ⟪w k,x.out k⟫ +
      t * (X.lattices.pair s (w k) localAt(k) / k.factorial)) U (𝓝 L(x,t,y)) := by
  refine (rep.tendsto_inner x.represents_out).add (Tendsto.const_mul _ ?_)
  simp only [test,GlobalLattices.pair,RankModule.Filtration.pow_unit,sum_div,mul_div_assoc]
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  simpa only [NNReal.coe_natCast] using!
    (X.lattices i).pairing.tendsto_atScales NNReal.factorial_pos rep (u i).represents_out

theorem height_of_test (x : X) (ht : 0 < t) (mem : (y,b) ∈ E(x,t)) :
    At q₀ y ((b+L(x,t,y))/t) := by
  obtain ⟨w,rep,hw,low⟩ := mem
  obtain ⟨R,_,bd⟩ := hw.bound
  let v k := (Nat.factorial k:ℝ≥0) • w k
  have rep' : Represents (fun k => (k.factorial:ℝ≥0)⁻¹ • v k) y := by
    simpa only [v,inv_smul_smul₀ (by positivity : (↑(Nat.factorial _) : ℝ≥0) ≠ 0)] using! rep
  apply of_larger
  intro a gt
  have gap : 0 < t*a-(b+L(x,t,y)) := by
    linarith only [(div_lt_iff₀ ht).mp gt]
  let δ := (t*a-(b+L(x,t,y)))/2
  have hd : 0 < δ := half_pos gap
  refine of_mem (of_real (r := R) rep' (fun k => (hw.finite k).smul _)
    (fun k => by simpa using (bd k).smul (k.factorial:ℝ≥0))
    (fun k => (hw.steps k).smul .top .bot _) ?_)
  filter_upwards [low δ hd,(local_limit s u x t rep).eventually_le_const
    (lt_add_of_pos_right _ hd)] with k hk high
  rw [score_at_flag s u x t k (hw.finite k),sub_div] at hk
  have scale : cost X q₀ v k = X.height (w k) / k.factorial := by
    unfold cost v
    rw [X.height_smul,NNReal.coe_natCast]
    field_simp
  rw [scale]
  apply le_of_mul_le_mul_left _ ht
  unfold δ at *
  linarith only [hk,high]

theorem test_of_height (x : X) (ht : 0 < t) (mem : (y,a) ∈ witnesses X q₀) :
    (y,t*a-L(x,t,y)) ∈ E(x,t) := by
  obtain ⟨N,v,hv,low⟩ := mem
  let w k := (Nat.factorial k:ℝ≥0)⁻¹ • v k
  have hw : Degree.Test D₀ w :=
    ⟨⟨N,by positivity,fun k =>
      ((hv.hasIntegerJumps k).isBounded.smul _).mono (by simp [NeZero.ne])⟩,
      fun k => (hv.hasIntegerJumps k).isFinite.smul _,
      fun k => (hv.stepsIn k).smul .top .bot _⟩
  have rep : Represents w y := hv.represents
  refine ⟨w,rep,hw,fun ε pos => ?_⟩
  filter_upwards [low,(local_limit s u x t rep).eventually_const_le
    (sub_lt_self _ pos)] with k hk near
  change cost X q₀ v k ≤ a at hk
  have scale : X.height (w k) / k.factorial = cost X q₀ v k := by
    unfold cost w
    rw [X.height_smul,NNReal.coe_inv,NNReal.coe_natCast]
    ring
  rw [score_at_flag s u x t k (hw.finite k),sub_div,scale]
  linarith only [mul_le_mul_of_nonneg_left hk ht.le,near]

theorem adelic_epigraph (x : X) (ht : 0 < t) (y : X) (b : ℝ) :
    (y,b) ∈ closure E(x,t) ↔ At q₀ y ((b+L(x,t,y))/t) := by
  have inn : Continuous (fun z : X × ℝ => ⟪z.1,x⟫) := by fun_prop
  have ct := inn.add (((continuous_test NNReal.factorial_pos s u).comp continuous_fst).const_mul t)
  let f (z : X × ℝ) := (z.1,(z.2+L(x,t,z.1))/t)
  let j (z : X × ℝ) := (z.1,t*z.2-L(x,t,z.1))
  have cf : Continuous f := continuous_fst.prodMk ((continuous_snd.add ct).div_const _)
  have cj : Continuous j := continuous_fst.prodMk ((continuous_snd.const_mul t).sub ct)
  have first : Set.MapsTo f E(x,t) (closure (witnesses X q₀)) :=
    fun _ h => height_of_test s u x ht h
  have second : Set.MapsTo j (witnesses X q₀) E(x,t) := fun _ h => test_of_height s u x ht h
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have hx := first.closure cf h
    rw [closure_closure] at hx
    exact hx
  have back := second.closure cj h
  simpa only [j,mul_div_cancel₀ _ ht.ne',add_sub_cancel_right] using back

end HeightGeometry.Rate
