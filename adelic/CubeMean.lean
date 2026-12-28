import MeanScale
import BinaryWidth

/-!
# Fluctuation of the support function of the cube

The mean absolute value of n independent binary coordinates
has variance (log 2 minus the square of the mean) divided by n.
-/

noncomputable section
open NumberField MeasureTheory ProbabilityTheory Discrete Gaussian Filter Topology
open scoped NNReal
namespace HeightGeometry.Cuts
open Tower
local notation "Sites" => (Site → ℝ)
local notation "law₀" => SiteLaw.law
local notation "bit(" i ")" => ((2,(i:ℕ)) : Site)
local notation "q₀" => (SiteLaw.weight bit(0))
local notation "γ₀" => (gaussianReal 0 q₀)
local notation "m₀" => (∫ z : ℝ, |z| ∂γ₀)
local notation "X(" i ")" => (fun ω : Sites => |ω bit(i)|)
local notation "a₀(" n "," ω ")" => ((n:ℝ)⁻¹ * ∑ i : Fin n, |ω bit(Fin.val i)|)
local notation "a₁(" n ")" => (fun ω : Sites => a₀(n,ω))
local notation "err(" n ")" => (Real.sqrt (((q₀:ℝ)-m₀^2)/(n:ℝ)))

theorem binary_abs : MemLp (fun z : ℝ => |z|) 2 γ₀ ∧ 0 < m₀ := by
  have i : MemLp id 2 γ₀ := by simpa using memLp_id_gaussianReal (μ := 0) (v := q₀) 2
  have j : MemLp (fun z : ℝ => |z|) 2 γ₀ := i.abs
  have l : 0 < (q₀:ℝ) := by
    change 0 < Real.log (2:ℕ)
    exact Real.log_pos (by norm_num)
  refine ⟨j,lt_of_le_of_ne (integral_nonneg (fun z => abs_nonneg z)) (fun h => ?_)⟩
  have e := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z => abs_nonneg z)
    (j.integrable (by norm_num))).mp h.symm
  have s : (fun z : ℝ => z^2) =ᵐ[γ₀] 0 := by
    filter_upwards [e] with z hz
    simp [show z = 0 from abs_eq_zero.mp hz]
  have b := (Frame.gaussian_square (q := q₀)).2
  simp only [integral_congr_ae s,Pi.zero_apply,integral_zero] at b
  exact l.ne b

theorem abs_coord (i : ℕ) : IdentDistrib X(i) (fun z : ℝ => |z|) law₀ γ₀ :=
  (Frame.coord_law (a := fun k : ℕ => bit(k)) (q := q₀) (fun _ => rfl) i).comp
    (show Measurable (fun z : ℝ => |z|) by fun_prop)

variable (n : ℕ) (hn : 0 < n)
include hn in
theorem cube_mean :
    MemLp a₁(n) 2 law₀ ∧ (∫ ω, a₀(n,ω) ∂law₀) = m₀ ∧
      Var[a₁(n); law₀] = ((q₀:ℝ)-m₀^2)/(n:ℝ) := by
  have b (i : Fin n) (_ : i ∈ Finset.univ) : MemLp X(i.val) 2 law₀ :=
    (abs_coord i.val).memLp_iff.mpr binary_abs.1
  have c := (memLp_finsetSum Finset.univ b).const_mul (n:ℝ)⁻¹
  have h : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨c,?_,?_⟩
  · rw [integral_const_mul,integral_finsetSum _ (fun i u => (b i u).integrable (by norm_num))]
    simp only [(abs_coord _).integral_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,inv_mul_cancel_left₀ h]
  have s : iIndepFun (fun (i : Site) (ω : Sites) => ω i) law₀ :=
    iIndepFun_infinitePi (P := fun i => gaussianReal 0 (SiteLaw.weight i))
      (X := fun _ => id) fun _ => measurable_id
  have e : iIndepFun (fun i : Fin n => X(i.val)) law₀ :=
    (s.precomp (show Function.Injective (fun i : Fin n => bit(i.val)) from
      fun _ _ h => Fin.ext (Prod.mk.inj h).2)).comp (fun _ z => |z|) (fun _ => measurable_id.abs)
  have u : a₁(n) = fun ω : Sites => (n:ℝ)⁻¹ * (∑ i : Fin n, X(i.val)) ω := by
    simp only [Finset.sum_apply]
  have v : Var[(fun z : ℝ => |z|);γ₀] = (q₀:ℝ)-m₀^2 := by
    rw [variance_eq_sub binary_abs.1]
    simp only [Pi.pow_apply,sq_abs,(Frame.gaussian_square (q := q₀)).2]
  rw [u,variance_const_mul,IndepFun.variance_sum b (fun _ _ _ _ ne => e.indepFun ne)]
  simp only [(abs_coord _).variance_eq,v,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

include hn in
theorem cube_error : (∫ ω, |a₀(n,ω)-m₀| ∂law₀) ≤ err(n) := by
  obtain ⟨i,e,f⟩ := cube_mean n hn
  have j := (i.sub (memLp_const (μ := law₀) m₀)).abs
  have k := variance_nonneg |a₁(n) - fun _ => m₀| law₀
  rw [variance_eq_sub j] at k
  rw [variance_eq_integral i.aemeasurable,e] at f
  simp only [Pi.pow_apply,Pi.abs_apply,Pi.sub_apply,sq_abs] at k
  exact Real.le_sqrt_of_sq_le ((sub_nonneg.mp k).trans_eq f)

end HeightGeometry.Cuts
