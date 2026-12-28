import SplitFlagPrice

/-!
# A lower bound for the closed set of height bounds

The estimate for a finite flag passes to every sequence
that represents a height witness. Continuity then gives
the same bound on the closure. The estimate also works
when the logarithms grow faster than the height scale.
-/

noncomputable section
open NumberField ValuedModule RankModule MetricLattice RealFiltration CatZeroCone
  CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {A C D : X.M.Sub Unit}
variable (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D) (h : IsCompl A D) (g : IsCompl A C)

variable (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
local notation "f" => (splitEquiv h (fun k => (n k : F))
  (fun k => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn k))))
local notation "z₀" => (ofConst (hyperfilter ℕ) (indicator C) : X)
local notation "u" => (ofConst (hyperfilter ℕ) (indicator (C ⊓ D)) : X)
local notation "v" => (ofConst (hyperfilter ℕ) (indicator (C ⊔ D)) : X)

private theorem divide_price {a b m E R w t p : ℝ} (pos : 0 < m) (rate : a*m ≤ t)
    (cost : p/m^2 ≤ b) (bound : t*w ≤ p + E*(m*R)) (hw : 0 ≤ m⁻¹*w) :
    a * (m⁻¹*w) ≤ b + (E*R)/m := by
  have h : 0 ≤ w := nonneg_of_mul_nonneg_right hw (inv_pos.mpr pos)
  have le := (div_le_iff₀ (by positivity : 0 < m^2)).mp cost
  field_simp
  apply le_of_mul_le_mul_left _ pos
  linarith only [mul_le_mul_of_nonneg_right rate h,bound,le]

include ha hc hd h g in
theorem split_height_lower {a : ℝ} (a0 : 0 ≤ a)
    (rate : ∀ᶠ k in hyperfilter ℕ, a * k.factorial ≤ Real.log (n k))
    {y : X} {b : ℝ} (hy : HeightLE y b) :
    a * (2 * ⟪f z₀,y⟫ - ⟪u,y⟫ - ⟪v,y⟫) ≤ b := by
  let L (x : X) := 2 * ⟪f z₀,x⟫ - ⟪u,x⟫ - ⟪v,x⟫
  obtain ⟨E,price⟩ := split_flag_price ha hc hd h g
  have goal : (y,b) ∈ {w : X × ℝ | a * L w.1 ≤ w.2} := by
    refine closure_minimal ?_ (isClosed_le (by unfold L; fun_prop) continuous_snd)
      (HeightGeometry.height_iff_closure.mp hy)
    rintro ⟨x,d⟩ mem
    change a * L x ≤ d
    have pos : 0 ≤ d := by
      have hx : HeightLE x d := HeightGeometry.height_iff_closure.mpr (subset_closure mem)
      simpa using (lipschitzHeight_nonneg (x := x)).trans (hx 0)
    obtain ⟨R,w,hw,cost⟩ := mem
    let Y := fun k => (splitScale h (n k : F) (Nat.cast_ne_zero.mpr (hn k).ne')).app C
    have rep : Represents (fun k => indicator (Y k)) (f z₀) :=
      splitEquiv_indicator h _ _ C
    let yk := fun k => (k.factorial : ℝ≥0)⁻¹ • w k
    let valK := fun k => 2 * ⟪indicator (Y k),yk k⟫ -
      ⟪indicator (C ⊓ D),yk k⟫ - ⟪indicator (C ⊔ D),yk k⟫
    have lim : Tendsto valK (hyperfilter ℕ) (𝓝 (L x)) :=
      (((rep.tendsto_inner hw.represents).const_mul (2:ℝ)).sub
        ((Represents.const (indicator (C ⊓ D))).tendsto_inner hw.represents)).sub
          ((Represents.const (indicator (C ⊔ D))).tendsto_inner hw.represents)
    by_cases zero : L x ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos a0 zero).trans pos
    have err := tendsto_factorial_hyperfilter.const_div_atTop (E*R)
    refine (le_of_tendsto_of_tendsto (lim.const_mul a) (err.const_add d) ?_).trans_eq
      (add_zero d)
    filter_upwards [rate,cost,lim.eventually_const_lt (lt_of_not_ge zero)] with k hr low positive
    have stage := price (n k) (hn k) (w k) _ (hw.hasIntegerJumps k) (hw.stepsIn k)
    rw [Nat.cast_mul] at stage
    have value : valK k = (k.factorial : ℝ)⁻¹ * (2 * ⟪indicator (Y k),w k⟫ -
        ⟪indicator (C ⊓ D),w k⟫ - ⟪indicator (C ⊔ D),w k⟫) := by
      simp only [valK,yk,CatZeroCone.inner_smul_right,NNReal.coe_inv,NNReal.coe_natCast]
      ring
    rw [value] at positive ⊢
    exact divide_price (by positivity) hr low stage positive.le
  exact goal

include h in
theorem split_score :
    2 * ⟪f z₀,f z₀⟫ - ⟪u,f z₀⟫ - ⟪v,f z₀⟫ = dim C - dim (C ⊓ D) := by
  have rep := splitEquiv_indicator h (fun k => (n k : F))
    (fun k => Nat.cast_ne_zero.mpr (hn k).ne') C
  have lim := (((rep.tendsto_inner rep).const_mul (2:ℝ)).sub
    ((Represents.const (indicator (C ⊓ D))).tendsto_inner rep)).sub
      ((Represents.const (indicator (C ⊔ D))).tendsto_inner rep)
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr fun k => ?_)
  obtain ⟨l,r⟩ := splitScale_interval (C := C) h
    (show (n k : F) ≠ 0 from Nat.cast_ne_zero.mpr (hn k).ne')
  simp only [inner_indicator_indicator,inf_idem,inf_eq_left.mpr l,inf_eq_right.mpr r,
    Reduction.dim_app]
  ring

end JetGeometry
