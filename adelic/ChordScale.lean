import UnitChords

/-!
# Equality tests determine the unit of length up to one factor

A map preserves each equality between the norm of a sum
of two points and the norm of one point. The doubling law
and the triangle inequality give homogeneity on integers.
A bound from unit chords then gives homogeneity on the
whole ray. No continuity hypothesis on the map is needed.
-/

noncomputable section
open CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

private theorem linear_on_ray (g : ℝ≥0 → ℝ) (pos : 0 ≤ g 1)
    (add : ∀ a b, g (a+b) ≤ g a + g b) (twice : ∀ a, g (a+a) = g a + g a)
    (bounded : ∀ a ≤ 1, g a ≤ 2*g 1) (a : ℝ≥0) :
    g a = (a:ℝ) * g 1 := by
  have zero : g 0 = 0 := by
    have h := twice 0
    rw [add_zero] at h
    linarith only [h]
  have mul (x : ℝ≥0) (n : ℕ) : g (n*x) = (n:ℝ) * g x := by
    have succ (m : ℕ) : g ((m:ℝ≥0)*x+x) = g (m*x) + g x := by
      induction m with
      | zero => simp [zero]
      | succ m ih =>
        rw [Nat.cast_succ,add_mul,one_mul]
        have low := add (m*x) (m*x+x+x)
        rw [show (m:ℝ≥0)*x+(m*x+x+x) = (m*x+x)+(m*x+x) by ring,twice] at low
        linarith only [low,ih,add (m*x+x) x]
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,succ,ih,Nat.cast_succ]
      ring
  have nat (n : ℕ) : g n = (n:ℝ) * g 1 := by simpa using mul 1 n
  have error (x : ℝ≥0) : |g x - (x:ℝ) * g 1| ≤ 2*g 1 := by
    let n := ⌊x⌋₊
    have lo : (n:ℝ≥0) ≤ x := Nat.floor_le zero_le
    have hi : x ≤ (n:ℝ≥0) + 1 := (Nat.lt_floor_add_one x).le
    have lower := (add x ((n:ℝ≥0)+1-x)).trans (add_le_add le_rfl
      (bounded _ (tsub_le_iff_right.mpr (by rw [add_comm 1]; gcongr))))
    have upper := (add n (x-n)).trans (add_le_add le_rfl
      (bounded _ (tsub_le_iff_right.mpr (by rwa [add_comm 1]))))
    rw [add_tsub_cancel_of_le hi,← Nat.cast_succ,nat,Nat.cast_succ] at lower
    rw [add_tsub_cancel_of_le lo,nat] at upper
    have l : (n:ℝ) ≤ x := by exact_mod_cast lo
    have h : (x:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hi
    exact abs_le.mpr ⟨by linarith only [lower,mul_le_mul_of_nonneg_right h pos],
      by linarith only [upper,mul_le_mul_of_nonneg_right l pos]⟩
  by_contra ne
  obtain ⟨n,large⟩ := exists_nat_gt (2*g 1 / |g a - (a:ℝ)*g 1|)
  have h := error (n*a)
  rw [mul,NNReal.coe_mul,NNReal.coe_natCast,mul_assoc,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact h.not_gt ((div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mp large)

/-- A unit sphere on which all chord sums up to length two
occur prevents any change of the radial parameter except a
common factor. -/
theorem chord_scale {X Y : Type*} [CatZeroCone X] [CatZeroCone Y]
    {f : X → Y} (same : ∀ x y z : X, ‖x ∔ y‖ = ‖z‖ → ‖f x ∔ f y‖ = ‖f z‖)
    (chords : ∀ r : ℝ, r ∈ Set.Icc (0:ℝ) 2 → ∃ x y : X, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x ∔ y‖ = r)
    (u : X) (unit : ‖u‖ = 1) (x : X) : ‖f x‖ = ‖x‖ * ‖f u‖ := by
  have twice (y : Y) : ‖y ∔ y‖ = ‖y‖ + ‖y‖ := by
    simpa [CatZeroCone.norm_smul,add_mul] using
      congrArg (‖·‖) (smul_coneAdd_smul 1 1 y)
  have zero : f 0 = 0 := by
    have h := same 0 0 0 (by rw [coneAdd_zero])
    rw [twice] at h
    apply dist_eq_zero.mp
    rw [← CatZeroCone.norm_def]
    linarith only [h]
  have one (a b : X) (eq : ‖a‖ = ‖b‖) : ‖f a‖ = ‖f b‖ := by
    have h := same a 0 b (by rwa [coneAdd_zero])
    rwa [zero,coneAdd_zero] at h
  let g := fun a : ℝ≥0 => ‖f (a • u)‖
  have gu : g 1 = ‖f u‖ := by simp [g]
  have plus (a b : ℝ≥0) : g (a+b) = ‖f (a • u) ∔ f (b • u)‖ :=
    (same _ _ _ (by rw [smul_coneAdd_smul])).symm
  let c : ℝ≥0 := ⟨‖x‖,CatZeroCone.norm_nonneg _⟩
  have eq : ‖f x‖ = g c := one x (c • u) (by rw [CatZeroCone.norm_smul,unit,mul_one]; rfl)
  rw [eq,← gu]
  apply linear_on_ray g (by rw [gu]; exact CatZeroCone.norm_nonneg _)
    (fun a b => (plus a b).trans_le (norm_coneAdd_le ..))
    (fun a => (plus a a).trans (twice _)) _ c
  intro a ha
  obtain ⟨v,w,hv,hw,len⟩ := chords a ⟨a.coe_nonneg,
    (NNReal.coe_le_one.mpr ha).trans (by norm_num)⟩
  have upper := norm_coneAdd_le (f v) (f w)
  rw [same v w (a • u) (by rw [len,CatZeroCone.norm_smul,unit,mul_one]),
    one v u (hv.trans unit.symm),one w u (hw.trans unit.symm),← two_mul,← gu] at upper
  exact upper

end JetGeometry
