import BoundedPairing

/-!
# How order and the mean determine the projection

Two flags have the same projection exactly when the means of
their meet and join agree. A pairing with increasing differences
cannot distinguish them against any bounded probe, provided it
reads only the mean against a constant probe.
-/

noncomputable section
open RealFiltration MetricLattice CatZeroCone CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {L : Type*} [CompleteMetricLattice L]
local notation "V" => Ultrapower (RealFiltration L)
local notation "C(" a ")" => ofConst (hyperfilter ℕ) (RealFiltration.const (L := L) a)

theorem boundedPart_ofConst (a : RealFiltration L) :
    boundedPart (ofConst (hyperfilter ℕ) a) = ofConst (hyperfilter ℕ) a := by
  apply (boundedPart_eq_iff _).mpr
  refine ((isConeEmbedding_ofConst (𝒰 := hyperfilter ℕ)).isometry.continuous
    |>.continuousAt |>.tendsto |>.comp a.tendsto_truncate).congr fun k => ?_
  exact ((Represents.const (𝒰 := hyperfilter ℕ) a).truncate k).ofFamily_eq

theorem inner_constant (x : V) (c : ℝ) : ⟪C(c),x⟫ = c * x.mean := by
  rw [CatZeroCone.inner_comm]
  exact tendsto_nhds_unique (x.represents_out.tendsto_inner (.const _))
    ((x.represents_out.tendsto_mean.const_mul c).congr fun _ => (inner_const_right _ _).symm)

theorem mean_boundedPart (x : V) : (boundedPart x).mean = x.mean := by
  simpa only [inner_constant,one_mul] using
    (boundedPart_pairing x C(1) (boundedPart_ofConst _)).symm

private theorem cut_inf (x y : V) (R : ℝ≥0) :
    (x ⊓ y).truncate R = x.truncate R ⊓ y.truncate R := by
  refine ((x.represents_out.inf y.represents_out).truncate R).unique
    ((x.represents_out.truncate R).inf (y.represents_out.truncate R))
    fun _ => RealFiltration.ext fun a => ?_
  simp only [step_truncate,step_inf]
  split_ifs <;> simp

private theorem cut_sup (x y : V) (R : ℝ≥0) :
    (x ⊔ y).truncate R = x.truncate R ⊔ y.truncate R := by
  refine ((x.represents_out.sup y.represents_out).truncate R).unique
    ((x.represents_out.truncate R).sup (y.represents_out.truncate R))
    fun _ => RealFiltration.ext fun a => ?_
  simp only [step_truncate,step_sup]
  split_ifs <;> simp

theorem boundedPart_inf (x y : V) :
    boundedPart (x ⊓ y) = boundedPart x ⊓ boundedPart y :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_boundedPart _)
    (Tendsto.inf_nhds (tendsto_boundedPart x) (tendsto_boundedPart y))
    (Eventually.of_forall fun _ => cut_inf ..)

theorem boundedPart_sup (x y : V) :
    boundedPart (x ⊔ y) = boundedPart x ⊔ boundedPart y :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_boundedPart _)
    (Tendsto.sup_nhds (tendsto_boundedPart x) (tendsto_boundedPart y))
    (Eventually.of_forall fun _ => cut_sup ..)

/-- The two order bounds on a truncated probe have identical
pairing differences when the two inputs have the same mean. -/
theorem equal_mean_probe (P : V → V → ℝ) (cont : ∀ x, Continuous (P · x))
    (inc : ∀ {x y : V}, x ≤ y → Monotone (fun z => P z y - P z x))
    (cost : ∀ c : ℝ, ∀ x y : V, x.mean = y.mean → P C(c) x = P C(c) y)
    {x y z : V} (le : x ≤ y) (mean : x.mean = y.mean) (fix : boundedPart z = z) :
    P z x = P z y := by
  have lim := (boundedPart_eq_iff z).mp fix
  refine tendsto_nhds_unique_of_eventuallyEq (((cont x).tendsto _).comp lim)
    (((cont y).tendsto _).comp lim) (Eventually.of_forall fun n => ?_)
  have low : C(-(n:ℝ)) ≤ z.truncate n :=
    (Represents.const _).le (z.represents_out.truncate n)
      fun i => by simpa using ((z.out i).isBounded_truncate n).1
  have high : z.truncate n ≤ C((n:ℝ)) :=
    (z.represents_out.truncate n).le (.const _)
      fun i => by simpa using ((z.out i).isBounded_truncate n).2
  have a := inc le low
  have b := inc le high
  dsimp only at a b
  rw [cost _ _ _ mean,sub_self] at a b
  exact (sub_eq_zero.mp (b.antisymm a)).symm

/-- Equal projections suffice in place of comparability. -/
theorem boundedPart_probe (P : V → V → ℝ) (cont : ∀ x, Continuous (P · x))
    (inc : ∀ {x y : V}, x ≤ y → Monotone (fun z => P z y - P z x))
    (cost : ∀ c : ℝ, ∀ x y : V, x.mean = y.mean → P C(c) x = P C(c) y)
    {x y z : V} (eq : boundedPart x = boundedPart y) (fix : boundedPart z = z) :
    P z x = P z y := by
  have h : boundedPart (x ⊓ y) = boundedPart x := by rw [boundedPart_inf,eq,inf_idem]
  have a : (x ⊓ y).mean = x.mean := by rw [← mean_boundedPart (x ⊓ y),h,mean_boundedPart]
  have b : (x ⊓ y).mean = y.mean := by rw [← mean_boundedPart (x ⊓ y),h,eq,mean_boundedPart]
  exact (equal_mean_probe P cont inc cost inf_le_left a fix).symm.trans
    (equal_mean_probe P cont inc cost inf_le_right b fix)

theorem ordered_mean {x y : V} (le : x ≤ y) (mean : x.mean = y.mean) :
    boundedPart x = boundedPart y := by
  have eq (z : V) (fix : boundedPart z = z) : ⟪z,boundedPart x⟫ = ⟪z,boundedPart y⟫ := by
    rw [← boundedPart_pairing x z fix,← boundedPart_pairing y z fix]
    exact equal_mean_probe (fun a b => ⟪a,b⟫) (fun _ => by fun_prop)
      (fun h => monotone_inner_sub h)
      (fun _ _ _ h => by rw [inner_constant,inner_constant,h]) le mean fix
  have a := eq _ (boundedPart_fixed x)
  have b := eq _ (boundedPart_fixed y)
  rw [inner_self] at a
  rw [inner_self,CatZeroCone.inner_comm] at b
  apply dist_eq_zero.mp
  nlinarith only [a,b,dist_sq_eq (boundedPart x) (boundedPart y)]

/-- This scalar criterion requires no convergence of the original
truncations to the original flags. -/
theorem boundedPart_eq_iff_mean (x y : V) :
    boundedPart x = boundedPart y ↔ (x ⊔ y).mean = (x ⊓ y).mean := by
  constructor
  · intro h
    rw [← mean_boundedPart (x ⊔ y),← mean_boundedPart (x ⊓ y),
      boundedPart_sup,boundedPart_inf,h,sup_idem,inf_idem]
  intro h
  have e := ordered_mean (show x ⊓ y ≤ x ⊔ y by order) h.symm
  rw [boundedPart_inf,boundedPart_sup] at e
  order

end JetGeometry
