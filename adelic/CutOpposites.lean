import CutIntegralRows

/-!
# Realize the two references by a single symmetric sweep

Use the same matrix on both sides. Each appended identity
block has one scalar score. Reversal negates both scores.
At every prime power the higher available reference suffices.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  (p : Matrix I J (𝓞 F)) (q : Matrix I H (𝓞 F)) (d : ℕ+)
  (U : A.M.Sub J) (V : A.M.Sub H)
open AdelicModel Tensor MeasureTheory
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)
local notation "r(" k ")" => (reduction L k)
local notation "δ" => (d:𝓞 F)
local notation "Mark" => (Discrete.PartitionProfile × ℝ)
open Discrete Discrete.PartitionProfile Gaussian
local notation "Vec" => ((Site →₀ ℝ) × ℝ)
variable (x : RealFiltration (A.M.Sub J)) (y : RealFiltration (A.M.Sub H))
  (g : J → LocalPerm) (z : J → Vec)
local notation "in₀(" A "," w ")" => (Windows.input (AdelicModel.toGaussianModel A) w)
variable [DecidableEq I] {a b : ℝ}
local notation "cap(" t "," b ")" =>
  (RealFiltration.step (RealFiltration.const («L» := A.M.Sub I) b) t)

omit [DecidableEq I] in
theorem reference_order (le : a ≤ b) (t : ℝ) : cap(t,a) ≤ cap(t,b) := by
  rw [step_const,step_const]
  split_ifs <;> first | exact le_rfl | exact bot_le | linarith

theorem twice_cut (le : a ≤ b) (t : ℝ) :
    cutValue A ((p.fromCols 1).fromCols 1) ((q.fromCols 1).fromCols 1) d
      ((U.directSum cap(t,a)).directSum cap(t,b))
      ((V.directSum cap((-t),(-a))).directSum cap((-t),(-b))) =
      cutValue A (p.fromCols 1) (q.fromCols 1) d
        (U.directSum cap(t,b)) (V.directSum cap((-t),(-a))) := by
  apply Finset.sum_congr rfl
  intro w hw
  have e : orderAt d w ≠ 0 := by
    intro u
    exact (Finsupp.mem_support_iff.mp hw) (by rw [order_eq,u,Nat.cast_zero])
  let : NeZero (orderAt d w) := ⟨e⟩
  let r := (A.lattices w).reduction (orderAt d w)
  have x₀ : r.app cap(t,a) ≤ r.app cap(t,b) :=
    r.subspaceHom.monotone' (reference_order A le t)
  have y₀ : r.app cap((-t),(-b)) ≤ r.app cap((-t),(-a)) :=
    r.subspaceHom.monotone' (reference_order A (neg_le_neg le) (-t))
  simp only [commonLength,dite_eq_right e,reduced_sum,Sub.map_one,sup_assoc]
  dsimp only [r] at x₀ y₀
  rw [sup_eq_right.mpr x₀,sup_eq_left.mpr y₀]

theorem opposite_reference (le : a ≤ b) :
    ∃ (h : (J ⊕ I) ⊕ I → LocalPerm) (u : (J ⊕ I) ⊕ I → Vec),
      (∀ j, (u j).2 = a ∨ (u j).2 = b ∨ ∃ i, (u j).2 = (z i).2) ∧
      ∀ (B : AdelicModel F) (d : ℕ+),
        arithmeticSweep B ((p.fromCols 1).fromCols 1) d h u =
          modularArea B p p d in₀(B,frames g z) in₀(B,frames g (-z)) a b := by
  let h : (J ⊕ I) ⊕ I → LocalPerm := Sum.elim (Sum.elim g (fun _ => 1)) (fun _ => 1)
  let u : (J ⊕ I) ⊕ I → Vec :=
    Sum.elim (Sum.elim z (fun _ => (0,a))) (fun _ => (0,b))
  have e : frames h u = Windows.twice I (frames g z) a b := by
    funext i
    rcases i with (i|i)|i <;> simp [h,u,frames,Windows.twice,Windows.mark,frame_zero]
  have r : frames h (-u) = Windows.twice I (frames g (-z)) (-a) (-b) := by
    funext i
    rcases i with (i|i)|i <;> simp [h,u,frames,Windows.twice,Windows.mark,frame_zero]
  have all (B : AdelicModel F) (d : ℕ+) :
      arithmeticSweep B ((p.fromCols 1).fromCols 1) d h u =
        modularArea B p p d in₀(B,frames g z) in₀(B,frames g (-z)) a b := by
    unfold arithmeticSweep modularArea
    apply integral_congr_ae
    filter_upwards with t
    rw [e,r,Windows.twice,Windows.twice,column_reference,column_reference,column_reference,
      column_reference,twice_cut B p p d _ _ le t]
    rfl
  refine ⟨h,u,?_,all⟩
  rintro ((i|i)|i)
  · exact .inr (.inr ⟨i,rfl⟩)
  · exact .inl rfl
  exact .inr (.inl rfl)

end HeightGeometry.Tower
