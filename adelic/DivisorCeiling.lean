import New.Model.Adelic.LocalPairing

/-!
# A height bound for an arbitrary divisor test

The identity row compares a subspace and a fixed reference.
The same two filtrations occur on both sides of that row.
The top and the bottom of the resulting interval give
the elementary dimension bound for its excess.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice RealFiltration CatZeroCone FiltrationPairing
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}
  {D S : X.M.Sub Unit}
  (hd : IsDefinableFrom X.steps D)

section
variable {L : Type*} [CompleteMetricLattice L] {ν : ℝ} (P : FiltrationPairing L ν)

private theorem nonneg (T : L) : 0 ≤ indicator T := by
  intro a
  rw [step_zero,step_indicator]
  split_ifs <;> first | exact le_rfl | exact bot_le

theorem indicator_left_bound (T U : L) :
    P.pair (indicator T) (indicator U) ≤ ν * val T := by
  have up : indicator U ≤ (0 : RealFiltration L).shift 1 := by
    intro a
    rw [step_indicator,step_shift,step_zero]
    split_ifs <;> first | exact le_top | exact bot_le | linarith
  have le := P.monotone_sub up (nonneg T)
  simp only [P.zero_left,P.zero_right,sub_zero,FiltrationPairing.shift_right,
    mean_indicator,one_mul,zero_add] at le
  exact sub_nonneg.mp le

theorem indicator_right_bound (T U : L) :
    P.pair (indicator T) (indicator U) ≤ ν * val U := by
  have up : indicator T ≤ indicator ⊤ := by
    intro a
    rw [step_indicator,step_indicator]
    split_ifs <;> first | exact le_top | exact le_rfl
  have le := P.monotone_sub (nonneg U) up
  simpa only [P.zero_right,sub_zero,FiltrationPairing.pair_indicator_top,mean_indicator] using le

end

include hd in
theorem divisor_ceiling :
    ∃ E : ℝ, ∀ (n : ℕ) (S : X.M.Sub Unit), IsDefinableFrom X.steps S →
    X.boxDeg 0 S + (X.pairing n).pair (indicator S) (indicator D) -
      Real.log n * dim (S ⊓ D) ≤ E := by
  classical
  obtain ⟨B,ub⟩ : ∃ B, ∀ S : X.M.Sub Unit, X.boxDeg 0 S ≤ B :=
    X.bddAbove_boxDeg.imp fun _ => Set.forall_mem_range.mp
  refine ⟨2 * B + 1 - X.boxDeg 0 D,?_⟩
  intro n S hs
  let e := divisor (n : 𝓞 F)
  let x := fun v => e v • indicator D
  let P := X.pairing n
  have lower : Real.log n * dim D ≤ P.pair (indicator D) (indicator D) := by
    simpa [inner_indicator_indicator] using P.inner_le (indicator D) (indicator D)
  have upper : P.pair (indicator (S ⊔ D)) (indicator D) ≤ Real.log n * dim D := by
    simpa using indicator_right_bound P (S ⊔ D) D
  have meet : P.pair (indicator (S ⊓ D)) (indicator D) ≤ Real.log n * dim (S ⊓ D) := by
    simpa using indicator_left_bound P (S ⊓ D) D
  have law := X.slope_inequality_row (s := e.support) hs hd (l := 0)
    (r := (1 : Matrix Unit Unit (𝓞 F))) (b := 0) (by simp [house_le_iff_forall_embedding])
    (x := x) (z := x) (fun v _ => (X.lattices v).mem_reesHom_self)
  have pack (U : X.M.Sub Unit) :
      X.adelicDeg e.support 0 x U = X.boxDeg 0 U + P.pair (indicator U) (indicator D) := by
    rw [adelicDeg,show P = X.pairing n from rfl,X.pair_eq_of_subset subset_rfl]
  simp only [pack,show (1 : Matrix Unit Unit (𝓞 F)).mapAlgebraMap F = 1 by simp,
    Sub.mapSup_one,Sub.infComap_one,zero_mul,add_zero] at law
  linarith only [law,lower,upper,meet,ub (S ⊓ D),ub (S ⊔ D)]

end JetGeometry
