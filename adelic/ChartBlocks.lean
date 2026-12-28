import ChartPolynomials

/-!
# Recovery of a block after reduction

Process the charts from large to small radius. In chart i,
later blocks vanish. If all earlier coefficients are zero,
the section is the i-th block times a common nonzero factor.
Division at generic points recovers the full block.
-/
noncomputable section
open Polynomial ParabolicBundle RankModule ValuedModule MetricLattice Subbundle Filter Topology Matrix
namespace JetGeometry

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [Field k] {e : ℕ}
  {α : Type} [LinearOrder α] {g : ι → α} {N : RankModule k}

omit [Fintype ι] [DecidableEq ι] in
private theorem survives (he : 1 < e) {u v w : k}
    (outside : w = 0 → u ≠ 0 ∨ v ≠ 0)
    (inside : w ≠ 0 → u = 0 ∧ v^e = v ∧ w^e = w) :
    ∀ᶠ s : OnePoint k in cofinite, ∀ t : k, s = .some t → directionForm e (u*t+v) w ≠ 0 := by
  filter_upwards [eventually_cofinite_ne (OnePoint.some (-v / u))] with s ne t eq
  by_cases h : w = 0
  · have nz : u*t+v ≠ 0 := by
      intro hz
      rcases eq_or_ne u 0 with hu|hu
      · exact (outside h).resolve_left (not_not.mpr hu) (by simpa [hu] using hz)
      apply ne
      rw [eq,show t = -v / u from (eq_div_iff hu).mpr (by linear_combination hz)]
    simpa [h,directionForm,zero_pow (Nat.sub_pos_of_lt he).ne',zero_pow (Nat.zero_lt_of_lt he).ne']
      using pow_ne_zero e nz
  obtain ⟨rfl,hv,hw⟩ := inside h
  have unit : w^(e-1) = 1 := by
    apply mul_right_cancel₀ h
    rw [← pow_succ,Nat.sub_add_cancel he.le,hw,one_mul]
  simpa [directionForm,hv,hw,unit] using h

variable [Infinite k]

/-- The first nonzero block gives a section in its chart. -/
theorem first_block (he : 1 < e) (i : ι) (u v w : ι → k)
    (self : u i = 1 ∧ v i = 0 ∧ w i = 1)
    (outside : ∀ j ≠ i, w j = 0 → u j ≠ 0 ∨ v j ≠ 0)
    (inside : ∀ j ≠ i, w j ≠ 0 →
      g j < g i ∧ u j = 0 ∧ v j ^ e = v j ∧ w j ^ e = w j)
    (A : N.Sub (ι × Fin e)) {x : Subbundle N}
    (off : ∀ z ∈ A, ∀ j, g j < g i → ∀ d, z (j,d) = 0)
    (h : A.map (columnMatrix e u v w) ≤ x.sections (Fintype.card ι * e)) :
    A.map (selectionMatrix k (Prod.mk i)) ≤ x.sections e := by
  have live : ∀ᶠ s : OnePoint k in cofinite, ∀ j, j ≠ i →
      ∀ t : k, s = .some t → directionForm e (u j*t + v j) (w j) ≠ 0 := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ hne => (hne hj).elim
    exact (survives he (outside j hj) (fun nw => (inside j hj nw).2)).mono fun _ l _ => l
  apply (gc_span_sections e _ _).mp
  refine le_trans (span_le_span ?_) ((span_mono h).trans (span_sections_le ..))
  filter_upwards [live,eventually_cofinite_ne OnePoint.infty] with s hs ne
  cases s with
  | infty => exact (ne rfl).elim
  | coe t =>
    let D := ∏ j ∈ Finset.univ.erase i, directionForm e (u j*t+v j) (w j)
    have nz : D ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hs j (Finset.mem_erase.mp hj).1 t rfl
    rw [Sub.valuesAt,Sub.valuesAt,Sub.map_map,Sub.map_map,
      ← Sub.map_smul_of_isUnit (isUnit_iff_ne_zero.mpr nz)]
    apply Sub.map_le_iff_forall_onTuples_mem.mpr
    intro z hz
    refine Sub.mem_map.mpr ⟨z,hz,?_⟩
    funext a
    cases a
    rw [Matrix.onTuples_apply,Fintype.sum_prod_type,Finset.sum_eq_single i]
    · rw [← Matrix.smul_mul, Matrix.onTuples_mul, Matrix.onTuples_selectionMatrix, Matrix.onTuples_apply]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [eval_columns]
      simp [chartColumn,self.1,self.2.1,self.2.2,D,jetRow_apply,coeff_zero_eq_eval_zero,mul_comm]
    · intro j _ neji
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [eval_columns]
      by_cases hw : w j = 0
      · simp [chartColumn,hw,zero_pow (Nat.sub_pos_of_lt d.isLt).ne']
      rw [off z hz j (inside j neji hw).1 d,smul_zero]
    · simp

end JetGeometry
