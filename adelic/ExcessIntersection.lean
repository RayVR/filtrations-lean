import New.Foundations.Sections.BundleFiltration

/-!
# Total excess intersection under specialization

At a point the fibres can meet in larger rank than the generic
intersection. The sum of these excess ranks is bounded by the
defect in submodularity of quotient degree. The proof removes
the points one at a time from the sum of the section spaces.
-/

noncomputable section
open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone Finset
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {K : Type} [Field K] {M : RankModule K} [Infinite K]

private theorem sections_after_values (x : Subbundle M) (u : OnePoint K → M.Sub Unit)
    (n : ℕ) (S : Finset (OnePoint K)) {e : ℕ} (size : e = n + S.card) (B : M.Sub (Fin e))
    (inside : B ≤ x.sections e) (atPoints : ∀ s ∈ S, B.valuesAt s ≤ u s) :
    dim B ≤ dim (x.sections n) + ∑ s ∈ S, dim (u s) := by
  classical
  induction S using Finset.induction_on generalizing e with
  | empty =>
    simp only [card_empty,Nat.add_zero] at size
    subst e
    simpa using dim_mono inside
  | @insert s S fresh ih =>
    rw [card_insert_of_notMem fresh,← Nat.add_assoc] at size
    subst e
    let t := mulLocalParameter s (n + S.card)
    have sub : (B.comap t).map t ≤ B := Sub.map_le_iff_le_comap.mpr le_rfl
    have reduced : B.comap t ≤ x.sections (n + S.card) := by
      rw [← x.isSaturatedAt_sections s (n + S.card)]
      exact Sub.map_le_iff_le_comap.mp (sub.trans inside)
    have rest : ∀ a ∈ S, (B.comap t).valuesAt a ≤ u a := by
      intro a ha
      have ne : a ≠ s := fun eq => fresh (eq ▸ ha)
      rw [← valuesAt_map_localParameter ne]
      exact (valuesAt_mono sub _).trans (atPoints a (mem_insert_of_mem ha))
    rw [dim_eq_dim_comap_add_dim_valuesAt s, sum_insert fresh,add_comm (dim (u s)),← add_assoc]
    exact add_le_add (ih rfl _ reduced rest) (dim_mono (atPoints s (mem_insert_self ..)))

private theorem finite_section_excess (x y : Subbundle M) (S : Finset (OnePoint K)) (n : ℕ) :
    ∑ s ∈ S, (val (fibre s x ⊓ fibre s y) - val (x ⊓ y)) ≤
      x.sectionDeficit (n + S.card) + y.sectionDeficit (n + S.card) -
      (x ⊓ y).sectionDeficit (n + S.card) - (x ⊔ y).sectionDeficit n := by
  let e := n + S.card
  have observed := sections_after_values (x ⊔ y) (fun s => fibre s x ⊔ fibre s y)
    n S rfl (x.sections e ⊔ y.sections e) ((gc_span_sections e).monotone_u.le_map_sup x y)
    (fun s _ => Sub.map_le_iff_le_comap.mpr (sup_le
      (Sub.map_le_iff_le_comap.mp ((valuesAt_sections_le s e x).trans le_sup_left))
      (Sub.map_le_iff_le_comap.mp ((valuesAt_sections_le s e y).trans le_sup_right))))
  have rewrite_term (s : OnePoint K) :
      val (fibre s x ⊓ fibre s y) - val (x ⊓ y) =
        val (x ⊔ y) - dim (fibre s x ⊔ fibre s y) := by
    have eq := val_sup_add_val_inf (fibre s x) (fibre s y)
    rw [MetricLatticeHom.val_map,MetricLatticeHom.val_map] at eq
    change _ = val (x ⊔ y) - ValuedLattice.val (fibre s x ⊔ fibre s y)
    linarith only [eq,val_sup_add_val_inf x y]
  simp only [rewrite_term,sum_sub_distrib,sum_const,nsmul_eq_mul,sectionDeficit,
    (gc_span_sections _).u_inf,Nat.cast_add]
  have lattice := val_sup_add_val_inf (x.sections e) (y.sections e)
  change dim _ + dim _ = dim _ + dim _ at lattice
  linear_combination observed - lattice + (n + (S.card : ℝ)) * val_sup_add_val_inf x y

/-- All specializations together consume at most the gap
between the two sides of the submodular inequality. -/
theorem excess_intersection {x y : Subbundle M}
    (hx : x ∈ finiteDegree M) (hy : y ∈ finiteDegree M) (S : Finset (OnePoint K)) :
    ∑ s ∈ S, (val (fibre s x ⊓ fibre s y) - val (x ⊓ y)) ≤
      x.quotientDegree + y.quotientDegree - (x ⊓ y).quotientDegree - (x ⊔ y).quotientDegree := by
  have shifts : Tendsto (fun n : ℕ => n + S.card) atTop atTop := tendsto_add_atTop_nat _
  have h₁ := tendsto_sectionDeficit ((finiteDegree M).infClosed hx hy)
  have h₂ := tendsto_sectionDeficit ((finiteDegree M).supClosed hx hy)
  exact ge_of_tendsto' (((((tendsto_sectionDeficit hx).add
    (tendsto_sectionDeficit hy)).sub h₁).comp shifts).sub h₂) (finite_section_excess x y S)

end JetGeometry
