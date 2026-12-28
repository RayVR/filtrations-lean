import SimultaneousReduction
import ContactUnit

/-!
# Full contact for arbitrary weights in a number field cone

Use one reduction for the old marked points, a new point and a
spare evaluation point. First evaluate at the new point. Use the
result as a weight there and evaluate at the spare point. The
finite characteristic norm identity passes through both limits.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit Filter Topology
open ParabolicBundle LimitBundleFiltration FiltrationCone
open scoped NNReal

namespace JetGeometry

variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}
  {t : ℝ≥0}

/-- The new point need only differ from all old marks. Measure
the norm of the augmented filtration away from every mark. -/
theorem adelic_contact_norm (ν : I ⊕ Unit ↪ OnePoint F) (z : I → A)
    (le : t * Nat.card I ≤ 1+t) :
    let h := hnFiltration (.trans .inl ν) z
    ‖hnFiltration ν (Sum.elim z fun _ => t • h.fibre (ν (.inr ())))‖ =
      ((1+t : ℝ≥0) : ℝ) * ‖h‖ := by
  intro h
  obtain ⟨r,off⟩ := (Set.finite_range ν).exists_notMem
  obtain ⟨ρ,rep⟩ := simultaneous_reduction A (ν.optionElim r off)
  let e : I ⊕ Unit ↪ Option (I ⊕ Unit) := .some
  let f := (Function.Embedding.inl : I ↪ I ⊕ Unit).trans e
  let s : Option (I ⊕ Unit) := some (.inr ())
  have first : s ∉ Set.range f := by
    rintro ⟨i,hi⟩
    exact Sum.inl_ne_inr (Option.some.inj hi)
  have last : none ∉ Set.range e := by
    rintro ⟨i,hi⟩
    exact Option.some_ne_none i hi
  let y (i : I) : A.FiltrationsModP := (A.reduce (z i)).out
  have given (i) : Represents (y i) (A.reduce (z i)) := (A.reduce (z i)).represents_out
  let x := h.fibre (ν (.inr ()))
  let w : A.FiltrationsModP :=
    fun q => hnFibreInUnit q.1.factorial (f.trans (ρ q)) (y · q) (ρ q s)
  have fibre : Represents w (A.reduce x) := rep f s first given
  let Z := Sum.elim z fun _ : Unit => t • x
  let Y := Sum.elim y fun _ : Unit => (fun q => t • w q : A.FiltrationsModP)
  have enlarged (i) : Represents (Y i) (A.reduce (Z i)) := by
    cases i with
    | inl i => exact given i
    | inr j =>
      change Represents (fun q => t • w q) (A.reduce (t • x))
      rw [A.isConeEmbedding_reduce.map_smul]
      exact fibre.smul t
  have value : Represents
      (fun q => hnFibreInUnit q.1.factorial (e.trans (ρ q)) (Y · q) (ρ q none))
      (A.reduce ((hnFiltration ν Z).fibre r)) := rep e none last enlarged
  have eq (q : Stage F) :
      ‖hnFibreInUnit q.1.factorial (e.trans (ρ q)) (Y · q) (ρ q none)‖ =
        ((1+t : ℝ≥0) : ℝ) * ‖w q‖ := by
    have weights : (fun i => Y i q) = Sum.elim (y · q) fun _ : Unit => t • w q := by
      funext i; cases i <;> rfl
    rw [weights]
    exact contact_in_unit (e.trans (ρ q)) (y · q) (ρ q none) (NNReal.factorial_pos q.1) le
  have lim := tendsto_nhds_unique_of_frequently_eq value.tendsto_norm
    (fibre.tendsto_norm.const_mul ((1+t : ℝ≥0) : ℝ)) (Eventually.of_forall eq).frequently
  rw [A.isConeEmbedding_reduce.norm_map,A.isConeEmbedding_reduce.norm_map,norm_fibre,
    show ‖x‖ = ‖h‖ from norm_fibre ..] at lim
  exact lim

/-- In the filtration cone of a number field, every unmarked
fibre has full contact throughout a fixed interval of scales. -/
theorem adelic_full_contact {ν : I ↪ OnePoint F} (z : I → A) {s : OnePoint F}
    (off : s ∉ Set.range ν) (le : t * Nat.card I ≤ 1+t) :
    let h := hnFiltration ν z
    t * ‖h‖^2 ≤ localParabolicDegree s (t • h.fibre s) h := by
  intro h
  let μ : I ⊕ Unit ↪ OnePoint F := ⟨Sum.elim ν fun _ => s,
    ν.injective.sumElim (Function.injective_of_subsingleton _) fun i _ eq => off ⟨i,eq⟩⟩
  have norm : ‖hnFiltration μ (Sum.elim z fun _ => t • h.fibre s)‖ =
      ((1+t : ℝ≥0) : ℝ) * ‖h‖ := adelic_contact_norm μ z le
  have bound : ‖hnFiltration μ (Sum.elim z fun _ => t • h.fibre s)‖ ^ 2 ≤
      ‖h‖^2 + 2 * localParabolicDegree s (t • h.fibre s) h + ‖t • h.fibre s‖^2 := by
    have estimate := norm_hnFiltration_sumElim_sq_le μ z fun _ => t • h.fibre s
    simp only [Fintype.sum_unique] at estimate
    exact estimate
  rw [norm,CatZeroCone.norm_smul,norm_fibre,NNReal.coe_add,NNReal.coe_one] at bound
  linarith

end JetGeometry
