import LineDegree

/-!
# The arithmetic of the marked graphs

Keep the two ordered coordinates. A third copy of the module lets
intersections and fixed coordinate maps implement the field operations.
All operations on the subspaces are independent of the slopes.
-/

noncomputable section

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice
  Filter Topology Discrete Finset
open scoped House

namespace ArithmeticLine

variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : AdelicModel K)

/-- The graph with output first and input second. -/
def graph (s : K) : A.M.Sub (Fin 2) :=
  (⊤ : A.M.Sub Unit).map (Matrix.of fun i _ => ![s,1] i)

theorem mem_graph {s : K} {w : Fin 2 → A.M.Carrier} : w ∈ graph A s ↔ w 0 = s • w 1 := by
  rw [graph,Sub.mem_map]
  constructor
  · rintro ⟨z,_,rfl⟩
    simp [onTuples_apply]
  intro eq
  refine ⟨fun _ => w 1,Sub.mem_top _,?_⟩
  simp [funext_iff,Fin.forall_fin_two,onTuples_apply,eq]

theorem faithful : Function.Injective (graph A) := by
  have some : ∃ w : A.M.Carrier, w ≠ 0 := by
    by_contra! none
    have eq : (⊤ : A.M.Sub Unit) = ⊥ := by
      apply Sub.ext
      intro x
      simp [funext_iff,none]
    have d := congrArg dim eq
    rw [dim_top,dim_bot] at d
    simp at d
  obtain ⟨w,nz⟩ := some
  intro s t eq
  have h : ![s • w,w] ∈ graph A s := mem_graph A |>.mpr rfl
  rw [eq,mem_graph] at h
  exact smul_left_injective K nz h

/-- The integral primitive column gives the same subspace as the graph. -/
theorem graph_rat (x : ℚ) : line A (column K (coordinates x)) = graph A (x : K) := by
  have nz : (x.den : K) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have eq : (column K (coordinates x)).mapAlgebraMap K =
      (x.den : K) • (Matrix.of fun i (_ : Unit) => ![(x : K),1] i) := by
    ext i j
    fin_cases i <;> simp [column,coordinates,mapAlgebraMap,Rat.cast_def]
    field_simp
  rw [line,eq,Sub.map_smul_of_isUnit (isUnit_iff_ne_zero.mpr nz)]
  rfl

variable {A}

/-- Add the two outputs over the same input. -/
def addGraphs (P Q : A.M.Sub (Fin 2)) : A.M.Sub (Fin 2) :=
  ((P.comap (selectionMatrix K ![(0 : Fin 3),2])) ⊓
    (Q.comap (selectionMatrix K ![(1 : Fin 3),2]))).map !![1,1,0;0,0,1]

/-- Identify the second output with the first input. -/
def composeGraphs (P Q : A.M.Sub (Fin 2)) : A.M.Sub (Fin 2) :=
  ((P.comap (selectionMatrix K ![(0 : Fin 3),1])) ⊓
    (Q.comap (selectionMatrix K ![(1 : Fin 3),2]))).map (selectionMatrix K ![(0 : Fin 3),2])

variable (A)

theorem add_graphs (s t : K) :
    addGraphs (A := A) (graph A s) (graph A t) = graph A (s+t) := by
  apply Sub.ext
  intro w
  simp only [addGraphs,Sub.mem_map,Sub.mem_inf,Sub.mem_comap,
    onTuples_selectionMatrix,mem_graph,Function.comp_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨z,⟨hs,ht⟩,rfl⟩
    simp [onTuples_apply,Fin.sum_univ_succ,hs,ht,add_smul]
  intro hw
  refine ⟨![s • w 1,t • w 1,w 1],⟨rfl,rfl⟩,?_⟩
  simp [funext_iff,Fin.forall_fin_two,onTuples_apply,Fin.sum_univ_succ,hw,add_smul]

theorem compose_graphs (s t : K) :
    composeGraphs (A := A) (graph A s) (graph A t) = graph A (s*t) := by
  apply Sub.ext
  intro w
  simp only [composeGraphs,Sub.mem_map_selectionMatrix,Sub.mem_inf,Sub.mem_comap,
    onTuples_selectionMatrix,mem_graph,Function.comp_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨z,⟨hs,ht⟩,rfl⟩
    simpa [mul_smul,ht] using hs
  intro hw
  refine ⟨![w 0,t • w 1,w 1],⟨?_,rfl⟩,?_⟩
  · simpa [mul_smul] using hw
  simp [funext_iff,Fin.forall_fin_two]

theorem reverse_graph {s : K} (ne : s ≠ 0) :
    (graph A s).map (selectionMatrix K ![(1 : Fin 2),0]) = graph A s⁻¹ := by
  apply Sub.ext
  intro w
  rw [Sub.mem_map_selectionMatrix,mem_graph]
  constructor
  · rintro ⟨z,hz,rfl⟩
    change z 1 = s⁻¹ • z 0
    rw [(mem_graph A).mp hz,inv_smul_smul₀ ne]
  intro hw
  refine ⟨![w 1,w 0],(mem_graph A).mpr ?_,?_⟩
  · exact (congrArg (s • ·) hw).trans (smul_inv_smul₀ ne _ ) |>.symm
  simp [funext_iff,Fin.forall_fin_two]

end ArithmeticLine
