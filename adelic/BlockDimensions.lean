import ChartBlocks

/-!
# Dimension of the reduced section space

A projection onto one block has image in the sections of its
chart once all preceding blocks are zero. These projections
together detect every vector. Apply the dimension inequality
for successive linear conditions.
-/
noncomputable section
open Polynomial ParabolicBundle RankModule ValuedModule MetricLattice Subbundle Filter Topology Matrix
namespace JetGeometry

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [Field k] {e : ℕ}
  {α : Type} [LinearOrder α] {g : ι → α} {N : RankModule k}

variable [Infinite k]

/-- A triangular system of reduced blocks has the sum of the chart dimensions as a bound. -/
theorem block_dimensions (he : 1 < e) (u v w : ι → ι → k)
    (self : ∀ i, u i i = 1 ∧ v i i = 0 ∧ w i i = 1)
    (outside : ∀ i j, j ≠ i → w i j = 0 → u i j ≠ 0 ∨ v i j ≠ 0)
    (inside : ∀ i j, j ≠ i → w i j ≠ 0 →
      g j < g i ∧ u i j = 0 ∧ v i j ^ e = v i j ∧ w i j ^ e = w i j)
    (A : N.Sub (ι × Fin e)) (x : ι → Subbundle N)
    (h : ∀ i, A.map (columnMatrix e (u i) (v i) (w i)) ≤ (x i).sections (Fintype.card ι * e)) :
    dim A ≤ ∑ i, dim ((x i).sections e) := by
  classical
  let t (i : ι) := selectionMatrix k (fun d : Fin e => (i,d))
  have rank : relVal A ⊥ ≤ ∑ i, relVal ((x i).sections e) ⊥ := by
    apply relVal_le_sum Finset.univ g t (B := fun _ => ⊥) (C := fun i => (x i).sections e)
    · intro z hz i _ earlier
      let I := { j : ι // g j < g i }
      let m := selectionMatrix k (fun p : I × Fin e => (p.1.val,p.2))
      let L := A.infKer m
      have sub : L ≤ A := fun _ hy => (Sub.mem_infKer.mp hy).1
      have off (y) (hy : y ∈ L) (j) (hj : g j < g i) (d) : y (j,d) = 0 := by
        have eq := congrFun (Sub.mem_infKer.mp hy).2 (⟨j,hj⟩,d)
        simpa [m] using eq
      have mem : z ∈ L := by
        refine Sub.mem_infKer.mpr ⟨hz,?_⟩
        funext p
        have eq := congrFun (Sub.mem_bot.mp (earlier p.1.val (Finset.mem_univ _) p.1.prop)) p.2
        simpa [m,t] using eq
      have step := first_block he i (u i) (v i) (w i) (self i) (outside i) (inside i)
        L off ((Sub.map_mono _ sub).trans (h i))
      exact Sub.map_le_iff_forall_onTuples_mem.mp step _ mem
    · intro z _ all
      apply Sub.mem_bot.mpr
      funext p
      simpa [t] using congrFun (Sub.mem_bot.mp (all p.1 (Finset.mem_univ _))) p.2
  simpa only [relVal,inf_bot_eq,dim,dim_bot,sub_zero] using rank

omit [Infinite k] in
/-- A square linear change of coordinates cannot decrease dimension on inverse images.
The proof does not require the matrix to be invertible. -/
theorem column_comap {κ μ : Type} [Fintype κ] [Fintype μ]
    (E : Matrix κ μ k) (L : N.Sub κ) (eq : Fintype.card κ = Fintype.card μ) :
    dim L ≤ dim (L.comap E) := by
  have h : dim ((⊤ : N.Sub μ).mapSup E L) + dim (L.comap E) = dim (⊤ : N.Sub μ) + dim L :=
    val_mapSup_add_val_infComap ⊤ E L
  have bound := dim_mono (le_top (a := (⊤ : N.Sub μ).mapSup E L))
  rw [dim_top,eq] at bound
  rw [dim_top] at h
  linarith

end JetGeometry
