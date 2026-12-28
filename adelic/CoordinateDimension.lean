import ProjectionCost

/-!
# The sum of dimensions of coordinate images

This function is additive on direct sums and monotone under
restriction. On a product it agrees with ordinary dimension.
On a diagonal it can be much larger.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter
  Topology Discrete GaussianModel AdelicModel

namespace JetGeometry
variable {F : Type} [Field F] {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : RankModule F}

def coordinateDimension (U : M.Sub ι) : ℝ :=
  ∑ i : ι, dim (U.map (selectionMatrix F (fun _ : Unit => i)))

theorem coordinate_compare (U V : M.Sub ι)
    (h : ∀ T : Finset ι, T.card ≤ 1 → ∀ x ∈ U, ∃ y ∈ V, ∀ i ∈ T, y i = x i) :
    coordinateDimension U ≤ coordinateDimension V := by
  classical
  apply Finset.sum_le_sum
  intro i _
  apply dim_mono
  intro w hw
  obtain ⟨x,hx,rfl⟩ := Sub.mem_map_selectionMatrix.mp hw
  obtain ⟨y,hy,eq⟩ := h {i} (by simp) x hx
  exact Sub.mem_map_selectionMatrix.mpr ⟨y,hy,funext fun _ => eq i (by simp)⟩

theorem coordinate_dimension_sum (U : M.Sub ι) (V : M.Sub κ) :
    coordinateDimension (U.directSum V) = coordinateDimension U + coordinateDimension V := by
  have left (i : ι) :
      (U.directSum V).map (selectionMatrix F (fun _ : Unit => Sum.inl i)) =
        U.map (selectionMatrix F (fun _ : Unit => i)) := by
    refine Sub.ext fun _ => ?_
    rw [Sub.mem_map_selectionMatrix,Sub.mem_map_selectionMatrix]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x ∘ Sum.inl,(Sub.mem_directSum.mp hx).1,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨Sum.elim x 0,by simp [hx],rfl⟩
  have right (i : κ) :
      (U.directSum V).map (selectionMatrix F (fun _ : Unit => Sum.inr i)) =
        V.map (selectionMatrix F (fun _ : Unit => i)) := by
    refine Sub.ext fun _ => ?_
    rw [Sub.mem_map_selectionMatrix,Sub.mem_map_selectionMatrix]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x ∘ Sum.inr,(Sub.mem_directSum.mp hx).2,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨Sum.elim 0 x,by simp [hx],rfl⟩
  simp only [coordinateDimension,Fintype.sum_sum_type,left,right]

theorem coordinate_box (U : ι → M.Sub Unit) :
    coordinateDimension (Sub.box U) = dim (Sub.box U) := by
  classical
  rw [coordinateDimension,dim_box]
  refine Finset.sum_congr rfl fun i _ => congrArg dim (Sub.ext fun x => ?_)
  rw [Sub.mem_map_selectionMatrix]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact Sub.mem_iff_toSubmodule.mpr (Sub.mem_box.mp hv i)
  intro hx
  let v := fun j => if j = i then x () else 0
  refine ⟨v,Sub.mem_box.mpr fun j => ?_,funext fun _ => by simp [v]⟩
  unfold v
  split
  · subst j
    exact Sub.mem_iff_toSubmodule.mp hx
  exact zero_mem _

theorem coordinate_action {G : GaussianModel F} (g : LocalPerm) (U : G.Definable) :
    coordinateDimension (g • U).sub = coordinateDimension U.sub := by
  let σ := G.action (.ofLocalPerm g)
  change coordinateDimension (σ.app U.sub) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← σ.app_map,σ.dim_app]

theorem dimension_sum (U : M.Sub ι) (V : M.Sub κ) :
    dim (U.directSum V) = dim U + dim V := by
  rw [Sub.directSum,dim_pi,Fintype.sum_bool,add_comm]

end JetGeometry
