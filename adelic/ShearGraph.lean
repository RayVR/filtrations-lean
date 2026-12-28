import ShearRows

/-!
# The graph of a shear

Both projections of the graph are isomorphisms. On the
graph, a dilation relative to C in the first coordinate
is a dilation relative to D in the second.
-/

noncomputable section
open RankModule ValuedModule RealFiltration Matrix MetricLattice CompleteMetricLattice
namespace JetGeometry
local notation "J" => (Unit ⊕ Unit ⊕ Unit)
local notation "ι₂" => (Unit ⊕ Unit)
variable {F : Type} [Field F] {M : RankModule F} {A C D : M.Sub Unit}
  (h : IsCompl A D) (g : IsCompl A C)

local notation "W" => (shearSource A C D)
local notation "id₁" => (1 : Matrix Unit Unit F)
local notation "pr₁" => (Matrix.fromCols id₁ (0 : Matrix Unit Unit F))
local notation "pr₂" => (Matrix.fromCols (0 : Matrix Unit Unit F) id₁)
local notation "G(" t ")" => (Sub.map (Matrix.fromRows (sumRow F) (shearRow t)) W)

include g in
theorem complement_coordinate (d : Unit → M.Carrier) : ∃ a ∈ A, a + d ∈ C := by
  obtain ⟨a,ha,c,hc,eq⟩ := split_sum g d
  rw [Sub.pow_unit] at ha hc
  refine ⟨-a,neg_mem ha,?_⟩
  rwa [← eq,neg_add_cancel_left]

include h g in
theorem shear_source_image : (W).map (sumRow F) = ⊤ := by
  refine top_le_iff.mp fun x _ => ?_
  obtain ⟨b,hb,d,hd,eq⟩ := split_sum h x
  rw [Sub.pow_unit] at hb hd
  obtain ⟨a,ha,hc⟩ := complement_coordinate g d
  exact Sub.mem_map.mpr ⟨Sum.elim b (Sum.elim a d),
    Sub.mem_directSum.mpr ⟨hb,splitLift_mem.mpr ⟨ha,hd,hc⟩⟩,(sumRow_apply _).trans eq⟩

include h g in
theorem shear_source_kernel : (W).infKer (sumRow F) = ⊥ := by
  refine le_bot_iff.mp fun x hx => Sub.mem_bot.mpr ?_
  obtain ⟨mem,zero⟩ := Sub.mem_infKer.mp hx
  obtain ⟨hb,tail⟩ := Sub.mem_directSum.mp mem
  obtain ⟨ha,hd,hc⟩ := splitLift_mem.mp tail
  rw [sumRow_apply] at zero
  have beq : x ∘ Sum.inl = 0 := by
    have hd' : x ∘ Sum.inl ∈ D := neg_eq_of_add_eq_zero_left zero ▸ neg_mem hd
    exact Sub.mem_bot.mp (h.inf_eq_bot ▸ (Sub.mem_inf.mpr ⟨hb,hd'⟩) : x ∘ Sum.inl ∈ (⊥ : M.Sub Unit))
  have deq : x ∘ Sum.inr ∘ Sum.inr = 0 := by simpa only [beq,zero_add] using zero
  change x ∘ Sum.inr ∘ Sum.inl + x ∘ Sum.inr ∘ Sum.inr ∈ C at hc
  rw [deq,add_zero] at hc
  have aeq : x ∘ Sum.inr ∘ Sum.inl = 0 :=
    Sub.mem_bot.mp (g.inf_eq_bot ▸ (Sub.mem_inf.mpr ⟨ha,hc⟩) : x ∘ Sum.inr ∘ Sum.inl ∈ (⊥ : M.Sub Unit))
  funext i
  rcases i with (i | i | i)
  · exact congrFun beq i
  · exact congrFun aeq i
  exact congrFun deq i

include h g in
theorem shear_source_dim : dim W = 1 := by
  rw [← dim_map_add_dim_infKer (sumRow F) W,shear_source_image h g,shear_source_kernel h g,dim_bot]
  simp

include h g in
theorem shear_graph (t : F) :
    dim G(t) = 1 ∧ (G(t)).map pr₁ = ⊤ ∧ (G(t)).map pr₂ = ⊤ := by
  have first : (G(t)).map pr₁ = ⊤ := by
    rw [Sub.map_map]
    simp [fromCols_mul_fromRows,shear_source_image h g]
  have second : (G(t)).map pr₂ = ⊤ := by
    rw [Sub.map_map,fromCols_mul_fromRows,Matrix.zero_mul,Matrix.one_mul,zero_add]
    exact (shear_row_image shear_inside _).trans (shear_source_image h g)
  refine ⟨?_,first,second⟩
  have l := dim_map_add_dim_infKer pr₁ G(t)
  rw [first,dim_top,Fintype.card_unit,Nat.cast_one] at l
  have r := dim_map_add_dim_infKer ((sumRow F).fromRows (shearRow t)) W
  rw [shear_source_dim h g] at r
  linarith only [l,r,val_nonneg ((G(t)).infKer pr₁),
    val_nonneg ((W).infKer ((sumRow F).fromRows (shearRow t)))]

include h g in
theorem shear_link (t : F) (ht : 1+t ≠ 0) (S : M.Sub Unit) :
    (splitScale h (1+t) ht).app S ≤
      ((G(t)).infComap pr₁ ((splitScale g (1+t) ht).app S)).map pr₂ := by
  intro y hy
  obtain ⟨u,hu,d,hd,mem,rfl⟩ := (splitScale_mem h ht).mp hy
  obtain ⟨a,ha,hc⟩ := complement_coordinate g d
  let b := (1+t) • u - t • a
  let x := Sum.elim b (Sum.elim a d)
  have hb : b ∈ A := sub_mem (subspace_smul _ hu) (subspace_smul _ ha)
  have inside : x ∈ W := Sub.mem_directSum.mpr ⟨hb,splitLift_mem.mpr ⟨ha,hd,hc⟩⟩
  let v := ((sumRow F).fromRows (shearRow t)).onTuples x
  have graph : v ∈ G(t) := Sub.mem_map.mpr ⟨x,inside,rfl⟩
  have p1 : (pr₁).onTuples v = b + d := by
    funext j
    simp [v,onTuples_fromRows,onTuples_fromCols,sumRow_apply,x,Function.comp_def]
  have p2 : (pr₂).onTuples v = b + d + t • a := by
    funext j
    simp [v,onTuples_fromRows,onTuples_fromCols,shearRow_apply,x,Function.comp_def]
  refine Sub.mem_map.mpr ⟨v,Sub.mem_infComap.mpr ⟨graph,?_⟩,?_⟩
  · rw [p1,splitScale_mem]
    refine ⟨u-a,sub_mem hu ha,_,hc,?_,?_⟩
    · rwa [← add_assoc,sub_add_cancel]
    unfold b
    rw [smul_sub,add_smul (1 : F) t a,one_smul]
    abel
  rw [p2]
  unfold b
  abel

end JetGeometry
