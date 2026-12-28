import RankDomination

/-!
# Arrays with column and row conditions

The columns belong to U. The rows belong to V. A matrix
on the column indices acts on each column and preserves
the row condition. Thus the dimension of these arrays
obeys the relative image and preimage inequality.
-/

noncomputable section
open RankModule ValuedModule MetricLattice Matrix
namespace HeightGeometry.Frame
variable {R : Type} [CommRing R] {M : RankModule R}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
local notation "rows(" I "," V ")" => (Sub.pi (Equiv.sigmaEquivProd I _)
  (fun _ => V))
local notation "cols(" U "," J ")" => (Sub.pi
  (Equiv.trans (Equiv.sigmaEquivProd J _) (Equiv.prodComm _ J)) (fun _ => U))
local notation "grid(" U "," V ")" => (cols(U,_) ⊓ rows(_,V))
local notation "block(" p "," J ")" => (Matrix.blockDiagonal (fun _ : J => p))
variable (U : M.Sub I) (p : Matrix K I R) (B : M.Sub K) (V : M.Sub J)

theorem first_index (X : M.Sub Unit) :
    dim grid(X,V) = dim (V ⊓ X.pow J) := by
  have e : grid(X,V) = rows(Unit,(V ⊓ X.pow J)) := by
    ext x
    simp only [Sub.mem_inf,Sub.mem_pi,Sub.pow,Sub.mem_box,Sub.mem_toSubmodule]
    exact ⟨fun ⟨a,b⟩ _ => ⟨b (),a⟩,fun h => ⟨(h ()).2,fun _ => (h ()).1⟩⟩
  rw [e,dim_pi]
  simp

theorem grid_top :
    dim grid((⊤ : M.Sub I),V) = dim (⊤ : M.Sub I) * dim V := by
  rw [Sub.pi_top,top_inf_eq,dim_pi,dim_top]
  simp

theorem grid_bottom : dim grid((⊥ : M.Sub I),V) = 0 := by
  rw [Sub.pi_bot,bot_inf_eq,dim_bot]

theorem grid_continuous : Continuous (fun X : M.Sub I => dim grid(X,V)) := by
  apply continuous_val.comp
  exact ((ValuedModule.continuous_pi _).comp
    (continuous_pi_iff.mpr fun _ => continuous_id)).inf continuous_const

omit [Fintype K] in
theorem column_action [DecidableEq J] (x : I × J → M.Carrier) (j : J) :
    (fun k => block(p,J).onTuples x (k,j)) = p.onTuples (fun i => x (i,j)) := by
  ext k
  simp [Matrix.onTuples_apply,blockDiagonal_apply,Fintype.sum_prod_type,ite_smul]

theorem grid_image [DecidableEq J] :
    grid(U,V).mapSup block(p,J) grid(B,V) ≤ grid((U.mapSup p B),V) := by
  intro y m
  obtain ⟨x,a,z,b,rfl⟩ := Sub.mem_mapSup.mp m
  have h := (Sub.mem_inf.mp a)
  have l := (Sub.mem_inf.mp b)
  refine Sub.mem_inf.mpr ⟨Sub.mem_pi.mpr fun j =>
    Sub.mem_mapSup.mpr ⟨_,Sub.mem_pi.mp h.1 j,_,Sub.mem_pi.mp l.1 j,?_⟩,
    Sub.mem_pi.mpr fun k => add_mem ?_ (Sub.mem_pi.mp l.2 k)⟩
  · exact congrArg (· + fun i => z (i,j)) (column_action p x j).symm
  have e : (fun j => block(p,J).onTuples x (k,j)) =
      ∑ i, p k i • (fun j => x (i,j)) := by
    ext j
    rw [congrFun (column_action p x j) k]
    simp [Matrix.onTuples_apply]
  change (fun j => block(p,J).onTuples x (k,j)) ∈ V
  rw [e]
  exact sum_mem fun i _ => Submodule.smul_mem (M.points V) _ (Sub.mem_pi.mp h.2 i)

theorem grid_preimage [DecidableEq J] :
    grid(U,V).infComap block(p,J) grid(B,V) ≤ grid((U.infComap p B),V) := by
  intro x m
  obtain ⟨a,b⟩ := Sub.mem_infComap.mp m
  obtain ⟨u,v⟩ := Sub.mem_inf.mp a
  refine Sub.mem_inf.mpr ⟨Sub.mem_pi.mpr fun j =>
    Sub.mem_infComap.mpr ⟨Sub.mem_pi.mp u j,?_⟩,v⟩
  change p.onTuples (fun i => x (i,j)) ∈ B
  rw [← column_action p x j]
  exact Sub.mem_pi.mp (Sub.mem_inf.mp b).1 j

theorem grid_super :
    dim grid(U,V) + dim grid(B,V) ≤
      dim grid((U.mapSup p B),V) + dim grid((U.infComap p B),V) := by
  classical
  exact (val_mapSup_add_val_infComap grid(U,V) block(p,J) grid(B,V)).symm.le.trans
    (add_le_add (dim_mono (grid_image U p B V)) (dim_mono (grid_preimage U p B V)))

end HeightGeometry.Frame
