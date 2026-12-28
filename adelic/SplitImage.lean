import GraphLength

/-!
# The rank contribution of one separated entry

A row reads one scalar multiple of a free coordinate.
The other output coordinates contain that same multiple
and a residual matrix. Remove the free coordinate before
the second rank calculation. The argument works in
every rank module over a commutative ring.
-/

noncomputable section
open ValuedModule RankModule Matrix MetricLattice
namespace HeightGeometry.Tower

variable {O I J H : Type} [CommRing O] {M : RankModule O}
  [Fintype I] [Fintype J] [Fintype H]

theorem redundant_row (S : M.Sub J) (p : Matrix I J O) (q : Matrix H J O)
    (h : ∀ x : J → M.Carrier, onTuples p x = 0 → onTuples q x = 0) :
    dim (S.map p) = dim (S.map q) + dim ((S.infKer q).map p) := by
  have k : S.infKer (p.fromRows q) = S.infKer p := by
    rw [Sub.infKer_fromRows]
    apply Sub.ext
    intro x
    rw [Sub.mem_infKer,Sub.mem_infKer,and_iff_left_of_imp (fun u => h _ u.2)]
  have e := dim_map_add_dim_infKer (p.fromRows q) S
  rw [k,vertical_rank] at e
  exact add_right_cancel ((dim_map_add_dim_infKer p S).trans e.symm)

theorem split_rank (S : M.Sub Unit) (Y : Matrix I J O) (i : I) (j : J)
    (C : Matrix I Unit O) (B : Matrix Unit J O) (a : O)
    (row : ∀ k, Y i k = 0) (col : ∀ l, Y l j = 0) (ci : C i () = 1) (bj : B () j = 1) :
    dim ((S.pow J).map (Y + C * (a • B))) =
      dim (S.map (a • (1 : Matrix Unit Unit O))) + dim ((S.pow J).map Y) := by
  classical
  let E : Matrix J Unit O := Matrix.of fun k _ => if k = j then 1 else 0
  have r : B*E = 1 := by ext _ _; simp [E,Matrix.mul_apply,bj]
  have z : Y*E = 0 := by ext _ _; simp [E,Matrix.mul_apply,col]
  have onto : (S.pow J).map B = S := by
    apply le_antisymm
    · simpa only [Sub.pow_unit] using Sub.map_pow_le B S
    have u := Sub.map_mono B (Sub.map_pow_le E S)
    rwa [Sub.map_map,r,Sub.map_one,Sub.pow_unit] at u
  let q := a • B
  let p := Y + C*q
  have drop (x : J → M.Carrier) : onTuples p x = onTuples Y x + onTuples C (onTuples q x) := by
    rw [show p = Y + C*q from rfl,map_add,LinearMap.add_apply,onTuples_mul]
  have proj (x : J → M.Carrier) (h : onTuples p x = 0) : onTuples q x = 0 := by
    have e := congrFun h i
    rw [drop,Pi.add_apply,onTuples_apply,onTuples_apply] at e
    ext u
    simpa [row,ci] using e
  have left : (S.pow J).map q = S.map (a • (1 : Matrix Unit Unit O)) := by
    exact ((congrArg (Sub.map (a • (1 : Matrix Unit Unit O))) onto).symm.trans
      (by rw [Sub.map_map,Matrix.smul_mul,Matrix.one_mul])).symm
  rw [redundant_row _ p q proj,left]
  congr 1
  apply congrArg dim
  apply Sub.ext
  intro x
  constructor
  · rintro h
    obtain ⟨y,hy,rfl⟩ := Sub.mem_map.mp h
    obtain ⟨u,w⟩ := Sub.mem_infKer.mp hy
    exact Sub.mem_map.mpr ⟨y,u,by rw [drop,w,map_zero,add_zero]⟩
  intro h
  obtain ⟨y,hy,rfl⟩ := Sub.mem_map.mp h
  let H := (1 : Matrix J J O) - E*B
  have ker : q*H = 0 := by
    simp only [q,H,Matrix.mul_sub,Matrix.mul_one,Matrix.smul_mul,← Matrix.mul_assoc,r,
      Matrix.one_mul,sub_self]
  have eq : Y*H = Y := by rw [show H = 1 - E*B from rfl,Matrix.mul_sub,
    Matrix.mul_one,← Matrix.mul_assoc,z,Matrix.zero_mul,sub_zero]
  have e : onTuples q (onTuples H y) = 0 := by rw [← onTuples_mul,ker,map_zero,LinearMap.zero_apply]
  refine Sub.mem_map.mpr ⟨onTuples H y,Sub.mem_infKer.mpr
    ⟨Sub.map_le_iff_forall_onTuples_mem.mp (Sub.map_pow_le H S) y hy,e⟩,?_⟩
  rw [drop,e,map_zero,add_zero,← onTuples_mul,eq]

end HeightGeometry.Tower
