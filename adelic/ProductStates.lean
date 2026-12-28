import StateSpace

/-!
# Common outputs over a product of finite rings
-/

noncomputable section
open Matrix Set
namespace HeightGeometry.Tower

variable {O R D : Type} [CommRing O] [CommRing R] {S : D → Type} [∀ d, CommRing (S d)]
  (e : R ≃+* (∀ d, S d)) (f : O →+* R) (g : ∀ d, O →+* S d)
  (comm : ∀ x d, e (f x) d = g d x)
  {I J H : Type} [Fintype J] [Fintype H] (p : Matrix I J O) (q : Matrix I H O)

local notation "r(" p ")" => (Matrix.map p f)
local notation "coordMap(" p "," d ")" => (Matrix.map p (g d))

include comm

theorem range_product (y : I → R) : y ∈ range (r(p)).mulVec ↔
    ∀ d, (fun i => e (y i) d) ∈ range (coordMap(p,d)).mulVec := by
  have h (x : J → R) (d : D) :
      (coordMap(p,d)) *ᵥ (fun j => e (x j) d) = (fun i => e ((r(p) *ᵥ x) i) d) := by
    ext i
    simp only [mulVec,dotProduct,map_apply,_root_.map_sum,_root_.map_mul,
      Finset.sum_apply,Pi.mul_apply,comm]
  constructor
  · rintro ⟨x,rfl⟩ d
    exact ⟨_,h x d⟩
  intro z
  choose x hx using z
  let u := fun j => e.symm (fun d => x d j)
  refine ⟨u,?_⟩
  funext i
  apply e.injective
  funext d
  have b : (fun j => e (u j) d) = x d := by ext j; simp only [u,RingEquiv.apply_symm_apply]
  exact (congrFun (h u d).symm i).trans (by rw [b,hx])

theorem common_product [Fintype D] :
    Nat.card ↥(range (r(p)).mulVec ∩ range (r(q)).mulVec) =
      ∏ d, Nat.card ↥(range (coordMap(p,d)).mulVec ∩ range (coordMap(q,d)).mulVec) := by
  let a : (I → R) ≃ (∀ d, I → S d) :=
    ⟨fun y d i => e (y i) d,fun y i => e.symm (fun d => y d i),
      fun y => by ext i; simp,fun y => by ext d i; simp⟩
  let L := range (r(p)).mulVec ∩ range (r(q)).mulVec
  let T := fun d => range (coordMap(p,d)).mulVec ∩ range (coordMap(q,d)).mulVec
  have eq (y) : y ∈ L ↔ ∀ d, a y d ∈ T d := by
    unfold L
    rw [Set.mem_inter_iff,range_product e f g comm p,
      range_product e f g comm q,← forall_and]
    rfl
  let b := Equiv.subtypeEquiv a (p := fun y => y ∈ L) (q := fun y => ∀ d, y d ∈ T d) eq
  let c : ↥L ≃ (∀ d, ↥(T d)) := b.trans Equiv.subtypePiEquivPi
  exact (Nat.card_congr c).trans Nat.card_pi

end HeightGeometry.Tower
