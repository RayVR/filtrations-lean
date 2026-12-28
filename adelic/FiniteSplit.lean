import SplitImage

/-!
# Counting the finite image after one pivot

The product formula below uses actual cardinalities.
The projection to the selected row recovers the
scalar output. The other summand has that row zero.
-/

noncomputable section
open ValuedModule RankModule Matrix MetricLattice
namespace HeightGeometry.Tower

variable {O I J H : Type} [CommRing O] {M : RankModule O}
  [Fintype I] [Fintype J] [Fintype H]
open Set

def imageCard (p : Matrix I J O) := Nat.card (range p.mulVec)

omit [Fintype I] in
theorem split_card (Y : Matrix I J O) (i : I) (j : J)
    (C : Matrix I Unit O) (B : Matrix Unit J O) (a : O)
    (row : ∀ k, Y i k = 0) (col : ∀ l, Y l j = 0) (ci : C i () = 1) (bj : B () j = 1) :
    imageCard (Y + C * (a • B)) = Nat.card (range (a * ·)) * imageCard Y := by
  classical
  let V := (range (a * ·)) × (range Y.mulVec)
  let f : V → (I → O) := fun x => x.2.val + C *ᵥ (fun _ => x.1.val)
  have reads (x : V) : f x i = x.1.val := by
    rcases x with ⟨u,⟨_,y,rfl⟩⟩
    simp [f,mulVec,dotProduct,row,ci]
  have inj : Function.Injective f := by
    intro x y e
    have m : x.1.val = y.1.val := (reads x).symm.trans ((congrFun e i).trans (reads y))
    apply Prod.ext (Subtype.ext m)
    apply Subtype.ext
    unfold f at e
    rw [m] at e
    exact add_right_cancel e
  have eq (x : J → O) :
      (Y + C * (a • B)) *ᵥ x =
        Y *ᵥ x + C *ᵥ (fun _ => a * (B *ᵥ x) ()) := by
    rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,Matrix.smul_mulVec]
    rfl
  have e : range (Y + C * (a • B)).mulVec = range f := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨⟨_,(B *ᵥ x) (),rfl⟩,⟨_,x,rfl⟩⟩,(eq x).symm⟩
    rintro ⟨⟨⟨_,u,rfl⟩,⟨_,x,rfl⟩⟩,rfl⟩
    let z : J → O := Pi.single j (u - (B *ᵥ x) ())
    have first : Y *ᵥ z = 0 := by
      ext k
      simp [z,mulVec,dotProduct,Pi.single_apply,col]
    have other : (B *ᵥ z) () = u - (B *ᵥ x) () := by
      simp [z,mulVec,dotProduct,Pi.single_apply,bj]
    refine ⟨x + z,?_⟩
    rw [eq,Matrix.mulVec_add,Matrix.mulVec_add,first,add_zero]
    simp only [Pi.add_apply,other,add_sub_cancel]
    rfl
  rw [imageCard,e,← Nat.card_congr (Equiv.ofInjective f inj)]
  exact Nat.card_prod _ _

end HeightGeometry.Tower
