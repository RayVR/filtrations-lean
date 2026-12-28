import Filtrations.Information.Uniform
import Filtrations.Geometry.Spectrum

/-!
# Independent products of observations

A partition of a product can mix the coordinates. The diagonal formula
shows that such mixing cannot produce additional intermediate points.
-/

noncomputable section
open Finset Real

namespace Filtrations.Observation
variable {Ω Ψ : Type*}

/-- Read one observation from each coordinate. -/
def grid (X : Observation Ω) (Y : Observation Ψ) : Observation (Ω × Ψ) :=
  OrderDual.toDual (Setoid.prod (OrderDual.ofDual X) (OrderDual.ofDual Y))

@[simp] theorem same_grid {X : Observation Ω} {Y : Observation Ψ} {a b : Ω × Ψ} :
    (grid X Y).same a b ↔ X.same a.1 b.1 ∧ Y.same a.2 b.2 := Iff.rfl

theorem same_top (a b : Ω) : (⊤ : Observation Ω).same a b ↔ a = b := Iff.rfl

theorem grid_mono {X X' : Observation Ω} {Y Y' : Observation Ψ}
    (hx : X ≤ X') (hy : Y ≤ Y') : grid X Y ≤ grid X' Y' := by
  apply le_iff.mpr
  exact fun _ _ h => ⟨coarsen hx h.1, coarsen hy h.2⟩

theorem grid_join (X U : Observation Ω) (Y V : Observation Ψ) :
    grid X Y ⊔ grid U V = grid (X ⊔ U) (Y ⊔ V) := by
  apply le_antisymm
  · exact sup_le (grid_mono le_sup_left le_sup_left) (grid_mono le_sup_right le_sup_right)
  apply le_iff.mpr
  exact fun _ _ h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩

/-- A section need not be independent of the fixed coordinate. -/
def sectionLeft (Z : Observation (Ω × Ψ)) (b : Ψ) : Observation Ω :=
  OrderDual.toDual (Setoid.comap (fun a => (a,b)) (OrderDual.ofDual Z))

def sectionRight (Z : Observation (Ω × Ψ)) (a : Ω) : Observation Ψ :=
  OrderDual.toDual (Setoid.comap (fun b => (a,b)) (OrderDual.ofDual Z))

theorem le_grid_iff {Z : Observation (Ω × Ψ)} {X : Observation Ω} {Y : Observation Ψ} :
    Z ≤ grid X Y ↔ (∀ b, sectionLeft Z b ≤ X) ∧ (∀ a, sectionRight Z a ≤ Y) := by
  constructor
  · intro hz
    constructor
    · intro b
      apply le_iff.mpr
      exact fun i j hx => le_iff.mp hz (i,b) (j,b) ⟨hx,same_refl Y b⟩
    · intro a
      apply le_iff.mpr
      exact fun i j hy => le_iff.mp hz (a,i) (a,j) ⟨same_refl X a,hy⟩
  rintro ⟨hl,hr⟩
  apply le_iff.mpr
  rintro ⟨a,b⟩ ⟨a',b'⟩ hab
  exact same_trans (b := (a',b)) (le_iff.mp (hl b) a a' hab.1) (le_iff.mp (hr a') b b' hab.2)

/-- The two flags have a common threshold parameter. -/
def product (A : Flag (Observation Ω)) (B : Flag (Observation Ψ)) :
    Flag (Observation (Ω × Ψ)) where
  level t := grid (A t) (B t)
  anti _ _ hab := grid_mono (A.anti hab) (B.anti hab)
  initial t ht := by
    rw [A.initial t ht,B.initial t ht]
    apply top_le_iff.mp
    apply le_iff.mpr
    exact fun _ _ he => Prod.ext he.1 he.2
  ends := by
    obtain ⟨r,ha⟩ := A.ends
    obtain ⟨s,hb⟩ := B.ends
    refine ⟨max r s,fun t ht => ?_⟩
    rw [ha _ ((le_max_left ..).trans_lt ht),hb _ ((le_max_right ..).trans_lt ht)]
    apply le_bot_iff.mp
    exact le_iff.mpr fun _ _ _ => ⟨same_bot ..,same_bot ..⟩
  left := by
    intro t ht
    obtain ⟨r,hr,ha⟩ := A.left t ht
    obtain ⟨s,hs,hb⟩ := B.left t ht
    refine ⟨max r s,⟨hr.1.trans_le (le_max_left ..),max_lt hr.2 hs.2⟩,fun u hu => ?_⟩
    rw [ha _ ⟨(le_max_left ..).trans_lt hu.1,hu.2⟩,hb _ ⟨(le_max_right ..).trans_lt hu.1,hu.2⟩]

@[simp] theorem product_apply (A : Flag (Observation Ω)) (B : Flag (Observation Ψ)) (t : ℝ) :
    product A B t = grid (A t) (B t) := rfl

theorem dilate_product (A : Flag (Observation Ω)) (B : Flag (Observation Ψ))
    {u : ℝ} (hu : 0 < u) : (product A B).dilate u hu =
      product (A.dilate u hu) (B.dilate u hu) := by
  apply Flag.eq_of_pos
  exact fun _ _ => rfl

/-- The meet of the product joins agrees with the product of the two meets
in the full partition lattice. -/
theorem diagonal_product [Fintype (Observation Ω)] [Fintype (Observation Ψ)]
    [Fintype (Observation (Ω × Ψ))]
    (A B : Flag (Observation Ω)) (D E : Flag (Observation Ψ)) (s : ℝ) :
    (product A D).diagonal (product B E) s =
      grid (A.diagonal B s) (D.diagonal E s) := by
  let C := (product A D).diagonal (product B E) s
  have hm (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (he : a+b=s) :
      C ≤ grid (A a ⊔ B b) (D a ⊔ E b) := by
    rw [← grid_join]
    exact ((product A D).le_diagonal_iff (product B E) s C).mp le_rfl a b ha hb he
  apply le_antisymm
  · apply le_grid_iff.mpr
    constructor
    · exact fun j => (A.le_diagonal_iff B s _).mpr fun a b ha hb he =>
        (le_grid_iff.mp (hm a b ha hb he)).1 j
    · exact fun i => (D.le_diagonal_iff E s _).mpr fun a b ha hb he =>
        (le_grid_iff.mp (hm a b ha hb he)).2 i
  apply (Flag.le_diagonal_iff ..).mpr
  intro a b ha hb he
  rw [product_apply,product_apply,grid_join]
  exact grid_mono ((A.le_diagonal_iff B s _).mp le_rfl a b ha hb he)
    ((D.le_diagonal_iff E s _).mp le_rfl a b ha hb he)

variable [Fintype Ω] [Fintype Ψ]

theorem uniform_product (a : Ω) (b : Ψ) :
    uniform (a,b) = uniform a * uniform b := by
  simp [uniform, Fintype.card_prod, mul_inv, mul_comm]

theorem mass_product (X : Observation Ω) (Y : Observation Ψ) (a : Ω) (b : Ψ) :
    (grid X Y).mass uniform (a,b) = X.mass uniform a * Y.mass uniform b := by
  classical
  unfold mass
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hx : X.same a i <;> by_cases hy : Y.same b j <;>
    simp [hx,hy,uniform_product]

variable [Nonempty Ω] [Nonempty Ψ]

theorem entropy_product (X : Observation Ω) (Y : Observation Ψ) :
    uniformRank (Ω × Ψ) (grid X Y) = uniformRank Ω X + uniformRank Ψ Y := by
  have terms (a : Ω) (b : Ψ) :
      uniform (a,b) * log ((grid X Y).mass uniform (a,b)) =
        uniform a * log (X.mass uniform a) * uniform b +
        uniform a * (uniform b * log (Y.mass uniform b)) := by
    rw [uniform_product, mass_product,log_mul (mass_pos uniform uniform_pos X a).ne'
      (mass_pos uniform uniform_pos Y b).ne']
    ring
  simp only [uniformRank_apply, entropy]
  rw [Fintype.sum_prod_type]
  simp only [terms, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,uniform_sum, mul_one,one_mul]
  ring

theorem conditional_product (X Y T : Observation Ω) (U V W : Observation Ψ) :
    (uniformRank (Ω × Ψ)).conditional (grid X U) (grid Y V) (grid T W) =
      (uniformRank Ω).conditional X Y T + (uniformRank Ψ).conditional U V W := by
  simp only [Rank.conditional,grid_join,entropy_product]
  ring

theorem admits_product (A B : Flag (Observation Ω)) (D E : Flag (Observation Ψ))
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    (uniformRank (Ω × Ψ)).Admits (product A D) (product B E) u ↔
      (uniformRank Ω).Admits A B u ∧ (uniformRank Ψ).Admits D E u := by
  letI : Fintype (Observation Ω) := @Fintype.ofFinite _ finite
  letI : Fintype (Observation Ψ) := @Fintype.ofFinite _ finite
  letI : Fintype (Observation (Ω × Ψ)) := @Fintype.ofFinite _ finite
  have hv := sub_pos.mpr hu'
  simp only [Rank.Admits, Rank.between_iff _ _ _ _ hu hv (show u + (1-u) = 1 by ring),
    Rank.exists_splits_iff, dilate_product, diagonal_product, product_apply,
    conditional_product]
  constructor
  · intro hp
    constructor
    · exact fun a b ha hb => ((add_eq_zero_iff_of_nonneg
        ((uniformRank Ω).conditional_nonneg _ _ _)
        ((uniformRank Ψ).conditional_nonneg _ _ _)).mp (hp a b ha hb)).1
    · exact fun a b ha hb => ((add_eq_zero_iff_of_nonneg
        ((uniformRank Ω).conditional_nonneg _ _ _)
        ((uniformRank Ψ).conditional_nonneg _ _ _)).mp (hp a b ha hb)).2
  rintro ⟨hl,hr⟩ a b ha hb
  rw [hl _ _ ha hb, hr _ _ ha hb,add_zero]

end Filtrations.Observation
