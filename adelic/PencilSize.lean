import PencilFormula

/-!
# A bound by the projective height

For primitive coordinates the larger absolute value is at
least one. The mass of the output row is at most three
times this number. The rank of the fixed intersection
does not enter the coefficient of the logarithm.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice RealFiltration CatZeroCone FiltrationPairing
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}
variable {A C D : X.M.Sub Unit}
  (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (g : IsCompl A C)

local notation "B" => (pencilSource A C D)
local notation "Z" => (splitRelation A C D)
local notation "Hor" => (A ⊓ (C ⊔ D))
local notation "I" => (C ⊓ D)
local notation "Y(" a "," b ")" => (pencilSpace A C D (a : F) (b : F))
local notation "Id" => (1 : Matrix Unit Unit (𝓞 F))
local notation "P" => (secondRow (𝓞 F))
local notation "J" => (sumRow (𝓞 F))
local notation "r" => (dim C - dim I)

def pencilSize (a b : ℤ) : ℕ := max a.natAbs b.natAbs

theorem pencilSize_pos {a b : ℤ} (primitive : IsCoprime a b) : 0 < pencilSize a b := by
  obtain ⟨x,y,one⟩ := primitive
  by_contra! no
  obtain ⟨l,r'⟩ := max_le_iff.mp no
  have z : a = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero l)
  have w : b = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero r')
  simp [z,w] at one

theorem pencilSize_mass {p q : ℤ} (primitive : IsCoprime p q) :
    Tensor.mass ((pencilRow (p : 𝓞 F) (q : 𝓞 F)) ()) ≤
      Real.exp (Real.log (pencilSize p q) + Real.log 3) := by
  have big := pencilSize_pos primitive
  rw [Real.exp_add,Real.exp_log (by positivity),Real.exp_log (by norm_num)]
  simp only [pencilRow,mass_fromCols,mass_one,integer_row_mass]
  have a : (p.natAbs : ℝ) ≤ pencilSize p q := by exact_mod_cast le_max_left _ _
  have b : (q.natAbs : ℝ) ≤ pencilSize p q := by exact_mod_cast le_max_right _ _
  have c : (1:ℝ) ≤ pencilSize p q := by exact_mod_cast big
  linarith

include ha hc hd h g in
theorem pencil_box_upper :
    ∃ E : ℝ, ∀ p q : ℤ, IsCoprime p q →
      IsDefinableFrom X.steps Y(p,q) ∧
      -X.boxDeg 0 Y(p,q) ≤ Real.log (pencilSize p q) * r + E := by
  obtain ⟨K,ub⟩ : ∃ K, ∀ S : X.M.Sub (Unit ⊕ Unit ⊕ Unit), X.boxDeg 0 S ≤ K :=
    X.bddAbove_boxDeg.imp fun _ => Set.forall_mem_range.mp
  have hb := pencil_defined ha hc hd
  refine ⟨K + 1 - X.boxDeg 0 B - X.boxDeg 0 I + Real.log 3 * r,?_⟩
  intro p q prim
  let t := pencilRow (p : 𝓞 F) (q : 𝓞 F)
  have img : (B).map (t.mapAlgebraMap F) = Y(p,q) := by
    unfold t pencilSpace
    rw [pencilRow_algebra]
    simp
  have law := row_bound X hb (hc.inf hd) (pencilSize_mass prim)
  have rank : dim Y(p,q) = dim C := pencil_rank h g (prim.map (Int.castRingHom F))
  rw [Sub.mapSup_eq,img,sup_eq_left.mpr (pencil_interval _ _).1,rank] at law
  exact ⟨img ▸ hb.map _,by linarith only [law,ub ((B).infComap (t.mapAlgebraMap F) I)]⟩

end JetGeometry
