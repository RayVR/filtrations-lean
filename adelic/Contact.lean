import Scalar
import Marked
import Bridge

/-!
# Contact of two integral lines

A split column gives a line with no loss under reduction. Its
intersection with a second line at depth n is the kernel of a
scalar modulo the ball at n. The scalar is the determinant.
-/

noncomputable section

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice
  Filter Topology Discrete Finset
open scoped House

namespace ArithmeticLine

variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : AdelicModel K)

open PlaceModule.IntegralStructure RealFiltration
open scoped NNReal

variable (v : HeightOneSpectrum (𝓞 K))

local notation "R" => 𝓞 (AlgebraicClosure K)
local notation "L" => (A.lattices v)
local notation "o" => PlaceModule.ball (LocalLattices.place (A.lattices v)) 0 Unit
local notation "I₁" => (1 : Matrix Unit Unit (𝓞 K))
local notation "W" => (⊤ : A.M.Sub Unit)

variable {a : Matrix ι Unit (𝓞 K)} {g : Matrix Unit ι (𝓞 K)}

/-- A left inverse gives the whole ball on the source after reduction. -/
private theorem retract (left : g * a = 1) (n : ℕ) :
    ((o).mapSup (a.mapAlgebraMap R) ((L).ball n ι)).mapSup (g.mapAlgebraMap R)
      ((L).ball n Unit) = o := by
  rw [Sub.mapSup_mapSup (mem_hom_of_le_ball le_rfl le_rfl _)]
  unfold mapAlgebraMap
  rw [← Matrix.map_mul,left]
  simp [sup_of_le_left (ball_antitone n.cast_nonneg)]

/-- Reduction of a split line commutes with its parametrization. -/
theorem lattice_line (left : g * a = 1) (n : ℕ) :
    (L).lattice (line A a) n = (o).mapSup (a.mapAlgebraMap R) ((L).ball n ι) := by
  have le := (L).mapSup_lattice_le a W n
  rw [lattice_top] at le
  symm
  apply eq_of_le_of_val_le le
  let X := (o).mapSup (a.mapAlgebraMap R) ((L).ball n ι)
  have h := Sub.conditions_eq X (g.mapAlgebraMap R) ((L).ball n Unit)
  have bound := val_mono (ball_le_infComap (g.mapAlgebraMap R)
    (show (L).ball n ι ≤ X from Sub.right_le_mapSup ..) (le_refl ((L).ball n Unit)))
  rw [Sub.conditions, show X.mapSup (g.mapAlgebraMap R) ((L).ball n Unit) = o from
    retract A v left n] at h
  have dim1 := dim_line A left
  unfold line at dim1
  rw [val_lattice,dim1]
  simp only [val_ball, Int.cast_natCast,Int.cast_zero,Fintype.card_unit,Nat.cast_one] at h bound
  change _ ≤ val X
  linarith

variable {b : Matrix (Fin 2) Unit (𝓞 K)} {f t : Matrix Unit (Fin 2) (𝓞 K)}
  {r : Matrix (Fin 2) Unit (𝓞 K)}

private theorem kernel_line (left : f * b = 1) (right : t * r = 1)
    (vanish : t * b = 0) (n : ℕ) :
    (L).lattice (line A b) n =
      ((L).ball 0 (Fin 2)).infComap (t.mapAlgebraMap R) ((L).ball n Unit) := by
  have le : line A b ≤ (⊤ : A.M.Sub (Fin 2)).infKer (t.mapAlgebraMap K) := by
    apply Sub.le_infComap_iff.mpr
    refine ⟨le_top, Sub.map_le_iff_mem_hom.mp ?_⟩
    rw [line, Sub.map_map]
    unfold mapAlgebraMap
    rw [← Matrix.map_mul,vanish]
    simp
  have low := ((L).isLax_lattice n).monotone le |>.trans
    ((L).lattice_infKer_le t ⊤ n)
  rw [lattice_top] at low
  apply eq_of_le_of_val_le low
  have onto : ((L).ball 0 (Fin 2)).mapSup (t.mapAlgebraMap R) ((L).ball n Unit) = o := by
    apply le_antisymm (Sub.mapSup_le_iff.mpr
      ⟨mem_hom_of_le_ball le_rfl le_rfl _,ball_antitone n.cast_nonneg⟩)
    refine (retract A v right n).symm.trans_le (Sub.mapSup_mono ?_ le_rfl)
    exact Sub.mapSup_le_iff.mpr
      ⟨mem_hom_of_le_ball le_rfl le_rfl _,ball_antitone n.cast_nonneg⟩
  have h := Sub.conditions_eq ((L).ball 0 (Fin 2)) (t.mapAlgebraMap R) ((L).ball n Unit)
  rw [Sub.conditions,onto] at h
  rw [val_lattice,dim_line A left]
  simp [val_ball] at h ⊢
  linarith

variable {u : Matrix (Fin 2) Unit (𝓞 K)} {g' : Matrix Unit (Fin 2) (𝓞 K)}

/-- The intersection length with a split kernel equals the index
of the composite scalar. -/
theorem overlap_scalar (left : g' * u = 1) (left' : f * b = 1) (right : t * r = 1)
    (vanish : t * b = 0) {d : 𝓞 K} (prod : t * u = d • I₁) (ne : d ≠ 0) (n : ℕ) :
    Multiplicity.overlap (L).toIntegralStructure (line A u) (line A b) n =
      min (n : ℝ) (divisor d v : ℝ) := by
  let X := (L).lattice (line A u) n
  let D := (L).ball n Unit
  let p := t.mapAlgebraMap R
  have cap : X ⊓ (L).lattice (line A b) n = X.infComap p D := by
    rw [kernel_line A v left' right vanish]
    refine le_antisymm ?_ (le_inf (Sub.infComap_le_left ..)
      (Sub.infComap_mono (((L).isRay _).mem_Icc n).2 le_rfl))
    exact Sub.le_infComap_iff.mpr ⟨inf_le_left,
      Sub.hom_mono inf_le_right le_rfl (Sub.le_infComap_iff.mp le_rfl).2⟩
  have image : X.mapSup p D = (o).mapSup ((d • I₁).mapAlgebraMap R) D := by
    unfold X p D
    rw [lattice_line A v left,
      Sub.mapSup_mapSup (mem_hom_of_le_ball le_rfl le_rfl _)]
    unfold mapAlgebraMap
    rw [← Matrix.map_mul,prod]
  have h := Sub.conditions_eq X p D
  rw [Sub.conditions,image] at h
  have valX : val X = -(n : ℝ) := by
    unfold X
    rw [val_lattice,dim_line A left]
    simp
    ring
  rw [Multiplicity.overlap,cap,← scalar_exact A v ne,scalar_val A v ne]
  rw [show val D = -(n : ℝ) from by simp [D,val_ball],valX] at h
  simp only [val_ball,Int.cast_natCast,Fintype.card_fin,Nat.cast_ofNat]
  unfold D at h
  linarith

/-- Two primitive columns give contact of order equal to the
order of their determinant, up to the chosen depth. -/
theorem line_contact (left : g' * u = 1) (left' : f * b = 1) {d : 𝓞 K}
    (det : d = u 0 () * b 1 () - u 1 () * b 0 ()) (ne : d ≠ 0) (n : ℕ) :
    (L).pairing.pair (indicator (line A u)) ((n : ℝ≥0) • indicator (line A b)) =
      min (n : ℝ) (divisor d v : ℝ) := by
  let row : Matrix Unit (Fin 2) (𝓞 K) := Matrix.of fun _ i => ![b 1 (), -b 0 ()] i
  let col : Matrix (Fin 2) Unit (𝓞 K) := Matrix.of fun i _ => ![f () 1, -f () 0] i
  have right : row * col = 1 := by
    have p := congrArg (fun z : Matrix Unit Unit (𝓞 K) => z () ()) left'
    simp [Matrix.mul_apply,Fin.sum_univ_two] at p
    apply Matrix.ext
    intro i j
    simp [row,col,Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination p
  have vanish : row * b = 0 := by
    ext i j
    simp [row,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
  have prod : row * u = d • I₁ := by
    ext i j
    simp [row,Matrix.mul_apply,Fin.sum_univ_two,det]
    ring
  rw [Multiplicity.pair_overlap]
  exact overlap_scalar A v left left' right vanish prod ne n

/-- A scalar primitive column has a nonzero determinant with
every other rational point. -/
theorem cross_ne {x y : ℚ} (ne : x ≠ y) :
    (x.num : 𝓞 K) * (y.den : 𝓞 K) - (x.den : 𝓞 K) * (y.num : 𝓞 K) ≠ 0 := by
  have hh : (x.num : ℚ) * (y.den : ℚ) ≠ (x.den : ℚ) * (y.num : ℚ) := by
    intro eq
    apply ne
    rw [← Rat.num_div_den x,← Rat.num_div_den y]
    exact (div_eq_div_iff (by exact_mod_cast x.den_ne_zero)
      (by exact_mod_cast y.den_ne_zero)).mpr (by rwa [mul_comm (y.num : ℚ)])
  exact sub_ne_zero.mpr (by exact_mod_cast hh)

/-- For rational graphs the determinant is the cross difference
of reduced fractions. -/
theorem graph_contact {x y : ℚ} (ne : x ≠ y) (n : ℕ) :
    (L).pairing.pair (indicator (graph A (x : K)))
      ((n : ℝ≥0) • indicator (graph A (y : K))) =
    min (n : ℝ) (divisor ((x.num : 𝓞 K)*(y.den : 𝓞 K) - (x.den : 𝓞 K)*(y.num : 𝓞 K)) v : ℝ) := by
  obtain ⟨g,left⟩ := primitive (K := K) x
  obtain ⟨f,right⟩ := primitive (K := K) y
  rw [← graph_rat,← graph_rat]
  exact line_contact A v left right (by simp [column,coordinates]) (cross_ne ne) n

end ArithmeticLine
