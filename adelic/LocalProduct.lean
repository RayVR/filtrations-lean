import PairingProduct
import DegreeProduct

/-!
# The product formula for parabolic degrees

Both coordinates commute with moving evaluation. At a fixed mark,
the degree of contact sums over the two coordinates. The same
identity holds for each finite set of marks after subtraction
of the global degree.
-/

noncomputable section
open ParabolicBundle RankModule LimitBundleFiltration WeightCone
  CatZeroCone CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

theorem singularPart_natural {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']
    {f : Ultrapower (RealFiltration L) → Ultrapower (RealFiltration L')}
    (contract : IsNormPreservingContraction f)
    (reg : ∀ x, boundedPart (f x) = f (boundedPart x)) (x : Ultrapower (RealFiltration L)) :
    singularPart (f x) = f (singularPart x) := by
  have zero : f 0 = 0 := CatZeroCone.norm_eq_zero.mp
    ((contract.map_norm _).trans CatZeroCone.norm_zero)
  have h := pow_le_pow_left₀ dist_nonneg (contract.dist_le x (singularPart x)) 2
  rw [parts_distance,reg,reg,boundedPart_singularPart,zero,
    singularPart_eq_self (show boundedPart (f (singularPart x)) = 0 by
      rw [reg,boundedPart_singularPart,zero]),← CatZeroCone.norm_def,contract.map_norm,
    parts_distance x,boundedPart_singularPart,singularPart_fixed,dist_self,
    ← CatZeroCone.norm_def] at h
  apply dist_eq_zero.mp
  nlinarith only [h]

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
local notation "W" => Ultrapower M.Filtration
local notation "B" => LimitBundleFiltration W

theorem singularPart_moving (Ω : B) (s : ℕ → OnePoint K) :
    singularPart (movingFibre s Ω) = movingFibre s (singularPart Ω) :=
  singularPart_natural (moving_contraction s) (fun x => boundedPart_moving x s) Ω

theorem singularPart_fibre (Ω : B) (s : OnePoint K) :
    singularPart (Ω.fibre s) = LimitBundleFiltration.fibre (X := W) (singularPart Ω) s := by
  simpa only [moving_constant] using singularPart_moving Ω (fun _ => s)

theorem singularPart_const (z : W) :
    singularPart (const z) = const (singularPart z) := by
  have h := (parts_onto (x := const (boundedPart z)) (y := const (singularPart z))
    (by rw [boundedPart_const,boundedPart_fixed])
    (by rw [boundedPart_const,boundedPart_singularPart,const_zero])).2
  rwa [← const_coneAdd,← parts_sum] at h

theorem local_degree_product (Ω : B) (s : OnePoint K) (z : W) :
    localParabolicDegree s z Ω =
      localParabolicDegree s (boundedPart z) (boundedPart Ω) +
      localParabolicDegree s (singularPart z) (singularPart Ω) := by
  have eq := local_pairing_product (localPairing s) (scale_pos W) Ω (const z)
  rw [boundedPart_const,singularPart_const] at eq
  unfold localParabolicDegree
  exact eq

theorem parabolic_degree_product {Ω : B} (finite : Ω.HasFiniteDegree)
    {I : Type} [Fintype I] (ν : I ↪ OnePoint K) (z : I → W) :
    parabolicDegree ν z Ω =
      parabolicDegree ν (fun i => boundedPart (z i)) (boundedPart Ω) +
      parabolicDegree ν (fun i => singularPart (z i)) (singularPart Ω) := by
  unfold ParabolicBundle.parabolicDegree
  rw [(degree_product finite).2.2]
  have sum := Finset.sum_congr (s₂ := Finset.univ) rfl
    (fun i _ => local_degree_product Ω (ν i) (z i))
  rw [sum,Finset.sum_add_distrib]
  ring

end JetGeometry
