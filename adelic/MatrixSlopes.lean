import SlopeMeans

/-!
# The joint set of global and local matrix values

The table has a coordinate for every labelled matrix.
No assumption on its values is necessary. A finite linear
combination of the differences from that table gives a
relation. Use the bounded relations in the test. This
retains the values on nonsurjective matrices as well.
-/

noncomputable section
open Filter NumberField IsDedekindDomain Discrete ValuedModule Tensor Gaussian
  Gaussian.GaussianRank Gaussian.RankFamily Real Finset
open scoped House

namespace HeightGeometry.Slopes

open Means
variable {K : Type} [Field K] [NumberField K]
local notation "R" => RankFamily K
local notation "L" => smallScaleFilter K
local notation "M" => ((RankFamily K → ℝ) →ₗ[ℝ] ℝ)

/-- The global and local coordinates of the log volumes. -/
inductive MatrixAt (K : Type) [Field K] : Type 1 where
  | global {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (p : κ → Label)
  | prime (𝔭 : HeightOneSpectrum (𝓞 K)) {ρ κ : Type} [Fintype ρ] [Fintype κ]
      (v : Matrix ρ κ (𝓞 (AlgebraicClosure K))) (p : κ → Label)

/-- At each coordinate, take the corresponding slope. -/
def value : MatrixAt K → R → ℝ
  | @MatrixAt.global _ _ _ _ _ _ v p, i => i.rank.dilationSlope i.scale v p
  | @MatrixAt.prime _ _ 𝔭 _ _ _ _ v p, i => (i.rankAt 𝔭).dilationSlope i.scale v p

/-- The coordinates of a family of log volumes. -/
def data (F : LocalLogVolumeFamily K) : MatrixAt K → ℝ
  | @MatrixAt.global _ _ _ _ _ _ v p => F.vol v p
  | @MatrixAt.prime _ _ 𝔭 _ _ _ _ v p => (F.Δ 𝔭).vol v p

/-- Subtract the requested values before taking the real span. -/
def relations (a : MatrixAt K → ℝ) : Submodule ℝ (R → ℝ) :=
  Submodule.span ℝ (Set.range fun m => value m - fun _ => a m)

/-- One integral block plus a list of rotated bounded relations.
The fixed error is independent of the size of the block and the list. -/
def Possible (a : MatrixAt K → ℝ) : Prop :=
  ∀ b, Block K b → ∀ d : List (Relations L (relations a) × List UnitPair),
    ∃ᶠ i in L, -4 ≤ b i + sample rotate Subtype.val d i

omit [NumberField K] in
theorem kernel_iff (a : MatrixAt K → ℝ) {ν : M} (h : (L).IsGeneralizedLimit ν) :
    relations a ≤ ν.ker ↔ ∀ m, ν (value m) = a m := by
  rw [relations,Submodule.span_le]
  constructor
  · intro sub m
    have zero : ν (value m - fun _ => a m) = 0 :=
      LinearMap.mem_ker.mp (sub (Set.mem_range_self m))
    rwa [map_sub,h.map_const,sub_eq_zero] at zero
  rintro eq _ ⟨m,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,h.map_const,eq m,sub_self]

theorem joint (a : MatrixAt K → ℝ) :
    Possible a ↔ ∃ ν : M, Admissible ν ∧ ∀ m, ν (value m) = a m := by
  unfold Possible
  rw [← relations_iff rotate_comm tendsto_rotate block_zero block_add block_comp block_bounded
    (relations a) (by norm_num : (0:ℝ) < 4)]
  exact exists_congr fun ν => and_congr_right fun h => kernel_iff a h.1

end HeightGeometry.Slopes
