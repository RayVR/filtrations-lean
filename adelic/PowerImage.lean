import LogImage

/-!
# Counting an image on copies of one subspace

The factor log of the image size uses the ordinary
finite quotient of the ring of integers. It has no
dependence on the choice of adelic model.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  (p : Matrix I J (𝓞 F)) (q : Matrix I H (𝓞 F)) (d : ℕ+)
  (U : A.M.Sub J) (V : A.M.Sub H)
open AdelicModel Tensor MeasureTheory
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)
local notation "r(" k ")" => (reduction L k)
local notation "δ" => (d:𝓞 F)
local notation "Mark" => (Discrete.PartitionProfile × ℝ)
variable {n : ℕ} [NeZero n] (S : A.M.Sub Unit) (p : Matrix I J (𝓞 F))
local notation "Q₀" => (adicQuotient (𝓞 F) P n)
local notation "R₀" => (reduction L n)
local notation "V₀" => (Reduction.app R₀ S)
local notation "Res(" n ")" => (𝓞 F ⧸ (HeightOneSpectrum.asIdeal v)^n)
local notation "mod₀(" n ")" => (Ideal.Quotient.mk ((HeightOneSpectrum.asIdeal v)^n))
local notation "red(" n "," p ")" => (Matrix.map p mod₀(n))

theorem power_count :
    (n:ℝ) * v.logNorm * dim (((V₀).pow J).map p) =
      logImage v p n * dim S := by
  classical
  suffices ∀ s : Finset I, (∀ i ∉ s, ∀ j, p i j ∈ v.asIdeal^n) →
      (n:ℝ) * v.logNorm * dim (((V₀).pow J).map p) = logImage v p n * dim S by
    exact this Finset.univ (by simp)
  intro s
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    intro active
    by_cases zero : ∀ i j, p i j ∈ v.asIdeal^n
    · have e : ∀ i j, p i j - (0 : Matrix I J (𝓞 F)) i j ∈ v.asIdeal^n := by simpa using zero
      rw [quotient_congr A v p e,log_congr v p e,Sub.map_zero,dim_bot,mul_zero]
      simp [logImage,imageCard]
    obtain ⟨i,hi,j,C,B,Y,ci,bj,row,col,other,e⟩ := split_mod v p s active zero
    have residual : (n:ℝ) * v.logNorm * dim (((V₀).pow J).map Y) = logImage v Y n * dim S := by
      apply ih (s.erase i) (Finset.erase_ssubset hi) Y
      intro l off k
      by_cases c : l = i
      · rw [c,row]; exact zero_mem _
      rw [other l (fun h => off (Finset.mem_erase.mpr ⟨c,h⟩))]
      exact zero_mem _
    rw [quotient_congr A v p e,log_congr v p e,
      split_rank _ Y i j C B _ row col ci bj,split_count v Y i j C B _ row col ci bj,
      scalar_fraction,mul_add,residual]
    ring

end HeightGeometry.Tower
