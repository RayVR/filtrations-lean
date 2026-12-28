import ConstantInputs
import GapBounds

/-!
# The price of a product of inputs

The product formula prices the rows of the equation matrix.
A row for each input accounts for intersection with the unit
ball. At scale zero, all the latter rows can be omitted.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter Topology
  Discrete Discrete.PartitionProfile Gaussian MeasureTheory ProbabilityTheory
open scoped NNReal House
namespace HeightGeometry.Scales
open Gaussian.ConvexLogVolume PlaceModule MetricLattice ValuedLattice
variable {I J K : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]
  (F : LocalLogVolumeFamily K) (p : Matrix I J (𝓞 K)) (s : J → Label) (t : I → Label)
  (D : Finset (HeightOneSpectrum (𝓞 K)))
local notation "Cl" => (𝓞 (AlgebraicClosure K))
local notation "K₀(" p ")" => (Matrix.mapAlgebraMap K p)
local notation "L₀(" p ")" => (Matrix.mapAlgebraMap Cl p)
local notation "main(" F ")" => (GaussianLogVolume.toConvexLogVolume
  (LocalLogVolumeFamily.toGaussianLogVolume F))
local notation "loc(" F "," w ")" => (LocalLogVolumeFamily.Δ F w)
local notation "wt(" w ")" => (HeightOneSpectrum.normalizedLogNorm w)
local notation "box₀(" H "," s ")" => (Sub.box (ConvexLogVolume.lattice H ∘ s))
local notation "cap(" H "," s ")" => (PlaceModule.ball (ConvexLogVolume.placeModule H) 0 J ⊓ box₀(H,s))
local notation "cost(" H "," p "," s "," t ")" =>
  (Sub.conditions cap(H,s) p box₀(H,t))
local notation "post(" H "," p "," s ")" =>
  (LogVolume.vol (ConvexLogVolume.toLogVolume H) (Matrix.bordered p) (Sum.elim 0 s) -
    ∑ j, Prod.snd (s j))
local notation "both(" p ")" => (Matrix.fromRows 1 p)
local notation "scalar(" s ")" => (fun j : J => ((0,min (0:ℝ) (Prod.snd (s j))) : Label))
local notation "debt(" F "," s "," t ")" =>
  (∑ w ∈ D, wt(w) * (cost(main(F),K₀(p),s,t) - cost(loc(F,w),L₀(p),s,t)))
local notation "extra" => ((Fintype.card J : ℝ) * Real.log 2)
local notation "charge" => (Matrix.hadamardSize p)

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
theorem bordered_loss (y : J ⊕ I → Label) :
    (∑ w ∈ D, wt(w) * (F.vol (K₀(p)).bordered y - (F.Δ w).vol (L₀(p)).bordered y)) ∈
      Set.Icc 0 charge := by
  simpa [fromCols_map] using! F.sum_loss_mem_Icc D p.bordered_mulVec_surjective y

theorem general_loss : debt(F,s,t) ≤ extra + charge := by
  have e (w : HeightOneSpectrum (𝓞 K)) :
      cost(main(F),K₀(p),s,t) - cost(loc(F,w),L₀(p),s,t) =
      (F.vol (K₀(both(p))).bordered (0 ⊕ᵥ (s ⊕ᵥ t)) -
        (F.Δ w).vol (L₀(both(p))).bordered (0 ⊕ᵥ (s ⊕ᵥ t))) -
      (F.vol (K₀((1 : Matrix J J (𝓞 K)))).bordered (0 ⊕ᵥ s) -
        (F.Δ w).vol (L₀((1 : Matrix J J (𝓞 K)))).bordered (0 ⊕ᵥ s)) := by
    rw [priced_meet,priced_meet]
    simp [fromRows_map]
    ring
  simp_rw [e,mul_sub]
  rw [Finset.sum_sub_distrib]
  have h := (bordered_loss F both(p) D (0 ⊕ᵥ (s ⊕ᵥ t))).2
  rw [hadamardSize_fromRows,hadamardSize_one] at h
  simpa only [mul_sub] using! (sub_le_self _ (bordered_loss F (1 : Matrix J J (𝓞 K)) D (0 ⊕ᵥ s)).1).trans h

omit [DecidableEq J] in
theorem zero_loss : debt(F,(path s 0),t) ≤ charge := by
  simp_rw [priced_zero,sub_sub_sub_cancel_right]
  exact (bordered_loss F p D (scalar(s) ⊕ᵥ t)).2

end HeightGeometry.Scales
