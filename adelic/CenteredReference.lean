import OppositeReferences
import CenteredRigidity

/-!
# The reference gives zero on the entire centered cone

The relabelling agrees with the second copy on every original
profile point. The marked norms extend this identity to every
centered weight. The first copy supplies the reference.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open IsDedekindDomain Finset
open scoped House
local notation "U" => (hyperfilter ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))
open MetricLattice CompleteMetricLattice
open Multiplicity (represents_indicators)
local notation "pt(" G ")" => (ofFamily U (fun k => indicator (G k)) : X)
local notation "join(" G "," s ")" => (ofFamily U
  (fun k => indicator (Finset.sup s (fun i => G i k))) : X)
open HeightGeometry
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "ref(" B ")" => (ofConst U (indicator B) : X)
open scoped fwdDiff
local notation "L" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 0))
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 1))
local notation "act" => (fun f : ℕ → X.M.Hom X.M => Ultralimit.map
  (𝒰 := hyperfilter ℕ) (fun k => RealFiltration.map
    (ValuedModule.Reduction.subspaceHom (ι := Unit) (ValuedModule.Hom.toReduction (f k)))))
local notation "even" => (act (fun _ => L))
local notation "cp(" B ")" => (Reduction.app (Hom.toReduction L) B)
local notation "pull(" σ ")" => (Equiv.symm (relabelEquiv X σ))
local notation "oddCopy" => (act (fun _ => R))
local notation "back(" B ")" => (RealFiltration.shift (indicator B) (-1))
local notation "inverseRef(" B ")" => (ofConst U back(B) : X)

theorem centered_copy {σ : ℕ → LocalPerm} (original :
    (∀ w : X.M.Filtration, relabelEquiv X σ (ofConst U w) = oddCopy (ofConst U w)))
    (x : X) [IsCentered x] : relabelEquiv X σ x = oddCopy x := by
  let f : X → X := pull(σ) ∘ oddCopy
  have base (u : PartitionProfile) :
      f (ofConst U (X.filtration u)) = ofConst U (X.filtration u) := by
    exact (relabelEquiv X σ).symm_apply_eq.mpr (original (X.filtration u)).symm
  have same {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (z : I → X) :
      ‖hnFiltration ν (f ∘ z)‖ = ‖hnFiltration ν z‖ := by
    let inv := fun k => X.action (Symmetry.ofLocalPerm (σ⁻¹ k))
    exact (actions_marked inv ν (oddCopy ∘ z)).trans (actions_marked (fun _ => R) ν z)
  exact ((relabelEquiv X σ).symm_apply_eq.mp (fixes_centered (e := f) base same x)).symm

theorem centered_zero {A B : X.M.Sub Unit} (h : IsCompl A B)
    {σ : ℕ → LocalPerm} (original :
    (∀ w : X.M.Filtration, relabelEquiv X σ (ofConst U w) = oddCopy (ofConst U w)))
    (x : X) [IsCentered x] (v : V) (t : ℝ≥0) :
    contact v x (pull(σ) ref(cp(B))) t = 0 := by
  rw [← relabel_contact σ,Equiv.apply_symm_apply,centered_copy original,other_copy_zero h]

end JetGeometry
