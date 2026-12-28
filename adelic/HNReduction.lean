import UnitDistance
import AdelicFibres

/-!
# Reduction of the whole marked filtration

At a stage with exponent k, multiply the weights by k!, form
the Harder–Narasimhan filtration and divide it by k!. Keep
this point of the bundle cone before any fibre is evaluated.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone CatZeroCone.Ultralimit
open RankModule Filter Topology FiltrationCone
open scoped NNReal

namespace JetGeometry

variable {F I : Type} [Field F] [NumberField F] [Fintype I]

/-- A candidate reduction of the entire marked filtration.
The input contains one representative of each reduced weight. -/
def hnReduction (A : FiltrationCone F) (ρ : ∀ q : Stage F, I ↪ OnePoint 𝔽̄_[q.2.p])
    (z : I → A.FiltrationsModP) :=
  ofFamily (stageUltrafilter F)
    (X := fun q => LimitBundleFiltration (A.fibre q.2.ideal).M.Filtration)
    (fun q => hnInUnit q.1.factorial (ρ q) (z · q))

variable {A : FiltrationCone F} {ν : I ↪ OnePoint F} {a : I → OnePoint (𝓞 F)}
  {ρ : ∀ q : Stage F, I ↪ OnePoint 𝔽̄_[q.2.p]} {x : I → A} {z : I → A.FiltrationsModP}

/-- The sum of the norms of the weights controls the sequence
in the definition of the ultralimit. -/
theorem represents_hnReduction (ρ : ∀ q : Stage F, I ↪ OnePoint 𝔽̄_[q.2.p])
    (rep : ∀ i, Represents (z i) (A.reduce (x i))) :
    Represents (fun q => hnInUnit q.1.factorial (ρ q) (z · q)) (hnReduction A ρ z) := by
  have total : Tendsto (fun q => ∑ i, ‖z i q‖) (stageUltrafilter F) (𝓝 (∑ i, ‖A.reduce (x i)‖)) :=
    tendsto_finsetSum _ fun i _ => (rep i).tendsto_norm
  refine ⟨total.isBoundedUnder_le.mono_le (Eventually.of_forall fun q => ?_),rfl⟩
  exact (norm_in_unit (ρ q) (z · q) .infty q.1.factorial).trans_le
    (norm_hnFibreInUnit_le ..)

variable (marks : ∀ i, ν i = (a i).map (algebraMap _ F))
  (nodes : ∀ᶠ q in stageUltrafilter F, ∀ i, ρ q i = (a i).map q.2.toResidue)
  (rep : ∀ i, Represents (z i) (A.reduce (x i)))
include marks nodes rep

/-- The reduction of any unused integral fibre agrees with the
evaluation of the data that define the candidate. -/
theorem reduce_at_point {s : 𝓞 F} (off : (↑(s : F) : OnePoint F) ∉ Set.range ν) :
    Represents (fun q => hnFibreInUnit q.1.factorial (ρ q) (z · q) (q.2.toResidue s))
      (A.reduce ((hnFiltration ν x).fibre (s : F))) := by
  obtain ⟨τ,limit,near⟩ := exists_dist_reduce_fibre_hnFiltration_le
    (b := .some s) marks nodes rfl off x rep
  have eq : A.reduce ((hnFiltration ν x).fibre (s : F)) = τ := by simpa using near
  rwa [eq]

/-- The norm can be read at any one unused integral fibre. -/
theorem reduced_norm : ‖hnReduction A ρ z‖ = ‖hnFiltration ν x‖ := by
  have inj : Function.Injective (fun s : 𝓞 F => ((s : F) : OnePoint F)) :=
    OnePoint.coe_injective.comp RingOfIntegers.coe_injective
  obtain ⟨s,off⟩ := (inj.tendsto_cofinite.eventually
    (Set.finite_range ν).eventually_cofinite_notMem).exists
  have eq := tendsto_nhds_unique_of_frequently_eq (represents_hnReduction ρ rep).tendsto_norm
    (reduce_at_point marks nodes rep off).tendsto_norm
    (Eventually.of_forall fun _ => norm_in_unit ..).frequently
  rwa [A.isConeEmbedding_reduce.norm_map,norm_fibre] at eq

end JetGeometry
