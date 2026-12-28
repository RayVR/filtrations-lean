import BundleEvaluation

/-!
# One reduction for every evaluation on a finite diagram

Choose the images of a finite set of projective points once.
Place arbitrary weights at any subset. The generic reduction
of every fibre agrees with the fibre of the reduced data in the
unit of the stage, even at a point that carries a weight.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit Filter ParabolicBundle FiltrationCone
open scoped NNReal

namespace JetGeometry

variable {F J : Type} [Field F] [NumberField F] [Fintype J]

/-- The points, subset, target and weights can vary as indicated
by the quantifiers. In particular, s may lie in the image of e. -/
theorem marked_evaluation (A : FiltrationCone F) (ν : J ↪ OnePoint F) :
    ∃ ρ : ∀ q : Stage F, J ↪ OnePoint 𝔽̄_[q.2.p],
      ∀ {I : Type} [Fintype I] (e : I ↪ J) (s : J)
        {ξ : I → A} {z : I → A.FiltrationsModP},
        (∀ i, Represents (z i) (A.reduce (ξ i))) →
        Represents (fun q => hnFibreInUnit q.1.factorial (e.trans (ρ q)) (z · q) (ρ q s))
          (A.reduce ((hnFiltration (e.trans ν) ξ).fibre (ν s))) := by
  classical
  obtain ⟨γ,a,eq⟩ := exists_smul_eq_map_integer ν
  let μ := ν.trans (MulAction.toPerm γ).toEmbedding
  have integral (j) : μ j = (a j).map (algebraMap _ F) := eq j
  obtain ⟨ρ,nodes⟩ := exists_reduced_markedPoints integral
  refine ⟨ρ,?_⟩
  intro I fin e s ξ z hz
  let σ (q : Stage F) := e.trans (ρ q)
  have marks (i) : (e.trans μ) i = (a (e i)).map (algebraMap _ F) := integral (e i)
  have same : ∀ᶠ q in stageUltrafilter F, ∀ i, σ q i =
      (a (e i)).map q.2.toResidue := nodes.mono fun _ h i => h (e i)
  have graph : (hnFiltration (e.trans μ) ξ,hnReduction A σ z) ∈ closure (reductionPairs A) :=
    subset_closure ⟨I,fin,e.trans μ,a ∘ e,σ,ξ,z,1,marks,same,hz,by simp⟩
  have value := bundle_fibre graph (represents_hnReduction σ hz) (a s)
  have transport : (hnFiltration (e.trans ν) ξ).fibre (ν s) =
      (hnFiltration (e.trans μ) ξ).fibre (μ s) :=
    fibre_hnFiltration_mobius (e.trans μ) ξ (ν s) γ fun _ => rfl
  rw [transport,integral]
  refine value.congr ?_
  filter_upwards [nodes] with q good
  rw [good s,hnInUnit,LimitBundleFiltration.fibre_smul]

end JetGeometry
