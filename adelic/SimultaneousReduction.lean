import New.Lift.FiltrationCone.GenericReduction

/-!
# Simultaneous reduction of a finite set of points

At each stage use the same images of all the points. Any subset
may carry the weights. Any unused point can receive the value of
the resulting Harder–Narasimhan filtration. Thus an output from
one evaluation can serve as an input for another.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit Filter ParabolicBundle FiltrationCone
open scoped NNReal

namespace JetGeometry

variable {F J : Type} [Field F] [NumberField F] [Fintype J]

/-- Choose the reduced points before the subset, the evaluation
point, the weights and the representatives of their reductions. -/
theorem simultaneous_reduction (A : FiltrationCone F) (ν : J ↪ OnePoint F) :
    ∃ ρ : ∀ q : Stage F, J ↪ OnePoint 𝔽̄_[q.2.p],
      ∀ {I : Type} [Fintype I] (e : I ↪ J) (s : J), s ∉ Set.range e →
        ∀ {ξ : I → A} {z : I → A.FiltrationsModP},
          (∀ i, Represents (z i) (A.reduce (ξ i))) →
          Represents (fun q => hnFibreInUnit q.1.factorial (e.trans (ρ q)) (z · q) (ρ q s))
            (A.reduce ((hnFiltration (e.trans ν) ξ).fibre (ν s))) := by
  classical
  obtain ⟨γ,a,eq⟩ := exists_smul_eq_map_integer ν
  let μ := ν.trans (MulAction.toPerm γ).toEmbedding
  have integral (j) : μ j = (a j).map (algebraMap _ F) := eq j
  obtain ⟨ρ,nodes⟩ := exists_reduced_markedPoints integral
  refine ⟨ρ,?_⟩
  intro I _ e s off ξ z hz
  have marks (i) : (e.trans μ) i = (a (e i)).map (algebraMap _ F) := integral (e i)
  have eps : ∀ᶠ q in stageUltrafilter F, ∀ i, (e.trans (ρ q)) i =
      (a (e i)).map q.2.toResidue := nodes.mono fun _ h i => h (e i)
  have apart : μ s ∉ Set.range (e.trans μ) := by
    rintro ⟨i,h⟩
    exact off ⟨i,μ.injective h⟩
  obtain ⟨τ,rep,near⟩ := exists_dist_reduce_fibre_hnFiltration_le
    marks eps (integral s) apart ξ hz
  have value : (hnFiltration (e.trans ν) ξ).fibre (ν s) =
      (hnFiltration (e.trans μ) ξ).fibre (μ s) :=
    fibre_hnFiltration_mobius (e.trans μ) ξ (ν s) γ fun _ => rfl
  have same : A.reduce ((hnFiltration (e.trans μ) ξ).fibre (μ s)) = τ := by
    simpa using near
  rw [value,same]
  refine rep.congr ?_
  filter_upwards [nodes] with q h
  rw [h s]

end JetGeometry
