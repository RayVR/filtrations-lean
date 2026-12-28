import BundleEmbedding

/-!
# Evaluation at a marked point

To compare evaluation and reduction at a given point, approximate
by diagrams that avoid it. The reduction map on whole filtrations
is isometric. The two evaluation maps are contractions. This
removes the restriction at the original marks.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone CatZeroCone.Ultralimit
open RankModule Filter Topology FiltrationCone
open scoped NNReal

namespace JetGeometry

variable {F I : Type} [Field F] [NumberField F] {A : FiltrationCone F} [Fintype I]

/-- Evaluate the scaled representative away from the marks. -/
private theorem evaluate_away {ν : I ↪ OnePoint F} {a : I → OnePoint (𝓞 F)}
    {ρ : ∀ q : Stage F, I ↪ OnePoint 𝔽̄_[q.2.p]} {x : I → A} {z : I → A.FiltrationsModP}
    (marks : ∀ i, ν i = (a i).map (algebraMap _ F))
    (nodes : ∀ᶠ q in stageUltrafilter F, ∀ i, ρ q i = (a i).map q.2.toResidue)
    (rep : ∀ i, Represents (z i) (A.reduce (x i))) (c : ℝ≥0)
    (s : OnePoint (𝓞 F)) (off : s.map (algebraMap _ F) ∉ Set.range ν) :
    Represents (fun q : Stage F =>
      (c • hnInUnit q.1.factorial (ρ q) (z · q)).fibre (s.map q.2.toResidue))
      (A.reduce ((c • hnFiltration ν x).fibre (s.map (algebraMap _ F)))) := by
  obtain ⟨τ,lim,near⟩ := exists_dist_reduce_fibre_hnFiltration_le
    (b := s) marks nodes rfl off x rep
  have eq : A.reduce ((hnFiltration ν x).fibre (s.map (algebraMap _ F))) = τ := by
    simpa using near
  simp only [hnInUnit,fibre_smul,A.isConeEmbedding_reduce.map_smul,eq]
  exact lim.smul c

variable {Ω : LimitBundleFiltration A}
  {Y : Ultralimit (stageUltrafilter F)
    (fun q => LimitBundleFiltration (A.fibre q.2.ideal).M.Filtration)}
  {Z : ∀ q : Stage F, LimitBundleFiltration (A.fibre q.2.ideal).M.Filtration}

/-- Every integral point and infinity are allowed. The assertion
holds for every representative of the reduced bundle filtration. -/
theorem bundle_fibre (graph : (Ω,Y) ∈ closure (reductionPairs A)) (rep : Represents Z Y)
    (s : OnePoint (𝓞 F)) :
    Represents (fun q => (Z q).fibre (s.map q.2.toResidue))
      (A.reduce (Ω.fibre (s.map (algebraMap _ F)))) := by
  have member : Ω ∈ hnClosure A := by
    rw [← integral_density A]
    exact image_closure_subset_closure_image continuous_fst ⟨_,graph,rfl⟩
  let p := s.map (algebraMap _ F)
  let b : A.FiltrationsModP := fun q => (Z q).fibre (s.map q.2.toResidue)
  let B := ofFamily (stageUltrafilter F) b
  have value : Represents b B :=
    ⟨rep.bounded.mono_le (Eventually.of_forall fun _ => norm_fibre_le ..),rfl⟩
  suffices eq : A.reduce (Ω.fibre p) = B by
    change Represents b (A.reduce (Ω.fibre p))
    rwa [eq]
  let inst := (adelic_subcone A).catZeroCone
  obtain ⟨f,⟨iso,onGraph⟩,_⟩ := bundle_embedding A
  have first := (onGraph ⟨Ω,member⟩ Y).mp graph
  apply dist_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε pos => ?_) dist_nonneg
  obtain ⟨J,fin,ν,a,x,c,marks,off,near⟩ := approximate_away A member p (half_pos pos)
  obtain ⟨ρ,nodes⟩ := exists_reduced_markedPoints marks
  let z := fun j => (A.reduce (x j)).out
  have given (j) : Represents (z j) (A.reduce (x j)) := (A.reduce (x j)).represents_out
  let h := c • hnFiltration ν x
  let y := c • hnReduction A ρ z
  have mem : h ∈ hnClosure A := subset_closure ⟨J,fin,ν,x,c,rfl⟩
  have second := (onGraph ⟨h,mem⟩ y).mp
    (subset_closure ⟨J,fin,ν,a,ρ,x,z,c,marks,nodes,given,rfl⟩)
  have close : dist Y y = dist Ω h := by
    rw [← first,← second,iso.isometry.dist_eq]
    rfl
  have loc : dist B (A.reduce (h.fibre p)) ≤ dist Y y := by
    refine le_of_tendsto_of_tendsto'
      (value.tendsto_dist (evaluate_away marks nodes given c s off))
      (rep.tendsto_dist ((represents_hnReduction ρ given).smul c))
      (fun q => dist_fibre_le ..)
  have compare : dist (A.reduce (Ω.fibre p)) (A.reduce (h.fibre p)) ≤ dist Ω h := by
    rw [A.isConeEmbedding_reduce.isometry.dist_eq]
    exact dist_fibre_le ..
  rw [close,dist_comm] at loc
  change dist Ω h < ε/2 at near
  linarith only [dist_triangle (A.reduce (Ω.fibre p)) (A.reduce (h.fibre p)) B,compare,loc,near]

end JetGeometry
