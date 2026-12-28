import HNReduction

/-!
# A distance bound after passage to a generic prime

Any fixed finite sample stays disjoint from the old marks at
almost all stages. Apply the finite characteristic estimate in
the unit of the stage, then pass through the finite sum.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone CatZeroCone.Ultralimit
open RankModule Filter Topology FiltrationCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I J L : Type} [Field F] [NumberField F] [Fintype I] [Fintype J] [Fintype L]
  {A : FiltrationCone F} {ν : I ↪ OnePoint F} {a : I → OnePoint (𝓞 F)}
  {ρ : ∀ q : Stage F, I ↪ OnePoint 𝔽̄_[q.2.p]} {x : I → A} {z : I → A.FiltrationsModP}
  {μ : L ↪ OnePoint F} {b : L → OnePoint (𝓞 F)}
  {σ : ∀ q : Stage F, L ↪ OnePoint 𝔽̄_[q.2.p]} {y : L → A} {w : L → A.FiltrationsModP}

/-- Enlarge the point set before reduction. The reduced sample is
injective and avoids the specified reductions of the old marks. -/
private theorem sample_apart (marks : ∀ i, ν i = (a i).map (algebraMap _ F))
    (nodes : ∀ᶠ q in stageUltrafilter F, ∀ i, ρ q i = (a i).map q.2.toResidue)
    (s : J ↪ 𝓞 F) (off : ∀ j, ((s j : F) : OnePoint F) ∉ Set.range ν) :
    ∀ᶠ q in stageUltrafilter F,
      (Function.Injective fun j => (q.2.toResidue (s j) : OnePoint 𝔽̄_[q.2.p])) ∧
      ∀ i j, ρ q i ≠ q.2.toResidue (s j) := by
  let u (j : J) := ((s j : F) : OnePoint F)
  have inj : u.Injective := OnePoint.coe_injective.comp
    (RingOfIntegers.coe_injective.comp s.injective)
  let τ : I ⊕ J ↪ OnePoint F :=
    ⟨Sum.elim ν u,ν.injective.sumElim inj fun i j eq => off j ⟨i,eq⟩⟩
  let c := Sum.elim a (fun j => (s j : OnePoint (𝓞 F)))
  have integral (i) : τ i = (c i).map (algebraMap _ F) := Sum.rec marks (fun _ => rfl) i
  obtain ⟨γ,all⟩ := exists_reduced_markedPoints integral
  filter_upwards [nodes,all] with q old good
  have left (i) : γ q (.inl i) = ρ q i := (good _).trans (old i).symm
  have right (j) : γ q (.inr j) = q.2.toResidue (s j) := good _
  refine ⟨fun j k eq => Sum.inr.inj ((γ q).injective ?_),fun i j eq => ?_⟩
  · exact (right j).trans (eq.trans (right k).symm)
  exact Sum.inl_ne_inr ((γ q).injective ((left i).trans (eq.trans (right j).symm)))

variable (marks : ∀ i, ν i = (a i).map (algebraMap _ F))
  (marks' : ∀ i, μ i = (b i).map (algebraMap _ F))
  (nodes : ∀ᶠ q in stageUltrafilter F, ∀ i, ρ q i = (a i).map q.2.toResidue)
  (nodes' : ∀ᶠ q in stageUltrafilter F, ∀ i, σ q i = (b i).map q.2.toResidue)
  (rep : ∀ i, Represents (z i) (A.reduce (x i))) (rep' : ∀ i, Represents (w i) (A.reduce (y i)))

include marks marks' nodes nodes' rep rep'
local notation "D" => dist (hnReduction A ρ z) (hnReduction A σ w)
local notation "d" s:max => dist (LimitBundleFiltration.fibre (hnFiltration ν x) (s : F))
  (LimitBundleFiltration.fibre (hnFiltration μ y) (s : F))

/-- Each unreduced fibre gives a lower bound for the distance
of the two reduced filtrations. -/
theorem reduced_distance_lower {s : 𝓞 F}
    (off : ((s : F) : OnePoint F) ∉ Set.range ν)
    (off' : ((s : F) : OnePoint F) ∉ Set.range μ) : d s ≤ D := by
  have loc := (reduce_at_point marks nodes rep off).tendsto_dist
    (reduce_at_point marks' nodes' rep' off')
  rw [A.isConeEmbedding_reduce.isometry.dist_eq] at loc
  refine le_of_tendsto_of_tendsto' loc
    ((represents_hnReduction ρ rep).tendsto_dist (represents_hnReduction σ rep')) ?_
  intro q
  simpa only [hnInUnit,hnFibreInUnit,fibre_smul] using dist_fibre_le
    (hnInUnit q.1.factorial (ρ q) (z · q)) (hnInUnit q.1.factorial (σ q) (w · q))
    (q.2.toResidue s)

/-- The norm bound survives the change of field. No compatibility
of the two presentations on their common marks is assumed. -/
theorem reduced_distance_sum (s : J ↪ 𝓞 F)
    (off : ∀ j, ((s j : F) : OnePoint F) ∉ Set.range ν)
    (off' : ∀ j, ((s j : F) : OnePoint F) ∉ Set.range μ)
    {t : ℝ≥0} (small : t * Nat.card I ≤ 1 + t) (small' : t * Nat.card L ≤ 1 + t) :
    t * (∑ j, (D - d (s j))) ≤ (∑ i, ‖A.reduce (x i)‖) + ∑ i, ‖A.reduce (y i)‖ := by
  have g := (represents_hnReduction ρ rep).tendsto_dist (represents_hnReduction σ rep')
  have loc (j) : Tendsto (fun q : Stage F =>
      dist (hnFibreInUnit q.1.factorial (ρ q) (z · q) (q.2.toResidue (s j)))
        (hnFibreInUnit q.1.factorial (σ q) (w · q) (q.2.toResidue (s j))))
      (stageUltrafilter F) (𝓝 (d (s j))) := by
    have lim := (reduce_at_point marks nodes rep (off j)).tendsto_dist
      (reduce_at_point marks' nodes' rep' (off' j))
    rwa [A.isConeEmbedding_reduce.isometry.dist_eq] at lim
  have lhs := (tendsto_finsetSum Finset.univ fun j _ => g.sub (loc j)).const_mul (t : ℝ)
  have rhs := (tendsto_finsetSum Finset.univ fun i _ => (rep i).tendsto_norm).add
    (tendsto_finsetSum Finset.univ fun i _ => (rep' i).tendsto_norm)
  refine le_of_tendsto_of_tendsto lhs rhs ?_
  filter_upwards [sample_apart marks nodes s off,sample_apart marks' nodes' s off'] with q h k
  let p : J ↪ OnePoint 𝔽̄_[q.2.p] := ⟨_,h.1⟩
  exact unit_distance_bound (μ := p) (NNReal.factorial_pos q.1)
    (z · q) (w · q) h.2 k.2 small small'

end JetGeometry
