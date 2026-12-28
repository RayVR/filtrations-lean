import ReserveCut

/-!
# Countably many rational pencils of prescribed widths

A single binary change of complements suffices. Cut its
copy into bands of the required widths. The part outside
each band belongs to the fixed summand of that pencil.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)
open MetricLattice CompleteMetricLattice
local notation "L" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 0))
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 1))
local notation "F₀(" w "," b ")" => (RealFiltration.step (GaussianModel.filtration X.toGaussianModel w) b)
local notation "parts(" S "," P "," Q ")" => (S ⊓ P ⊔ S ⊓ Q)

theorem independent_pencils :
    ∃ (ε : ℝ) (B : X.M.Sub Unit), 0 < ε ∧ IsDefinableFrom X.steps B ∧
    ∃ E₀ G₀ A₀ C₀ D₀ : X.M.Sub Unit,
      IsDefinableFrom X.steps E₀ ∧ IsDefinableFrom X.steps G₀ ∧ IsCompl E₀ G₀ ∧
      B ≤ G₀ ∧ IsDefinableFrom X.steps A₀ ∧ IsDefinableFrom X.steps C₀ ∧
      IsDefinableFrom X.steps D₀ ∧ IsCompl A₀ D₀ ∧ IsCompl A₀ C₀ ∧ C₀ ⊔ D₀ ≤ E₀ ∧
      0 < dim C₀ - dim (C₀ ⊓ D₀) ∧ (∃ Z : X.M.Sub Unit, IsCompl Z B) ∧
    ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
      (∀ n, ∑ i ∈ Finset.range n, a i < ε) →
    ∃ A C D E G : ℕ → X.M.Sub Unit, (∀ i, IsDefinableFrom X.steps (E i)) ∧
      (∀ i, IsDefinableFrom X.steps (G i)) ∧ (∀ i, IsCompl (E i) (G i)) ∧
      (∀ i j, i ≠ j → E j ≤ G i) ∧ (∀ i, E i ≤ G₀) ∧
      (∀ i, IsDefinableFrom X.steps (A i)) ∧ (∀ i, IsDefinableFrom X.steps (C i)) ∧
      (∀ i, IsDefinableFrom X.steps (D i)) ∧
      (∀ i, IsCompl (A i) (D i)) ∧ (∀ i, IsCompl (A i) (C i)) ∧
      (∀ i, C i ⊔ D i ≤ E i) ∧ (∀ i, B = D i ⊔ B ⊓ G i) ∧
      ∀ i, dim (C i) - dim (C i ⊓ D i) = a i := by
  obtain ⟨A,C,D,w,b,ha,hc,hd,h,g,pos,hit⟩ := positive_section X
  have definable {S : X.M.Sub Unit} (hs : IsDefinableFrom X.steps S) :
      IsDefinableFrom X.steps ((R).app S) := hs.app _ (X.smul_mem_steps _)
  obtain ⟨t,pt',wide,hp',E₀,A₀,C₀,D₀,he₀,sep,ha₀,hc₀,hd₀,h₀,g₀,sub,price⟩ :=
    reserve_cut X ha hc hd h g pos (section_width_pos X hit)
  let G₀ := (L).app F₀(w,t)
  obtain ⟨u,opp⟩ := profile_opposite X.toGaussianModel w
  obtain ⟨opposite,parts⟩ := copy_split X _ _ X.inner_copy_filtration opp pt'
  have dual := restricted_compl opposite (copied_complement X (Symmetry.copy 1) h)
    (parts A) (parts D)
  refine ⟨_,(R).app D ⊓ G₀,wide,(definable hd).inf hp',E₀,G₀,A₀,C₀,D₀,he₀,hp',sep,
    inf_le_right,ha₀,hc₀,hd₀,h₀,g₀,sub,price,⟨_,dual⟩,?_⟩
  intro a hp budget
  obtain ⟨E,G,he,hg,separate,rest,inside,split,eq⟩ := independent_bands X pt' a hp budget
  have cut (i : ℕ) : (R).app D ⊓ G₀ = (R).app D ⊓ E i ⊔ (R).app D ⊓ G₀ ⊓ G i := by
    have law := congrArg (fun S => S ⊓ G₀) (split D i)
    have inc : (R).app D ⊓ E i ≤ G₀ := inf_le_right.trans (inside i)
    simpa only [sup_inf_assoc_of_le _ inc,inf_right_comm ((R).app D) (G i) G₀] using law
  refine ⟨fun i => (R).app A ⊓ E i ⊔ G i,fun i => (R).app C ⊓ E i,
    fun i => (R).app D ⊓ E i,E,G,he,hg,separate,rest,inside,
    fun i => ((definable ha).inf (he i)).sup (hg i),fun i => (definable hc).inf (he i),
    fun i => (definable hd).inf (he i),
    fun i => restricted_compl (separate i) (copied_complement X (Symmetry.copy 1) h)
      (split A i) (split D i),
    fun i => restricted_compl (separate i) (copied_complement X (Symmetry.copy 1) g)
      (split A i) (split C i),fun _ => sup_le inf_le_right inf_le_right,cut,?_⟩
  intro i
  have same : (R).app C ⊓ E i ⊓ ((R).app D ⊓ E i) = (R).app (C ⊓ D) ⊓ E i := by
    rw [Hom.app_inf,inf_inf_inf_comm,inf_idem]
  rw [same]
  exact eq i

end JetGeometry
