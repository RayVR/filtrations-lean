import MarkedEqualities
import FieldFromMarks

/-!
# Joint recovery of the field and the marked cone

Keep an unstructured set of points, an unstructured set of
weights and the equalities of marked norms with norms of
single weights. The binary block supplies one normalization.
The two sets may change by arbitrary bijections.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

open scoped Matrix
open Discrete Discrete.PartitionProfile CatZeroCone.Ultralimit

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {A : FiltrationCone F} {B : FiltrationCone E}

theorem onto_from_norms {L : Type} [Infinite L] {p : L ↪ OnePoint F} {q : L ↪ OnePoint E}
    (f : A ≃ B)
    (same : ∀ {I : Type} [Fintype I] (e : I ↪ L) (z : I → A),
      ‖hnFiltration (e.trans q) (f ∘ z)‖^2 = ‖hnFiltration (e.trans p) z‖^2) :
    letI := (adelic_subcone A).catZeroCone
    ∃ g : hnClosure A → LimitBundleFiltration B, IsConeEmbedding g ∧
      Set.range g = hnClosure B ∧
      ∀ x : hnClosure A, (∀ i, (g x).fibre (q i) = f (x.val.fibre (p i))) ∧
        (∀ D, (g x).DegreeLE D ↔ x.val.DegreeLE D) ∧
        (∀ i v, localParabolicDegree (q i) (f v) (g x) = localParabolicDegree (p i) v x.val) := by
  let ia := (adelic_subcone A).catZeroCone
  let ib := (adelic_subcone B).catZeroCone
  have back {I : Type} [Fintype I] (e : I ↪ L) (z : I → B) :
      ‖hnFiltration (e.trans p) (f.symm ∘ z)‖^2 = ‖hnFiltration (e.trans q) z‖^2 := by
    rw [← same e]
    have eq : f ∘ (f.symm ∘ z) = z := funext fun i => f.apply_symm_apply (z i)
    rw [eq]
  obtain ⟨g,⟨iso,graph⟩,_⟩ := cone_from_norms same
  obtain ⟨h,⟨_,inv⟩,_⟩ := cone_from_norms back
  refine ⟨g,iso,Set.Subset.antisymm ?_ ?_,fun x => ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ((graph x _).mp rfl).1
  · intro y hy
    let v : hnClosure B := ⟨y,hy⟩
    obtain ⟨mem,eq⟩ := (inv v _).mp rfl
    refine ⟨⟨h v,mem⟩,(graph _ _).mpr ⟨hy,fun i => ?_⟩⟩
    exact (congrArg f (eq i) |>.trans (f.apply_symm_apply _)).symm
  obtain ⟨hy,eq⟩ := (graph x _).mp rfl
  exact ⟨eq,degree_from_norms same x.property hy eq,local_from_norms same x.property hy eq⟩

local notation "T" => Option (Fin 2)
local notation "Q" => (T ⊕ Unit)

/-- The field does not need a scale normalization. Equalities
of four-mark lengths against single weights already suffice. -/
theorem field_from_equalities [DecidableEq F] [DecidableEq E]
    (σ : OnePoint F ≃ OnePoint E) (f : A ≃ B)
    (test : ∀ (e : Q ↪ OnePoint F) (z : Q → A) (u : A),
      ‖hnFiltration e z‖ = ‖u‖ →
      ‖hnFiltration (e.trans σ.toEmbedding) (f ∘ z)‖ = ‖f u‖) :
    ∃ (γ : GL (Fin 2) E) (φ : F ≃+* E), ∀ s, γ • σ s = OnePoint.map φ s := by
  have rel : ∀ ν μ : Q ↪ OnePoint F,
      (∀ z : Q → A, (∀ i, ∃ b, HeightLE (z i) b) →
        ‖hnFiltration ν z‖^2 = ‖hnFiltration μ z‖^2) →
      ∀ w : Q → B, (∀ i, ∃ b, HeightLE (w i) b) →
        ‖hnFiltration (ν.trans σ.toEmbedding) w‖^2 = ‖hnFiltration (μ.trans σ.toEmbedding) w‖^2 := by
    intro ν μ eq w _
    obtain ⟨g,act⟩ := (four_marks A _ _).mp eq
    let z := f.symm ∘ w
    let u := (hnFiltration μ z).fibre .infty
    have len : ‖hnFiltration μ z‖ = ‖u‖ := (norm_fibre ..).symm
    have comp : f ∘ z = w := funext fun i => f.apply_symm_apply _
    have result := (test ν z u ((hn_norm_projective ν μ z g act).trans len)).trans
      (test μ z u len).symm
    rw [comp] at result
    rw [result]
  obtain ⟨γ,φ,eq⟩ := (field_from_marks A B σ.toEmbedding).mp rel
  have onto : Function.Surjective φ := by
    intro y
    obtain ⟨s,hs⟩ := σ.surjective (γ⁻¹ • (y : OnePoint E))
    have hy : OnePoint.map φ s = (y : OnePoint E) := by
      rw [← eq,Equiv.toEmbedding_apply,hs,smul_inv_smul]
    cases s with
    | infty => exact (OnePoint.coe_ne_infty _ hy.symm).elim
    | coe x => exact ⟨x,OnePoint.coe_injective hy⟩
  exact ⟨γ,RingEquiv.ofBijective φ ⟨φ.injective,onto⟩,eq⟩

/-- In the public model the norm of the binary profile is fixed. -/
theorem block_normalization (A : FiltrationCone F) :
    ‖(ofConst (hyperfilter ℕ) (A.filtration (Discrete.PartitionProfile.block 1 {(2,0)})) : A)‖^2 = Real.log 2 := by
  rw [isConeEmbedding_ofConst.norm_map]
  exact A.norm_sq_eq

local notation "U" => (ofConst (hyperfilter ℕ) (A.filtration
  (Discrete.PartitionProfile.block 1 {(2,0)})) : A)
local notation "V" => (ofConst (hyperfilter ℕ) (B.filtration
  (Discrete.PartitionProfile.block 1 {(2,0)})) : B)

private theorem binary_norms (f : A ≃ B) (binary : f U = V) :
    0 < ‖U‖ ∧ ‖f U‖ = ‖U‖ := by
  have pos : 0 < ‖U‖ := by
    have log := Real.log_pos (by norm_num : (1:ℝ) < 2)
    nlinarith only [block_normalization A,log,CatZeroCone.norm_nonneg U]
  have unit : ‖f U‖ = ‖U‖ := by
    rw [binary,← sq_eq_sq₀ (CatZeroCone.norm_nonneg _) (CatZeroCone.norm_nonneg _),
      block_normalization,block_normalization]
  exact ⟨pos,unit⟩

/-- A distinguished binary block removes the last scalar.
The induced cone map is onto. No inverse condition on the
comparison tests is required. -/
theorem comparison_geometry [DecidableEq F] [DecidableEq E]
    (σ : OnePoint F ≃ OnePoint E) (f : A ≃ B) (binary : f U = V)
    (test : ∀ {I : Type} [Fintype I] (e : I ↪ OnePoint F) (z : I → A) (u : A),
      ‖hnFiltration e z‖ = ‖u‖ →
      ‖hnFiltration (e.trans σ.toEmbedding) (f ∘ z)‖ = ‖f u‖) :
    letI := (adelic_subcone A).catZeroCone
    (∃ (γ : GL (Fin 2) E) (φ : F ≃+* E), ∀ s, γ • σ s = OnePoint.map φ s) ∧
    IsConeEmbedding f ∧
    ∃ g : hnClosure A → LimitBundleFiltration B, IsConeEmbedding g ∧
      Set.range g = hnClosure B ∧
      ∀ x : hnClosure A, (∀ i, (g x).fibre (σ i) = f (x.val.fibre i)) ∧
        (∀ D, (g x).DegreeLE D ↔ x.val.DegreeLE D) ∧
        (∀ i v, localParabolicDegree (σ i) (f v) (g x) = localParabolicDegree i v x.val) := by
  let ia := (adelic_subcone A).catZeroCone
  obtain ⟨pos,unit⟩ := binary_norms f binary
  let p := Function.Embedding.refl (OnePoint F)
  have same {I : Type} [Fintype I] (e : I ↪ OnePoint F) (z : I → A) :
      ‖hnFiltration (e.trans σ.toEmbedding) (f ∘ z)‖^2 = ‖hnFiltration (e.trans p) z‖^2 :=
    calibrated_norms (f := (f : A → B)) (p := p) (q := σ.toEmbedding) (a := U)
      (fun v w u h => test v w u h) pos unit e z
  refine ⟨field_from_equalities σ f test,weights_from_norms (p := p)
    (q := σ.toEmbedding) same,?_⟩
  exact onto_from_norms (p := p) (q := σ.toEmbedding) f same

end JetGeometry
