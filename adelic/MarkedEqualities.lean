import ChordScale
import LocalFromNorms

/-!
# Comparisons to a single weight suffice

The only tests ask whether the norm of a marked filtration
equals the norm of one weight. The map may preserve this
relation in just one direction. An additional measurement on
one nonzero weight fixes the scale.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F E L : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Infinite L]
    {A : FiltrationCone F} {B : FiltrationCone E}
    {p : L ↪ OnePoint F} {q : L ↪ OnePoint E} {f : A → B}
    (test : ∀ {I : Type} [Fintype I] (e : I ↪ L) (z : I → A) (u : A),
      ‖hnFiltration (e.trans p) z‖ = ‖u‖ →
      ‖hnFiltration (e.trans q) (f ∘ z)‖ = ‖f u‖)

include test

theorem marked_scale : ∃ c : ℝ, 0 ≤ c ∧ (∀ x, ‖f x‖ = ‖x‖ * c) ∧
    ∀ {I : Type} [Fintype I] (e : I ↪ L) (z : I → A),
      ‖hnFiltration (e.trans q) (f ∘ z)‖ = ‖hnFiltration (e.trans p) z‖ * c := by
  let v : Fin 2 ↪ L := Fin.valEmbedding.trans (Infinite.natEmbedding L)
  have add (x y z : A) (eq : ‖x ∔ y‖ = ‖z‖) : ‖f x ∔ f y‖ = ‖f z‖ := by
    have old : ‖hnFiltration (v.trans p) ![x,y]‖ = ‖z‖ := by
      rw [hnFiltration_fin_two,norm_const]
      exact eq
    have h := test v _ z old
    rw [hnFiltration_fin_two,norm_const] at h
    exact h
  obtain ⟨u,_,norm,_,_⟩ := unit_chords A 0 ⟨le_rfl,by norm_num⟩
  have all := chord_scale add (unit_chords A) u norm
  refine ⟨‖f u‖,CatZeroCone.norm_nonneg _,all,fun e z => ?_⟩
  let c : ℝ≥0 := ⟨‖hnFiltration (e.trans p) z‖,CatZeroCone.norm_nonneg _⟩
  have eq : ‖hnFiltration (e.trans p) z‖ = ‖c • u‖ := by
    rw [CatZeroCone.norm_smul,norm,mul_one]
    rfl
  rw [test e z _ eq,all,← eq]

theorem calibrated_norms {a : A} (nonzero : 0 < ‖a‖) (unit : ‖f a‖ = ‖a‖)
    {I : Type} [Fintype I] (e : I ↪ L) (z : I → A) :
    ‖hnFiltration (e.trans q) (f ∘ z)‖^2 = ‖hnFiltration (e.trans p) z‖^2 := by
  obtain ⟨c,_,scale,marks⟩ := marked_scale test
  have h : c = 1 := mul_left_cancel₀ nonzero.ne'
    ((scale a).symm.trans (unit.trans (mul_one _).symm))
  rw [marks,h,mul_one]

/-- This recovers the two cone metrics, the values at every
observed point, the global degree and the local degree
in each observed direction. -/
theorem reconstruction_from_equalities {a : A} (nonzero : 0 < ‖a‖) (unit : ‖f a‖ = ‖a‖) :
    letI := (adelic_subcone A).catZeroCone
    IsConeEmbedding f ∧
    ∃! g : hnClosure A → LimitBundleFiltration B, IsConeEmbedding g ∧
      ∀ x : hnClosure A, g x ∈ hnClosure B ∧
        (∀ i, (g x).fibre (q i) = f (x.val.fibre (p i))) ∧
        (∀ D, (g x).DegreeLE D ↔ x.val.DegreeLE D) ∧
        (∀ i v, localParabolicDegree (q i) (f v) (g x) =
          localParabolicDegree (p i) v x.val) := by
  let inst := (adelic_subcone A).catZeroCone
  have same {I : Type} [Fintype I] (e : I ↪ L) (z : I → A) :=
    calibrated_norms test nonzero unit e z
  obtain ⟨g,⟨iso,graph⟩,_⟩ := cone_from_norms same
  refine ⟨weights_from_norms same,g,⟨iso,fun x => ?_⟩,fun k hk => ?_⟩
  · obtain ⟨hy,eq⟩ := (graph x _).mp rfl
    exact ⟨hy,eq,degree_from_norms same x.property hy eq,local_from_norms same x.property hy eq⟩
  exact funext fun x => ((graph x _).mpr ⟨(hk.2 x).1,(hk.2 x).2.1⟩).symm

end JetGeometry
