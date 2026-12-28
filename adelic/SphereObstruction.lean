import HeightSphere
import UniformObstruction

/-!
# No uniform embedding of the centered unit sphere of height zero in L¹

The statement uses the height relation in the public filtration cone.
It applies to every number field and every model over that field.
-/

noncomputable section
open CatZeroCone ModP ModP.EntropyCone Discrete Discrete.PartitionProfile NumberField FiltrationCone
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Entropy
variable {F : Type} [Field F] [NumberField F] (A : FiltrationCone F)
local notation "at₀(" x ")" => (point A x)
open MeasureTheory

theorem no_uniform_sphere {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : {x : A // IsCentered x ∧ HeightLE (X := A) x 0 ∧ ‖x‖ = 1} → Lp ℝ 1 μ) :
    ¬ IsUniformEmbedding f := by
  refine CutMetric.no_uniform_embedding ?_ f
  intro n hn
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨_,p,_,_,_,e⟩ := unit_graphs A (ZMod 2) (Fin n)
  refine ⟨fun P => ⟨p P,(e P).1,(e P).2.1,(e P).2.2.1⟩,fun P Q => ?_⟩
  simpa only [Fintype.card_fin] using! (e P).2.2.2.2 Q

end HeightGeometry.Entropy
