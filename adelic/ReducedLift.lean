import AdicProjection
import SplitRows

/-!
# Comparison of two rows through one reduced flag

Reduce the common lift of a flag inside A ⊕ D.
Every integral row respects the adic part of that flag.
The error in the projected integral depends only on
the index of the row on A ⊕ D.
-/

noncomputable section
open RankModule ValuedModule RealFiltration Matrix
  PlaceModule PlaceModule.IntegralStructure MetricLattice CompleteMetricLattice
  CatZeroCone FiltrationPairing Filter Topology
open scoped RealInnerProductSpace NNReal
namespace JetGeometry

variable {O F R : Type} [CommRing O] [Field F] [Algebra O F] [CommRing R] [Algebra O R]
  {M : RankModule F} {P : PlaceModule R} (L : P.IntegralStructure O M)
  {A D : M.Sub Unit} (h : IsCompl A D)

variable (n : ℕ) [NeZero n]
local notation "G" => (Reduction.app (PlaceModule.IntegralStructure.reduction L n)
  (Sub.directSum A D))
local notation "red" => (PlaceModule.IntegralStructure.reduction L n)
local notation "ι₀" => (Unit ⊕ Unit)

def reducedLift : MetricLatticeHom (M.Sub Unit) (Set.Iic G) where
  toFun S := ⟨(red).app (splitLift A D S),(red).isLax.monotone
    ((splitLift_mono le_top).trans_eq splitLift_top)⟩
  monotone' _ _ le := (red).isLax.monotone (splitLift_mono le)
  map_top' := Subtype.ext (congrArg (red).app splitLift_top)
  val_map S := ((red).dim_app _).trans (splitLift_rank h S)

include h in
theorem reduced_average :
    ((P.adicFiltration O ι₀ n).restrict G).mean = (P.adicFiltration O Unit n).mean := by
  have eq := splitLift_rank h ⊤
  rw [splitLift_top,dim_top,Fintype.card_unit,Nat.cast_one] at eq
  rw [adic_mean,adic_unit_mean L n,eq,mul_one]

variable (S : M.Sub Unit) (x : M.Filtration)
local notation "adic" => (PlaceModule.adicFiltration O ι₀ P n)
local notation "Ξ" => (PlaceModule.adicFiltration O Unit P n)
local notation "f" => (reducedLift L h n)

theorem reduce_through_row {K : ℝ} (p : Matrix Unit ι₀ O)
    (index : (n : ℝ) * (val G - val ((G).map p)) ≤ K)
    (u : MetricLatticeHom (M.Sub Unit) (M.Sub Unit))
    (image : ∀ U, (splitLift A D U).map (p.mapAlgebraMap F) = u U)
    (b : x.IsBounded n) :
    |⟪indicator (f S),(adic).restrict G ∔ x.map f⟫ -
      ⟪indicator ((red).app (u S)),L.reesFiltration (x.map u) n⟫| ≤ 4 * K := by
  let σ : MetricLatticeHom (M.Sub Unit) ((P.adicQuotient O n).Sub Unit) :=
    { toFun := fun T => (red).app (u T)
      monotone' := fun _ _ le => (red).isLax.monotone (u.monotone' le)
      map_top' := by rw [u.map_top',Reduction.app_top]
      val_map := fun T => ((red).dim_app _).trans (u.val_map T) }
  have steps (T : M.Sub Unit) : (f T).val.map p ≤ σ T := by
    have bound := (red).map_app_le p (splitLift A D T)
    rw [image] at bound
    exact bound
  exact adic_projection f σ p index steps (reduced_average L h n) x b S

end JetGeometry
