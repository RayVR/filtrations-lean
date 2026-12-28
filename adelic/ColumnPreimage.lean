import ColumnSeparation
import ColumnChoices

/-!
# The exact relative preimage of a generated subspace

Intersect the domain with the preimage in one direction.
The resulting support is the smaller of the domain weight
and the price. The two covers come from the sets above
and below that price.
-/

noncomputable section
open Set Matrix ValuedModule MetricLattice ValuedLattice
namespace HeightGeometry.Columns
variable {K R I : Type} [Field K] [Fintype R] {M : ValuedModule K}
  {v : I → Matrix R Unit K} {U : I → M.Sub Unit} {B : M.Sub R}
  {A C : M.Sub Unit} {i : I}
open MeasureTheory HeightGeometry.Joins HeightGeometry.Bases
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {Ω J : Type} [Nonempty Ω] [MeasurableSpace Ω] {r : Ω → E →ₗ[ℝ] ℝ}
  {P : Measure Ω} {u : E → M.Sub Unit} {X : J → Ω → ℝ}
  (ir : ∀ x, Integrable (fun ω => r ω x) P)
  (values : Values u r P) (closed : ∀ f, Selection X f → Polyhedral r f)
variable [Fintype I] {F : I → Ω → ℝ} {g : Ω → ℝ}

include ir values closed

theorem price_preimage (gen : Generates v U B) (ne : v i ≠ 0)
    (sel : ∀ j, Selection X (F j)) (rep : ∀ j, Represents u r (F j) (U j))
    (sg : Selection X g) (ha : Represents u r g A) :
    Represents u r (fun ω => min (price K v i (fun j => F j ω)) (g ω))
      (A.infComap (v i) B) := by
  classical
  let p (ω : Ω) := price K v i (fun j => F j ω)
  obtain ⟨Q,hq⟩ := (closed _ ((price_selection (K := K) ne sel).min sg)).exists_rep u
  let S := {s : Finset I // s.Nonempty}
  suffices eq : Q = A.infComap (v i) B by rwa [← eq]
  apply le_antisymm
  · let low (s : S) (a : Ω) := s.val.inf' s.property (fun j => F j a)
    let D (s : S) := (s.val.inf' s.property U) ⊓ A
    have rs (s : S) : Represents u r (fun a => min (low s a) (g a)) (D s) :=
      meet_rep ir values closed (Selection.inf (F := F) s.property (fun j _ => sel j)) sg
        (inf_rep ir values closed s.property (fun j _ => sel j) (fun j _ => rep j)) ha
    apply cover_below values hq rs
    intro a
    let s := Finset.univ.filter (fun j => p a ≤ F j a)
    have sn : s.Nonempty := by
      by_contra bad
      have e : {j | p a ≤ F j a} = ∅ := by
        ext j
        exact iff_of_false (fun h => bad ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
          (Set.notMem_empty _)
      have mem : v i ∈ Submodule.span K (v '' {j | p a ≤ F j a}) :=
        price_attained K v i (fun j => F j a)
      rw [e,image_empty,Submodule.span_empty,Submodule.mem_bot] at mem
      exact ne mem
    refine ⟨⟨s,sn⟩,price_lower gen (price_attained K v i (fun j => F j a)) ?_,?_⟩
    · intro j hj
      exact Finset.inf'_le U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    exact min_le_min (Finset.le_inf' sn _ (fun _ e => (Finset.mem_filter.mp e).2)) le_rfl
  let high (s : S) (a : Ω) := s.val.sup' s.property (fun j => F j a)
  let D (s : S) := (s.val.sup' s.property U) ⊓ A
  have ss (s : S) : Selection X (high s) :=
    Selection.sup (F := F) s.property (fun j _ => sel j)
  have rs (s : S) : Represents u r (fun a => min (high s a) (g a)) (D s) :=
    meet_rep ir values closed (ss s) sg
      (sup_rep (B := U) (F := F) s.property (fun j _ => rep j)) ha
  apply cover_above ir values closed hq (fun s => (ss s).min sg) rs
  intro a
  let s := Finset.univ.filter (fun j => F j a ≤ p a)
  have sn : s.Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,weight_le K v i (fun j => F j a)⟩⟩
  refine ⟨⟨s,sn⟩,le_inf (price_upper gen (price_maximal K v i (fun j => F j a) ne) ?_)
    (Sub.le_infComap_iff.mp le_rfl).1,?_⟩
  · intro j hj
    have le : F j a ≤ p a := le_of_not_gt fun high => hj high
    have m : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩
    exact Finset.le_sup' U m
  exact min_le_min (Finset.sup'_le sn _ (fun _ e => (Finset.mem_filter.mp e).2)) le_rfl

end HeightGeometry.Columns
