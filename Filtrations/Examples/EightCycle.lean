import Filtrations.Examples.Interval
import Filtrations.Information.Uniform

/-!
# A uniform source with eight outcomes

The first two bits are the coarse observations. The two fine observations
share one bit of information, but have no nonconstant common function.
-/

noncomputable section
namespace Filtrations.EightCycle
open Observation

abbrev Sample := Bool × Bool × Bool

def S : Observation Sample := observe fun i => i.1
def R : Observation Sample := observe fun i => i.2.1
def X : Observation Sample := observe fun i => (i.1,i.2.2)
def Y : Observation Sample := observe fun i => (i.2.1, i.2.2 ^^ (i.1 && i.2.1))

theorem SX : S ≤ X := by
  apply le_iff.mpr
  intro i j h
  simp only [S,X,same_observe,Prod.mk.injEq] at *
  exact h.1

theorem RY : R ≤ Y := by
  apply le_iff.mpr
  intro i j h
  simp only [R,Y,same_observe,Prod.mk.injEq] at *
  exact h.1

private theorem flip : (X ⊓ Y).same (false,false,false) (false,false,true) := by
  apply same_trans (b := (false,true,false))
  · apply coarsen (inf_le_left : X ⊓ Y ≤ X)
    rfl
  apply same_trans (b := (true,true,true))
  · apply coarsen (inf_le_right : X ⊓ Y ≤ Y)
    rfl
  apply same_trans (b := (true,false,true))
  · apply coarsen (inf_le_left : X ⊓ Y ≤ X)
    rfl
  apply coarsen (inf_le_right : X ⊓ Y ≤ Y)
  rfl

private theorem connected (i : Sample) : (X ⊓ Y).same i (false,false,false) := by
  obtain ⟨a,b,w⟩ := i
  apply same_trans (b := (a,false,w))
  · apply coarsen (inf_le_left : X ⊓ Y ≤ X)
    rfl
  apply same_trans (b := (false,false,w))
  · apply coarsen (inf_le_right : X ⊓ Y ≤ Y)
    simp [Y]
  cases w
  · exact same_refl _ _
  exact same_symm flip

theorem meet : X ⊓ Y = ⊥ := by
  apply le_bot_iff.mp
  exact le_iff.mpr fun i j _ => same_trans (connected i) (same_symm (connected j))

/-- The rank assumptions follow from the probabilities of the actual cells. -/
theorem data : CycleData (uniformRank Sample) S X R Y (Real.log 2) := by
  refine ⟨Real.log_pos (by norm_num), SX, RY, meet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert uniformRank_regular S 1 ?_ using 1
    · norm_num
    intro i
    rcases i with ⟨a,b,w⟩
    cases a <;> norm_num [mass, S, uniform, Sample, Fintype.sum_prod_type,Fintype.sum_bool]
  · convert uniformRank_regular R 1 ?_ using 1
    · norm_num
    intro i
    rcases i with ⟨a,b,w⟩
    cases b <;> norm_num [mass, R, uniform, Sample, Fintype.sum_prod_type,Fintype.sum_bool]
  · apply uniformRank_regular X 2
    intro i
    rcases i with ⟨a,b,w⟩
    cases a <;> cases w <;>
      norm_num [mass, X, uniform, Sample, Fintype.sum_prod_type,Fintype.sum_bool]
  · apply uniformRank_regular Y 2
    intro i
    rcases i with ⟨a,b,w⟩
    cases a <;> cases b <;> cases w <;>
      norm_num [mass, Y, uniform, Sample, Fintype.sum_prod_type,Fintype.sum_bool]
  · apply uniformRank_regular (S ⊔ R) 2
    intro i
    rcases i with ⟨a,b,w⟩
    cases a <;> cases b <;>
      norm_num [mass, S,R,uniform,Sample,Fintype.sum_prod_type,Fintype.sum_bool]
  · apply uniformRank_regular (X ⊔ R) 3
    intro i
    rcases i with ⟨a,b,w⟩
    cases a <;> cases b <;> cases w <;>
      norm_num [mass, X,R,uniform,Sample,Fintype.sum_prod_type,Fintype.sum_bool]
  · apply uniformRank_regular (S ⊔ Y) 3
    intro i
    rcases i with ⟨a,b,w⟩
    cases a <;> cases b <;> cases w <;>
      norm_num [mass, S,Y,uniform,Sample,Fintype.sum_prod_type,Fintype.sum_bool]
  · apply uniformRank_regular (X ⊔ Y) 3
    intro i
    rcases i with ⟨a,b,w⟩
    cases a <;> cases b <;> cases w <;>
      norm_num [mass, X,Y,uniform,Sample,Fintype.sum_prod_type,Fintype.sum_bool]

theorem any_gap (g : Gap) : ∃ A B, (uniformRank Sample).Spectrum A B [g] :=
  data.realize_gap g

end Filtrations.EightCycle
