import FiniteRings
import MetricOrder

/-!
# The metrics of the finite levels

Use one system of coset observations for all levels.
At each level the distances recover the order and
the logarithmic index of every subgroup. The factor
three accounts for the three axes.
-/

noncomputable section
open Filter Topology Module NumberField Function Set
namespace HeightGeometry.Coordinates
variable {L : Type} [Field L] [NumberField L]
local notation "Sub" R:max => AddSubgroup (R × R × R)
variable {U V : Type*} [Dist U] [Dist V]

abbrev Level (L : Type) [Field L] [NumberField L] (n : ℕ) :=
  Sub (Residues L n)

def Ordered {R : Type} [CommRing R] (C : Sub R → U) : Prop :=
  ∀ H J, Marks.precedes (C ⊤) (C H) (C J) ↔ H ≤ J

def Measures (C : ∀ n, Level L n → U) : Prop :=
  (∀ n, Ordered (C n)) ∧
  ∀ n H, 3 * Marks.reading (C n ⊤) (C n H) =
    Real.log (H.comap (three (reduce L n))).index / (finrank ℚ L : ℝ)

theorem Ordered.injective {R : Type} [CommRing R] {C : Sub R → U}
    (ord : Ordered C) : Injective C := by
  intro H J h
  have hh := (ord H H).mpr le_rfl
  apply le_antisymm
  · exact (ord H J).mp (by rwa [← h])
  exact (ord J H).mp (by rwa [← h])

theorem Measures.stable {C : ∀ n, Level L n → U} (h : Measures C)
    {I : Ideal (𝓞 L)} (hi : I ≠ ⊥) : ∀ᶠ n : ℕ in atTop,
    3 * Marks.reading (C n ⊤) (C n (values (I.map (reduce L n)))) =
      Real.log (Ideal.absNorm I) / (finrank ℚ L : ℝ) := by
  filter_upwards [eventual_values hi] with n e
  rw [h.2,e]

open Discrete RankModule Observations
variable {K : Type} [Field K]
open Gaussian Gaussian.RankFamily
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => GaussianLogVolume.model (gaussianMeanSlope lim sym)

theorem levels (L : Type) [Field L] [NumberField L] :
    ∃ C : ∀ n, Level L n → (W).M.Sub Unit, Measures C ∧
      ∀ n H, dim (C n H) = 1/2 := by
  let b := NumberField.RingOfIntegers.basis L
  let a := b.prod (b.prod b)
  obtain ⟨p,hp⟩ := table (a.prod a)
  let pull (n : ℕ) (H : Level L n) := H.comap (three (reduce L n))
  have fi (n : ℕ) (H : Level L n) : (pull n H).FiniteIndex := by
    let _ := residue_finite (L := L) n
    unfold pull
    infer_instance
  let C (n : ℕ) (H : Level L n) := Marks.mark lim sym p (pull n H)
  refine ⟨C,⟨?_,?_⟩,?_⟩
  · intro n H J
    have _ := fi n H
    have _ := fi n J
    unfold C
    rw [show pull n ⊤ = ⊤ from AddSubgroup.comap_top _,
      Marks.order a lim sym hp]
    exact pull_le _ (reduce_surjective n) H J
  · intro n H
    have _ := fi n H
    unfold C
    rw [show pull n ⊤ = ⊤ from AddSubgroup.comap_top _,Marks.index a lim sym hp,
      ← NumberField.RingOfIntegers.rank L,finrank_eq_card_basis b]
    simp only [Fintype.card_sum,Nat.cast_add]
    unfold pull
    have d : (0:ℝ) < (Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    field_simp
    ring
  intro n H
  have _ := fi n H
  exact Marks.half a lim sym hp (pull n H)

end HeightGeometry.Coordinates
