import LimitGeometry

/-!
# A shift by dimension changes degrees but preserves the limit height
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone CatZeroCone.Ultralimit Filter Topology Set FiltrationCone
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] {A B : FiltrationCone F}
  {f : A.M.Hom B.M} {R : ℕ} {ξ : A} {w : ℕ → A.M.Filtration}
local notation "U" => hyperfilter ℕ
variable {ρ C c c' : ℝ} {Λ : ℝ≥0}
local notation "Mark" => (Discrete.PartitionProfile × ℝ)

variable (A) (a : ℝ≥0)
local notation "A₁" => (FiltrationCone.mk (shiftModel A.toAdelicModel a))

theorem shift_bounds : UnitLower A A₁ 1 a ∧ UnitLower A₁ A 1 0 := by
  have all {H J : Type} [Fintype H] [Fintype J] (s : J → Mark)
      (q : Matrix H J (𝓞 F)) (p : Matrix Unit J (𝓞 F)) :
      unitValue A.toAdelicModel s q p - a ≤ unitValue (A₁).toAdelicModel s q p ∧
        unitValue (A₁).toAdelicModel s q p ≤ unitValue A.toAdelicModel s q p := by
    let X := ((markedBox A.toAdelicModel s).infKer (q.mapAlgebraMap F)).map (p.mapAlgebraMap F)
    have hx : IsDefinableFrom A.steps X :=
      ((marked_definable A.toAdelicModel s).infKer _).map _
    have one : dim X ≤ 1 := by
      simpa using! dim_mono (le_top (a := X))
    change A.boxDeg 0 X - a ≤ (shiftModel A.toAdelicModel a).boxDeg 0 X ∧
      (shiftModel A.toAdelicModel a).boxDeg 0 X ≤ A.boxDeg 0 X
    rw [shifted_box A.toAdelicModel a 0 hx]
    exact ⟨sub_le_sub le_rfl (mul_le_of_le_one_right a.coe_nonneg one),
      sub_le_self _ (mul_nonneg a.coe_nonneg (by simpa [dim_bot] using! dim_mono (bot_le (a := X))))⟩
  constructor
  · intro H J _ _ s q p
    rw [one_mul]
    exact sub_le_iff_le_add.mp (all s q p).1
  intro H J _ _ s q p
  rw [one_mul,add_zero]
  exact (all s q p).2

theorem shift_limit (x : A) (Λ : ℝ≥0) :
    lipschitzHeight (A := A) Λ x = lipschitzHeight (A := A₁) Λ x := by
  let m := (1 : A.M.Hom A.M)
  have hf : PreservesMarks A.toAdelicModel (A₁).toAdelicModel m := fun _ => rfl
  have hg : PreservesMarks (A₁).toAdelicModel A.toAdelicModel m := fun _ => rfl
  have id : m.subspaceHom.mapUltralimit x = x :=
    (m.subspaceHom.represents_mapUltralimit x.represents_out).unique x.represents_out
      (fun _ => RealFiltration.ext fun _ => rfl)
  obtain ⟨u,v⟩ := shift_bounds A a
  have r := limit_eq hf hg u.relative v.relative Λ x
  exact r.trans (congrArg (fun z : A => lipschitzHeight (A := A₁) Λ z) id)

theorem shift_height (x : A) (b : ℝ) :
    HeightLE (X := A) x b ↔ HeightLE (X := A₁) x b := by
  unfold HeightLE NearHeightLE
  exact forall_congr' fun Λ => by rw [shift_limit A a x Λ]

end HeightGeometry.Tower
