import ImageEstimate

/-!
# Reduced image ranks determine the ranks for kernel and image tests

Two subspaces agree when all tests have the same
reduced rank at every positive depth. For images,
test the source with a free set of extra variables.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J : Type} [Fintype I] [Fintype J]

variable (B : AdelicModel F) {U : A.M.Sub J} {V : B.M.Sub J}
local notation "L'" => (LocalLattices.toIntegralStructure (B.lattices v))
local notation "u(" k ")" => (reduction L k)
local notation "u'(" k ")" => (reduction L' k)

/-- The reduction at each depth gives all the same image ranks. -/
def SameImages (U : A.M.Sub J) (V : B.M.Sub J) : Prop :=
  ∀ {I : Type} [Fintype I] (p : Matrix I J (𝓞 F)) (n : ℕ) [NeZero n],
    dim (((u(n)).app U).map p) = dim (((u'(n)).app V).map p)

theorem index_tail (hU : IsDefinableFrom A.steps U)
    (p : Matrix I J (𝓞 F)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, (L).truncatedIndex p U d - (L).truncatedIndex p U k < ε := by
  have b : (L).HasFiniteIndex p U :=
    ⟨_,Set.forall_mem_range.mpr (A.truncatedIndex_le ⟨U,hU⟩ p v)⟩
  have lim : Tendsto ((L).truncatedIndex p U) atTop (𝓝 ((L).index p U)) :=
    tendsto_atTop_ciSup ((L).truncatedIndex_mono p U) b
  filter_upwards [lim.eventually (Ioi_mem_nhds (sub_lt_self _ he))] with k hk d
  change (L).index p U - ε < (L).truncatedIndex p U k at hk
  have e : (L).truncatedIndex p U d ≤ (L).index p U := le_ciSup b d
  linarith only [hk,e]

variable {A B v}

theorem common_lower (hU : IsDefinableFrom A.steps U) (hV : IsDefinableFrom B.steps V)
    (p : Matrix I J (𝓞 F)) (n : ℕ) {x y : ℝ}
    (test : ∀ k : ℕ, [NeZero k] → ∃ z : ℝ,
      x - z ∈ Icc 0 ((L).truncatedIndex p U (n+k) - (L).truncatedIndex p U k) ∧
      y - z ∈ Icc 0 ((L').truncatedIndex p V (n+k) - (L').truncatedIndex p V k)) :
    x = y := by
  have approx (ε : ℝ) (he : 0 < ε) : x ≤ y + ε ∧ y ≤ x + ε := by
    obtain ⟨k,hk,a,b⟩ := ((eventually_gt_atTop (0:ℕ)).and
      ((index_tail A v hU p he).and (index_tail B v hV p he))).exists
    let : NeZero k := ⟨hk.ne'⟩
    obtain ⟨z,⟨xz,xu⟩,⟨yz,yu⟩⟩ := test k
    constructor <;> linarith only [xz,xu,yz,yu,a (n+k),b (n+k)]
  exact le_antisymm (le_of_forall_pos_le_add fun ε h => (approx ε h).1)
    (le_of_forall_pos_le_add fun ε h => (approx ε h).2)

theorem SameImages.kernel (h : SameImages A v B U V)
    (hU : IsDefinableFrom A.steps U) (hV : IsDefinableFrom B.steps V)
    (p : Matrix I J (𝓞 F)) :
    SameImages A v B (U.infKer (p.mapAlgebraMap F)) (V.infKer (p.mapAlgebraMap F)) := by
  intro H _ q n _
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n:ℝ) ≠ 0)
  apply neg_injective
  apply common_lower (v := v) hU hV p n
  intro k _
  obtain ⟨a,ha,e⟩ := positive_order v k
  have s := kernel_estimate A v (n := n) ha e p U q
  have t := kernel_estimate B v (n := n) ha e p V q
  rw [dim_map_infKer,h _ _,h _ _] at s
  rw [dim_map_infKer] at t
  exact ⟨-_,by rw [neg_sub_neg]; exact s,by rw [neg_sub_neg]; exact t⟩

theorem SameImages.image
    (h : SameImages A v B ((⊤ : A.M.Sub I).directSum U) ((⊤ : B.M.Sub I).directSum V))
    (hU : IsDefinableFrom A.steps U) (hV : IsDefinableFrom B.steps V)
    (p : Matrix I J (𝓞 F)) :
    SameImages A v B (U.map (p.mapAlgebraMap F)) (V.map (p.mapAlgebraMap F)) := by
  classical
  intro H _ q n _
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n:ℝ) ≠ 0)
  apply common_lower (v := v) hU hV p n
  intro k _
  obtain ⟨a,ha,e⟩ := positive_order v k
  have s := image_estimate A v p U (n := n) ha e q
  have t := image_estimate B v p V (n := n) ha e q
  have g := SameImages.kernel h (.directSum .top hU) (.directSum .top hV)
    ((a • (1 : Matrix I I (𝓞 F))).fromCols p)
    (q * ((1 : Matrix I I (𝓞 F)).fromCols (0 : Matrix I J (𝓞 F)))) n
  rw [g] at s
  exact ⟨_,s,t⟩

end HeightGeometry.Tower
