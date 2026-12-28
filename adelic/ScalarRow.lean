import ScalarIndex
import UnitLimit
import ScaleIndex

/-!
# Scaling one summand at a prime of arbitrary order

Multiplication of the entire sum by the scalar factors
through the changed row. Only the scalar loss on the
full space and the original addition loss can occur.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  PlaceModule PlaceModule.IntegralStructure RealFiltration CatZeroCone AdelicModel
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (X : AdelicModel F)
variable (n : ℕ) (hn : 0 < n)
local notation "I" => (1 : Matrix Unit Unit (𝓞 F))
local notation "W" => (⊤ : X.M.Sub Unit)
local notation "c" => ((n : 𝓞 F) • I)
variable {A D : X.M.Sub Unit} (h : IsCompl A D)
  (ha : IsDefinableFrom X.steps A) (hd : IsDefinableFrom X.steps D)
  (v : HeightOneSpectrum (𝓞 F))
local notation "L" => (LocalLattices.toIntegralStructure (X.lattices v))
local notation "p" => (scaleRow (1 : 𝓞 F))
local notation "G" => (Sub.directSum A D)
local notation "K" => (PlaceModule.IntegralStructure.index L p G)
local notation "J" => (PlaceModule.IntegralStructure.index L c W)
local notation "f" => (splitScale h (n : F) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)))
local notation "φ" => (Reduction.subspaceHom (ι := Unit) (Hom.toReduction f))

private theorem scalar_row_loss {O : Type} [CommRing O] {M : RankModule O}
    (B U : M.Sub Unit) (t : O) :
    let V := B.directSum U
    let q := t • (1 : Matrix Unit Unit O)
    dim V - dim (V.map (scaleRow t)) ≤ dim V - dim (V.map (scaleRow 1)) +
      (dim (⊤ : M.Sub Unit) - dim ((⊤ : M.Sub Unit).map q)) := by
  intro V q
  have le : (V.map (scaleRow 1)).map q ≤ V.map (scaleRow t) := by
    rintro _ hx
    obtain ⟨x,xmem,rfl⟩ := Sub.mem_map.mp hx
    obtain ⟨a,ha',rfl⟩ := Sub.mem_map.mp xmem
    obtain ⟨b,u⟩ := Sub.mem_directSum.mp ha'
    have tu : t • (a ∘ Sum.inr) ∈ U :=
      scalar_image_le U t (Sub.mem_map.mpr ⟨_,u,by simp⟩)
    apply Sub.mem_map.mpr
    refine ⟨Sum.elim (a ∘ Sum.inl) (t • (a ∘ Sum.inr)),Sub.mem_directSum.mpr ⟨b,tu⟩,?_⟩
    simp [scaleRow_apply,q,smul_add,Function.comp_def]
    rfl
  linarith only [dim_mono le,row_defect q (show V.map (scaleRow 1) ≤ ⊤ from le_top)]

include hn ha hd h in
theorem scalar_row_defect (m : ℕ+) :
    ((m : ℕ) : ℝ) * (val (((L).reduction m).app G) -
      val ((((L).reduction m).app G).map (scaleRow (n : 𝓞 F)))) ≤ K + J := by
  have add := addition_defect (X.lattices v) h (split_index ha hd v) m
  have rank := congrArg dim (scalar_image_top X n hn)
  have high : (L).truncatedIndex c W m ≤ J := le_ciSup (scalar_finite X n v) (m : ℕ)
  rw [row_index_formula L _ rank m,Reduction.app_top] at high
  rw [((L).reduction m).isLax.map_directSum] at add ⊢
  refine le_trans ?_ (add_le_add add high)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (scalar_row_loss (((L).reduction m).app A) (((L).reduction m).app D) (n : 𝓞 F)) (by positivity)

include hn ha hd h in
theorem scalar_row_probe (x y : X.M.Filtration) {R : ℝ} (b : x.IsBounded R) (B : ℝ≥0) :
    |((L).pairing).pair ((y.truncate B).map φ) (x.map φ) -
      ((L).pairing).pair (y.truncate B) x| ≤ 2 * B * (8 * (K+J)) := by
  have nn : 0 ≤ J := le_trans (NNReal.coe_nonneg _) (scalar_index_lower X n hn v)
  have pos : ((n : 𝓞 F) : F) ≠ 0 := by simpa using hn.ne'
  have est := row_probe (X.lattices v) h (split_index ha hd v)
    (le_add_of_nonneg_right nn) (scalar_row_defect X n hn h ha hd v) pos x y b B
  simpa using est

end JetGeometry
