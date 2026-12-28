import DepthAssembly
import IndependentPencils

/-!
# Independent depths at individual prime ideals

The prime, depth and width can all depend on the index.
All the measurements use one fixed reference. The local
test at any other place is zero on each summand.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open IsDedekindDomain Finset
open scoped House
local notation "U" => (hyperfilter ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))
open MetricLattice CompleteMetricLattice
open Multiplicity (represents_indicators)
local notation "pt(" G ")" => (ofFamily U (fun k => indicator (G k)) : X)
local notation "join(" G "," s ")" => (ofFamily U
  (fun k => indicator (Finset.sup s (fun i => G i k))) : X)
open HeightGeometry

variable (X) in
theorem place_family :
    ∃ (ε : ℝ) (B : X.M.Sub Unit), 0 < ε ∧ IsDefinableFrom X.steps B ∧
    ∃ E₀ G₀ A₀ C₀ D₀ : X.M.Sub Unit,
      IsDefinableFrom X.steps E₀ ∧ IsDefinableFrom X.steps G₀ ∧ IsCompl E₀ G₀ ∧
      B ≤ G₀ ∧ IsDefinableFrom X.steps A₀ ∧ IsDefinableFrom X.steps C₀ ∧
      IsDefinableFrom X.steps D₀ ∧ IsCompl A₀ D₀ ∧ IsCompl A₀ C₀ ∧ C₀ ⊔ D₀ ≤ E₀ ∧
      0 < dim C₀ - dim (C₀ ⊓ D₀) ∧ (∃ Z : X.M.Sub Unit, IsCompl Z B) ∧
    ∀ w : ℕ → ℝ, (∀ i, 0 ≤ w i) → (∀ n, ∑ i ∈ range n, w i < ε) →
    ∀ v : ℕ → HeightOneSpectrum (𝓞 F), ∀ a : ℕ → ℝ≥0,
    ∃ (y : X) (z x : ℕ → X), (∃ T : ℕ → ℕ → X.M.Sub Unit, (∀ n k, T n k ≤ G₀) ∧
        Tendsto (fun n => pt(T n)) atTop (𝓝 y)) ∧
      (∀ i (t : ℝ≥0), contact (v i) (z i) (x i) t =
        (min t (a i) : ℝ≥0) * (v i).normalizedLogNorm * w i) ∧
      (∀ i q, q ≠ v i → ∀ t : ℝ≥0, contact q (z i) (x i) t = 0) ∧
      (∀ b : ℝ, (∀ n, ∑ i ∈ range n, (a i : ℝ) * (v i).normalizedLogNorm * w i ≤ b) →
        HeightLE y b) ∧
      ∀ q : HeightOneSpectrum (𝓞 F), ∀ t : ℝ≥0,
        Tendsto (fun n => ∑ i ∈ range n, contact q (z i) (x i) t) atTop (𝓝 (contact q y (ofConst U (indicator B)) t)) := by
  obtain ⟨ε,B,pos,hb,E₀,G₀,A₀,C₀,D₀,hE,hG,cmp,inc,hA,hC,hD,j,l,sup,width₀,dual,pencils⟩ :=
    independent_pencils X
  refine ⟨ε,B,pos,hb,E₀,G₀,A₀,C₀,D₀,hE,hG,cmp,inc,hA,hC,hD,j,l,sup,width₀,dual,?_⟩
  intro w hw bd v a
  obtain ⟨A,C,D,E,G,he,hg,sep,rest,inside,ha,hc,hd,h,g,sub,split,width⟩ := pencils w hw bd
  have each (i : ℕ) := place_cell (X := X) (v i) (ha i) (hc i) (hd i) (h i) (g i) (a i)
  simp only [width] at each
  choose Y le cost profile off using each
  obtain ⟨y,lim,_,upper,measure,_⟩ := depth_assembly (X := X) (Y := Y) he hg sep rest
    (fun i k => (le i k).trans (sub i)) (fun i => le_sup_right.trans (sub i)) split cost
  let T := fun n k => (range n).sup (fun i => Y i k)
  have within (n k) : T n k ≤ G₀ := Finset.sup_le
    fun i _ => ((le i k).trans (sub i)).trans (inside i)
  exact ⟨y,fun i => pt(Y i),fun i => (ofConst U (indicator (D i)) : X),⟨T,within,lim⟩,
    profile,off,upper,measure⟩

end JetGeometry
