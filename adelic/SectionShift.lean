import FixedSection

/-!
# One symmetry for an entire family of observations

A change of complements moves the first component of
every sum. It fixes the second components and the common
reference. The same map preserves all joint divisor tests.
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
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "ref(" B ")" => (ofConst U (indicator B) : X)
open scoped fwdDiff
local notation "L" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 0))
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 1))
local notation "act" => (fun f : ℕ → X.M.Hom X.M => Ultralimit.map
  (𝒰 := hyperfilter ℕ) (fun k => RealFiltration.map
    (ValuedModule.Reduction.subspaceHom (ι := Unit) (ValuedModule.Hom.toReduction (f k)))))
local notation "even" => (act (fun _ => L))
local notation "cp(" B ")" => (Reduction.app (Hom.toReduction L) B)
local notation "pull(" σ ")" => (Equiv.symm (relabelEquiv X σ))
local notation "oddCopy" => (act (fun _ => R))

theorem copy_definable {B : X.M.Sub Unit} (hb : IsDefinableFrom X.steps B) :
    IsDefinableFrom X.steps cp(B) :=
  hb.app _ (X.smul_mem_steps _)

theorem inside_copy {A D G : X.M.Sub Unit} (h : IsCompl A D)
    (below : G ≤ A) (t : ℕ → F) (ht : ∀ k, t k ≠ 0) {y : X}
    (inside : (∃ T : ℕ → ℕ → X.M.Sub Unit, (∀ n k, T n k ≤ G) ∧
      Tendsto (fun n => pt(T n)) atTop (𝓝 y))) :
    splitEquiv (copied_complement X (Symmetry.copy 0) h) t ht (even y) = even y := by
  obtain ⟨T,le,lim⟩ := inside
  exact fixed_section _ t ht (fun n k => (L).isLax.monotone ((le n k).trans below))
    (copy_limit lim)

theorem section_shift (P : ℕ → X) {A C D B G : X.M.Sub Unit}
    (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
    (hd : IsDefinableFrom X.steps D) (hb : IsDefinableFrom X.steps B)
    (h : IsCompl A D) (g : IsCompl A C) (below : G ≤ A) (inc : B ≤ G) :
    ∃ σ : ℕ → LocalPerm,
      (∀ w : X.M.Filtration, relabelEquiv X σ (ofConst U w) = oddCopy (ofConst U w)) ∧
    ∀ (t : ℕ → F) (ht : ∀ k, t k ≠ 0),
      (∃ a : ℕ → ℕ, ∀ k, t k = 1 + k.factorial * (a k : F)) →
    ∃ e : X ≃ X, (PreservesPrimeData X P e ∧ ∀ (m : ℕ → ℕ) (y w : X),
      (movingDivisor X m).pair (e y) (e w) = (movingDivisor X m).pair y w) ∧
      e (pull(σ) ref(cp(B))) = pull(σ) ref(cp(B)) ∧
      ∀ (y : X) (b : ℝ), HeightLE y b → (∃ T : ℕ → ℕ → X.M.Sub Unit, (∀ n k, T n k ≤ G) ∧
      Tendsto (fun n => pt(T n)) atTop (𝓝 y)) →
      ∀ r : ℝ≥0, e (r • pull(σ) (ref(cp(C)) ⊔ even y)) =
        r • pull(σ) (splitEquiv (copied_complement X (Symmetry.copy 0) h) t ht ref(cp(C)) ⊔
          even y) := by
  obtain ⟨σ,const,marked⟩ := copy_weights X 1 P
  let h' := copied_complement X (Symmetry.copy 0) h
  let g' := copied_complement X (Symmetry.copy 0) g
  have a' := copy_definable (X := X) ha
  have c' := copy_definable (X := X) hc
  have d' := copy_definable (X := X) hd
  refine ⟨σ,const,?_⟩
  intro t ht cong
  obtain ⟨e,keep,move⟩ := change_at_complement X a' c' d' h' g' P σ t ht cong
    (prime_weights X g' σ t ht a' c' cong P (copy_complement_fixed X g) const marked)
    (prime_weights X h' σ t ht a' d' cong P (copy_complement_fixed X h) const marked)
  refine ⟨e,keep,?_,?_⟩
  · have left : splitEquiv g' t ht ref(cp(B)) = ref(cp(B)) := by
      refine (splitEquiv_indicator g' t ht _).unique (Represents.const _) fun k => ?_
      rw [splitScale_fixed g' (ht k) (.inl ((L).isLax.monotone (inc.trans below)))]
    have right : splitEquiv h' t ht ref(cp(B)) = ref(cp(B)) := by
      refine (splitEquiv_indicator h' t ht _).unique (Represents.const _) fun k => ?_
      rw [splitScale_fixed h' (ht k) (.inl ((L).isLax.monotone (inc.trans below)))]
    exact (move _ _ (indicator_zero_height (copy_definable hb)) left).trans
      (congrArg pull(σ) right)
  intro y b hy inside r
  have anchor : splitEquiv g' t ht ref(cp(C)) = ref(cp(C)) := by
    refine (splitEquiv_indicator g' t ht _).unique (Represents.const _) fun k => ?_
    rw [splitScale_anchor]
  have left := section_join g' t ht ref(cp(C)) _ (inside_copy g below t ht inside)
  rw [anchor] at left
  have right := section_join h' t ht ref(cp(C)) _ (inside_copy h below t ht inside)
  have cost : HeightLE (ref(cp(C)) ⊔ even y) b := by
    intro Λ
    simpa using lipschitzHeight_sup_le.trans
      (add_le_add (indicator_zero_height (X := X) c' Λ) (((copy_height y b).mpr hy) Λ))
  rw [keep.1.2.2.1.map_smul,move _ _ cost left,right]

end JetGeometry
