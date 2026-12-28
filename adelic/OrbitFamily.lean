import OrbitCost

/-!
# Simultaneous change of height

Fix a countable family of weights. A single family of
bijections works for all observations in the second support.
The parameter adds to height before rescaling. A further
bijection sends every such example beyond the closure of
the finite heights.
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

theorem zero_exact {z : X} (free : HeightLE z 0) (c : ℝ) :
    HeightLE z c ↔ 0 ≤ c := by
  refine ⟨fun hc => ?_,fun le Λ => (free Λ).trans (add_le_add le le_rfl)⟩
  simpa using lipschitzHeight_nonneg.trans (hc 0)

theorem orbit_family
    (P : ℕ → X) {A B C D E G : X.M.Sub Unit}
    (ha : IsDefinableFrom X.steps A) (hb : IsDefinableFrom X.steps B)
    (hc : IsDefinableFrom X.steps C) (hd : IsDefinableFrom X.steps D)
    (he : IsDefinableFrom X.steps E) (hg : IsDefinableFrom X.steps G)
    (sep : IsCompl E G) (inc : B ≤ G) (sub : C ⊔ D ≤ E) (h : IsCompl A D) (g : IsCompl A C)
    (wide : 0 < dim C - dim (C ⊓ D)) :
    ∃ σ : ℕ → LocalPerm,
      (∀ w : X.M.Filtration, relabelEquiv X σ (ofConst U w) = oddCopy (ofConst U w)) ∧
    let keep (e : X ≃ X) := (PreservesPrimeData X P e ∧ ∀ (m : ℕ → ℕ) (y w : X),
      (movingDivisor X m).pair (e y) (e w) = (movingDivisor X m).pair y w) ∧
      e (pull(σ) ref(cp(B))) = pull(σ) ref(cp(B))
    ∃ (φ : ℝ≥0 → X ≃ X) (ψ : X ≃ X), (∀ a, keep (φ a)) ∧ keep ψ ∧
    ∀ (y : X) (r : ℝ≥0), 0 < r → (∃ T : ℕ → ℕ → X.M.Sub Unit, (∀ n k, T n k ≤ G) ∧
      Tendsto (fun n => pt(T n)) atTop (𝓝 y)) →
      ∀ u : ℝ, (∀ c, HeightLE (r • y) c ↔ u ≤ c) →
        let z := r • pull(σ) (ref(cp(C)) ⊔ even y)
        (∀ c, HeightLE z c ↔ u ≤ c) ∧
        (∀ (a : ℝ≥0) c, HeightLE (φ a z) c ↔ (r:ℝ) * a + u ≤ c) ∧
        ψ z ∉ closure {x : X | ∃ b, HeightLE x b} := by
  let A' := A ⊓ E ⊔ G
  have ha' : IsDefinableFrom X.steps A' := (ha.inf he).sup hg
  have h' : IsCompl A' D := enlarge_first sep h (le_sup_right.trans sub)
  have g' : IsCompl A' C := enlarge_first sep g (le_sup_left.trans sub)
  obtain ⟨σ,original,move⟩ := section_shift P ha' hc hd hb h' g' le_sup_right inc
  refine ⟨σ,original,?_⟩
  intro keep
  have ad := copy_definable (X := X) ha'
  have cd := copy_definable (X := X) hc
  have dd := copy_definable (X := X) hd
  let h₀ := copied_complement X (Symmetry.copy 0) h'
  let g₀ := copied_complement X (Symmetry.copy 0) g'
  have ne : cp(C) ≠ cp(D) := by
    intro eq
    have same : dim (C ⊓ D) = dim C := by
      rw [← (L).dim_app (C ⊓ D),(L).app_inf,← eq,inf_idem,Reduction.dim_app]
    exact wide.ne (sub_eq_zero.mpr same.symm).symm
  have supported : cp(C) ⊔ cp(D) ≤ cp(E) := by
    rw [← Hom.app_sup]
    exact (L).isLax.monotone sub
  have shifts (a : ℝ≥0) : ∃ e : X ≃ X, keep e ∧
    ∀ (y : X) (r : ℝ≥0), 0 < r → (∃ T : ℕ → ℕ → X.M.Sub Unit, (∀ n k, T n k ≤ G) ∧
      Tendsto (fun n => pt(T n)) atTop (𝓝 y)) →
      ∀ u : ℝ, (∀ c, HeightLE (r • y) c ↔ u ≤ c) →
        let z := r • pull(σ) (ref(cp(C)) ⊔ even y)
        ∀ c, HeightLE (e z) c ↔ (r:ℝ) * a + u ≤ c := by
    obtain ⟨t,ht,cong,cost⟩ := every_split_height ad cd dd h₀ g₀ ne a.coe_nonneg
    obtain ⟨e,joint,fixed,apply⟩ := move t ht cong
    refine ⟨e,⟨joint,fixed⟩,?_⟩
    intro y r hr inside u price z c
    have finite := (scale_exact hr _).mp ((price u).mpr le_rfl)
    dsimp only [z]
    rw [apply y _ finite inside]
    exact first_component_cost σ he hg sep (split_support h₀ supported t ht) inside hr cost price c
  choose φ keepφ heights using shifts
  obtain ⟨t,ht,cong,out⟩ := unbounded_split_height ad cd dd h₀ g₀ ne
  obtain ⟨ψ,joint,fixed,apply⟩ := move t ht cong
  refine ⟨φ,ψ,keepφ,⟨joint,fixed⟩,?_⟩
  intro y r hr inside u price z
  refine ⟨?_,fun a => heights a y r hr inside u price,?_⟩
  · intro c
    have paid := first_component_cost σ he hg sep
      (x := ref(cp(C))) ⟨fun _ => cp(C),fun _ => le_sup_left.trans supported,rfl⟩
      inside hr (zero_exact (indicator_zero_height cd)) price c
    simpa only [mul_zero,zero_add] using paid
  have finite := (scale_exact hr _).mp ((price u).mpr le_rfl)
  dsimp only [z]
  rw [apply y _ finite inside]
  exact first_component_outside σ he sep (split_support h₀ supported t ht) inside hr out

end JetGeometry
