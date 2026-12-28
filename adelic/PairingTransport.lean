import IndexTransport
import DepthSecant

/-!
# Transport of local pairings

One depth controls every second argument in an interval
of that width. Arbitrary second arguments require only
agreement along a cofinal sequence of depths.
-/

noncomputable section
open MeasureTheory NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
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

variable (B : AdelicModel F) (f : A.M.Hom B.M)
  {I : Type} [Fintype I] {n : ℕ} [NeZero n]
local notation "L'" => (LocalLattices.toIntegralStructure (B.lattices v))
local notation "r" => (reduction L n)
local notation "r'" => (reduction L' n)

variable {A v B f} (h : Indices A v B f n)
  (y x : RealFiltration (A.M.Sub I))

include h in
theorem Indices.weight (t : ℝ) :
    ⟪RealFiltration.indicator (((L).reesFiltration x n).step t),y.map (r).subspaceHom⟫ =
    ⟪RealFiltration.indicator (((L').reesFiltration (x.map f.subspaceHom) n).step t),
      (y.map f.subspaceHom).map (r').subspaceHom⟫ := by
  rw [← (level_integral L y _).2,← (level_integral L' (y.map f.subspaceHom) _).2]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have z : (0 : RealFiltration (B.M.Sub I)).step a =
      f.app ((0 : RealFiltration (A.M.Sub I)).step a) := by
    rw [← RealFiltration.map_zero f.subspaceHom,step_map]
    rfl
  dsimp only
  rw [z,step_map]
  exact congrArg₂ (· - ·) (h.rees x t _) (h.rees x t _)

include h in
theorem Indices.bounded (lo : 0 ≤ x) (hi : x ≤ const n) :
    (L).pairing.pair y x =
      (L').pairing.pair (y.map f.subspaceHom) (x.map f.subspaceHom) := by
  have a := RealFiltration.map_mono f.subspaceHom lo
  have b := RealFiltration.map_mono f.subspaceHom hi
  rw [RealFiltration.map_zero] at a
  rw [RealFiltration.map_const] at b
  rw [pairing_window L y x lo hi,pairing_window L' _ _ a b]
  exact congrArg ((n:ℝ) * ·) (setIntegral_congr_fun measurableSet_Ioc fun t _ => h.weight y x t)

include h in
theorem Indices.finite_term :
    term L y x n = term L' (y.map f.subspaceHom) (x.map f.subspaceHom) n := by
  have a (t : ℝ) := h.weight y (0 : RealFiltration (A.M.Sub I)) t
  simp only [RealFiltration.map_zero,reesFiltration,coneAdd_zero] at a
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n:ℝ) ≠ 0)
  rw [← (term_integral L y x n).2,← (term_integral L' _ _ n).2]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by simp only [density,h.weight y x t,a t]

theorem cofinal_pairing (many : ∃ᶠ k : ℕ+ in atTop, Indices A v B f k) :
    (L).pairing.pair y x =
      (L').pairing.pair (y.map f.subspaceHom) (x.map f.subspaceHom) := by
  have q := (ordinary_pairing L y x).1
  have u := (ordinary_pairing L' (y.map f.subspaceHom) (x.map f.subspaceHom)).1
  by_contra ne
  obtain ⟨s,t,hs,ht,disj⟩ := t2_separation_nhds ne
  obtain ⟨k,hk,hs',ht'⟩ := (many.and_eventually ((q.eventually (eventually_mem_set.mpr hs)).and
    (u.eventually (eventually_mem_set.mpr ht)))).exists
  exact Set.disjoint_left.mp disj hs' ((hk.finite_term y x).symm ▸ ht')

end HeightGeometry.Tower
