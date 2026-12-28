import BinaryDegree

/-!
# Recovery from arbitrary fine grids

Every sufficiently fine mesh works. This permits the use of
one mesh for several filtrations whose heights are finite.
The length of each chain can depend on the mesh.
-/

noncomputable section
open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit FiltrationCone
  Filter Topology Finset RealFiltration ValuedModule MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Rate

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {q : ℕ → ℝ≥0} {x y : X} {a b : ℝ}
  {w : ℕ → X.M.Filtration} {R : ℕ}

open Multiplicity (represents_indicators)
local notation "U" => (hyperfilter ℕ)
local notation "C(" r ")" => (ofConst U (RealFiltration.const r) : X)
local notation "pt(" S ")" => (ofFamily U (fun k => indicator (S k)) : X)
local notation "level(" z "," R "," j ")" =>
  (ofFamily U (fun k => indicator (RealFiltration.step (z k) ((j : ℕ) + (1:ℝ) - (R : ℕ)))) : X)


theorem round_witness (hq : ∀ k, 0 < q k) (h : (x,a) ∈ witnesses X q) (m : ℕ) :
    ∃ (R : ℕ) (w : ℕ → X.M.Filtration) (z : X), Represents w z ∧
      (∀ k, (w k).HasIntegerJumps R) ∧ At q z (m*a) ∧ dist ((m:ℝ≥0) • x) z ≤ 1 := by
  obtain ⟨N,g,hg,low⟩ := h
  let f (k : ℕ) := (m:ℝ≥0) • (k.factorial:ℝ≥0)⁻¹ • g k
  have good (k : ℕ) : ∃ v : X.M.Filtration, v.HasIntegerJumps (m*N) ∧
      v.StepsIn {A | IsDefinableFrom X.steps A} ∧ X.height v ≤ X.height (f k) ∧
        dist (f k) v ≤ 1 := by
    have bd : (f k).IsBounded (↑(m*N:ℕ) : ℝ) :=
      (((hg.hasIntegerJumps k).isBounded.smul _).smul _).mono (by simp [NeZero.ne])
    have fin : (f k).IsFinite := ((hg.hasIntegerJumps k).isFinite.smul _).smul _
    have st : (f k).StepsIn {A | IsDefinableFrom X.steps A} :=
      ((hg.stepsIn k).smul .top .bot _).smul .top .bot _
    simpa [AdelicModel.height] using fin.exists_hasIntegerJumps_lovasz_le bd st (X.boxDeg 0)
  choose v jumps steps cheap near using good
  obtain ⟨rep,d⟩ := (hg.represents.smul (m:ℝ≥0)).dist_ofFamily_le (y := v)
    (.of_forall near) (tendsto_const_nhds (x := (1:ℝ)))
  refine ⟨m*N,v,_,rep,jumps,of_mem ⟨m*N,fun k => (k.factorial:ℝ≥0) • v k,
    ⟨⟨fun k => (jumps k).natCast_smul _,by simpa [NeZero.ne] using rep⟩,
      fun k => (steps k).smul .top .bot _⟩,?_⟩,d⟩
  filter_upwards [low] with k hk
  change cost X q g k ≤ a at hk
  rw [cost,X.height_smul,NNReal.coe_natCast,mul_div_mul_left _ _ (by positivity)]
  have pos := NNReal.coe_pos.mpr (hq k)
  refine (div_le_div_of_nonneg_right (cheap k) pos.le).trans ?_
  have eq : X.height (f k) / q k = (m:ℝ) * cost X q g k := by
    unfold f cost
    rw [X.height_smul,X.height_smul,NNReal.coe_inv,NNReal.coe_natCast,NNReal.coe_natCast]
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)

theorem fine_grids (hq : ∀ k, 0 < q k) (h : At q x a) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧
      ∃ (R : ℕ) (w : ℕ → X.M.Filtration) (z : X), Represents w z ∧
      (∀ k, (w k).HasIntegerJumps R) ∧ At q z (m*(a+ε)) ∧ dist x ((m:ℝ≥0)⁻¹ • z) < ε := by
  obtain ⟨⟨y,b⟩,mem,lt⟩ := Metric.mem_closure_iff.mp h (ε/2) (half_pos pos)
  rw [Prod.dist_eq,max_lt_iff] at lt
  have small := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ),small.eventually_lt_const (half_pos pos)] with m hm hs
  obtain ⟨N,v,z,rep,jumps,c,d⟩ := round_witness hq mem m
  have ne : (m:ℝ≥0) ≠ 0 := by positivity
  have le : b ≤ a+ε := by
    have ht : dist a b < ε/2 := lt.2
    rw [Real.dist_eq,abs_lt] at ht
    linarith
  refine ⟨hm,N,v,z,rep,jumps,c.mono (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)),?_⟩
  refine (dist_triangle x y _).trans_lt (lt_of_lt_of_eq (add_lt_add lt.1 ?_) (add_halves ε))
  change (m:ℝ)⁻¹ < ε/2 at hs
  rw [← inv_smul_smul₀ ne y,dist_smul_smul,NNReal.coe_inv,NNReal.coe_natCast]
  exact (mul_le_of_le_one_right (by positivity) d).trans_lt hs


theorem grid_recovery (hq : ∀ k, 0 < q k) (large : Tendsto q U atTop) :
    At q x a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, 0 < m ∧
      ∃ (R : ℕ) (w : ℕ → X.M.Filtration) (z : X), Represents w z ∧
        (∀ k, (w k).HasIntegerJumps R) ∧ dist x ((m:ℝ≥0)⁻¹ • z) < ε ∧
        ∃ b : ℕ → ℝ, (∀ i ∈ range (2*R),
          ∃ (A : ℕ → X.M.Sub Unit) (c : ℕ → ℝ),
            Tendsto (fun k => dist (A k) ((w k).step ((i:ℝ)+1-R))) U (𝓝 0) ∧
            Tendsto c U (𝓝 (b i)) ∧
            ∀ k, IsDefinableFrom X.steps (A k) ∧ -X.boxDeg 0 (A k) / q k ≤ c k) ∧
          ∑ i ∈ range (2*R), b i ≤ m*(a+ε) := by
  constructor
  · intro h ε he
    filter_upwards [fine_grids hq h he] with m hm
    obtain ⟨pos,N,v,z,rep,jumps,cap,near⟩ := hm
    obtain ⟨b,hb,le⟩ := (layer_height hq large rep jumps).mp cap
    exact ⟨pos,N,v,z,rep,jumps,near,b,fun i hi =>
      (binary_degree hq large _ _).mp (hb i hi),le⟩
  intro appr
  apply (closed q X).closure_subset
  refine Metric.mem_closure_iff.mpr fun ε pos => ?_
  obtain ⟨m,hm,N,v,z,rep,jumps,near,b,hb,le⟩ := (appr (ε/2) (half_pos pos)).exists
  have cap : At q z (m*(a+ε/2)) := (layer_height hq large rep jumps).mpr
    ⟨b,fun i hi => (binary_degree hq large _ _).mpr (hb i hi),le⟩
  refine ⟨((m:ℝ≥0)⁻¹ • z,a+ε/2),?_,?_⟩
  · simpa [hm.ne'] using cap.smul (m:ℝ≥0)⁻¹
  rw [Prod.dist_eq]
  exact max_lt (near.trans (half_lt_self pos)) (by
    change dist a (a+ε/2) < ε
    simpa [Real.dist_eq,abs_of_pos pos] using half_lt_self pos)

end HeightGeometry.Rate
