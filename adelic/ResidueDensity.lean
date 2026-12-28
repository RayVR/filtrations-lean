import ResiduePerturbation

/-!
# Open dense sets in the centered cone

At any prescribed place, a uniform residue can detect
contact above any given sublinear threshold at some
arbitrarily large depth. Strict inequalities make the
set of witnesses open.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)
open EntropyCone Metric
local notation "path" => (fun u => ofConst U (X.filtration u) : _ → X)

theorem depth_above {b : ℕ → ℝ}
    (slow : Tendsto (fun n : ℕ => b n / n) atTop (𝓝 0))
    {c : ℝ} (pos : 0 < c) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ max (N:ℝ) (b n) < c * n := by
  have large : Tendsto (fun n : ℕ => c * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop pos
  obtain ⟨n,ge,gt,high,low⟩ := ((eventually_ge_atTop N).and
    ((eventually_gt_atTop 0).and ((large.eventually (eventually_gt_atTop (N:ℝ))).and
      (slow.eventually_lt_const pos)))).exists
  exact ⟨n,ge,max_lt high ((div_lt_iff₀ (Nat.cast_pos.mpr gt : (0:ℝ) < n)).mp low)⟩

variable (X) in
theorem residue_dense_open (v : V) {b : ℕ → ℝ}
    (slow : Tendsto (fun n : ℕ => b n / n) atTop (𝓝 0)) (N : ℕ) :
    let S := {z : centered X | ∃ R : (SampleSpace → Unit → ZMod (v.p ^ 1)), Uniform R ∧
      ∃ n : ℕ, N ≤ n ∧ max (N:ℝ) (b n) < contact v z.val (info X R) n}
    IsOpen S ∧ Dense S := by
  intro S
  constructor
  · refine isOpen_iff_forall_mem_open.mpr ?_
    rintro z ⟨R,hr,n,ge,high⟩
    refine ⟨{w : centered X | max (N:ℝ) (b n) < contact v w.val (info X R) n},
      fun _ h => ⟨R,hr,n,ge,h⟩,isOpen_lt continuous_const ?_,high⟩
    let x := (n:ℝ≥0) • info X R
    have ci : Continuous (fun u : X => ⟪u,x⟫) := by fun_prop
    have cont : Continuous (fun u : X => contact v u (info X R) n) :=
      continuous_const.mul ((v.pairing.continuous_pair x).sub ci)
    exact cont.comp continuous_subtype_val
  refine Metric.dense_iff.mpr ?_
  intro z ε pos
  have mem : z.val ∈ centeredPoints path := z.property
  obtain ⟨w,⟨p,hp,rfl⟩,near⟩ := Metric.mem_closure_iff.mp mem (ε / 2) (half_pos pos)
  obtain ⟨R,hr,spike⟩ := residue_perturbation v hp
  obtain ⟨r,rp,small⟩ := exists_pos_mul_lt (half_pos pos) (Real.sqrt (Real.log v.p))
  lift r to ℝ≥0 using rp.le
  have log : 0 < Real.log v.p := Real.log_pos (by exact_mod_cast v.prime_p.one_lt)
  obtain ⟨n,ge,high⟩ := depth_above slow
    (mul_pos v.normalizedLogNorm_pos (mul_pos rp (half_pos log))) N
  obtain ⟨y,cy,distEq,hit⟩ := spike r n
  refine ⟨⟨y,cy.mem⟩,?_,R,hr,n,ge,high.trans_le ?_⟩
  · change dist y z.val < ε
    rw [dist_comm]
    exact (dist_triangle z.val (p 1) y).trans_lt (by linarith only [near,distEq,small])
  exact (le_of_eq (by ring)).trans hit

end JetGeometry
