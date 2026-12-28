import ResidueDensity
import CenteredHeight

/-!
# Arithmetic height on the centered cone

Finite-height points form a dense set. A dense countable
intersection of open sets consists of points with infinite
height. At each such point, a single finite place suffices
to certify the lack of a bound. The residue can depend on
the depth. The rate can be any prescribed sublinear function.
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

variable (X) in
theorem finite_centered_dense :
    Dense {z : centered X | ∃ b, HeightLE z.val b} := by
  refine Metric.dense_iff.mpr ?_
  intro z ε pos
  have mem : z.val ∈ centeredPoints path := z.property
  obtain ⟨w,⟨p,hp,rfl⟩,near⟩ := Metric.mem_closure_iff.mp mem ε pos
  have center : p 1 ∈ centeredPoints path := subset_closure ⟨p,hp,rfl⟩
  refine ⟨⟨p 1, center⟩, ?_, generated_finite_height hp 1⟩
  change dist (p 1) z.val < ε
  rwa [dist_comm]

theorem large_residue_excludes_height {z : X} (v : V)
    (many : ∀ N : ℕ, ∃ R : (SampleSpace → Unit → ZMod (v.p ^ 1)), Uniform R ∧
      ∃ n : ℕ, (N:ℝ) < contact v z (info X R) n) (c : ℝ) : ¬ HeightLE z c := by
  intro hz
  obtain ⟨N,lt⟩ := exists_nat_gt c
  obtain ⟨R,_,n,gt⟩ := many N
  have bound : contact v z (info X R) n ≤ c := by
    simpa using contact_budget {v} (fun _ => (n:ℝ≥0)) hz (heightLE_info_zero R)
  exact (lt.trans gt).not_ge bound

variable (X) in
theorem generic_residue_growth (b : V → ℕ → ℝ)
    (slow : ∀ v, Tendsto (fun n : ℕ => b v n / n) atTop (𝓝 0)) :
    ∃ S : Set (centered X), IsGδ S ∧ Dense S ∧
      ∀ z ∈ S, (∀ (v : V) (N : ℕ),
          ∃ R : (SampleSpace → Unit → ZMod (v.p ^ 1)), Uniform R ∧
            ∃ n : ℕ, N ≤ n ∧ max (N:ℝ) (b v n) < contact v z.val (info X R) n) ∧
        ∀ c, ¬ HeightLE z.val c := by
  let A := fun i : V × ℕ => {z : centered X |
    ∃ R : SampleSpace → Unit → ZMod (i.1.p ^ 1), Uniform R ∧
      ∃ n : ℕ, i.2 ≤ n ∧ max (i.2:ℝ) (b i.1 n) < contact i.1 z.val (info X R) n}
  have all (i : V × ℕ) : IsOpen (A i) ∧ Dense (A i) :=
    residue_dense_open X i.1 (slow i.1) i.2
  have op (i) := (all i).1
  refine ⟨⋂ i, A i,IsGδ.iInter (fun i => (op i).isGδ),
    dense_iInter_of_isOpen op (fun i => (all i).2),?_⟩
  intro z hz
  have hits (v : V) (N : ℕ) := Set.mem_iInter.mp hz (v,N)
  refine ⟨hits,?_⟩
  let v : V := Classical.arbitrary _
  refine large_residue_excludes_height v ?_
  intro N
  obtain ⟨R,hr,n,_,gt⟩ := hits v N
  exact ⟨R,hr,n,(max_lt_iff.mp gt).1⟩

end JetGeometry
