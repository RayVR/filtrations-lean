import NearbyContact
import FreeReference

/-!
# Large contact with one fixed reference

Take the product of the centered cone with its closed
subset of height zero. For each place and each prescribed
sublinear function, the pairs that exceed the function
at some sufficiently large depth form an open dense set.
The reference is part of the pair.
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
local notation "pairs" => (centered X × {d : centered X // HeightLE (Subtype.val d) 0})

theorem contact_continuous (v : V) (t : ℝ≥0) :
    Continuous fun q : X × X => contact v q.1 q.2 t := by
  have c := joint_pair_continuous (X := X) v.pairing
  have map : Continuous (fun q : X × X => (q.1,t • q.2)) := by fun_prop
  have left := c.comp map
  simp only [Function.comp_def] at left
  have right : Continuous fun q : X × X => ⟪q.1,t • q.2⟫ := by fun_prop
  exact continuous_const.mul (left.sub right)

variable (X) in
theorem pair_dense_open (v : V) {b : ℕ → ℝ}
    (slow : Tendsto (fun n : ℕ => b n / n) atTop (𝓝 0)) (N : ℕ) :
    let S := {q : pairs | ∃ n : ℕ, N ≤ n ∧
      max (N:ℝ) (b n) < contact v q.1.val q.2.val.val n}
    IsOpen S ∧ Dense S := by
  intro S
  constructor
  · refine isOpen_iff_forall_mem_open.mpr ?_
    rintro q ⟨n,ge,gt⟩
    refine ⟨{p : pairs | max (N:ℝ) (b n) < contact v p.1.val p.2.val.val n},
      fun _ h => ⟨n,ge,h⟩,isOpen_lt continuous_const ?_,gt⟩
    have proj : Continuous fun p : pairs => (p.1.val,p.2.val.val) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have pull := (contact_continuous (X := X) v n).comp proj
    simp only [Function.comp_def] at pull
    exact pull
  refine Metric.dense_iff.mpr ?_
  intro q ε pos
  obtain ⟨a,pa,near⟩ := nearby_contact v q.1.val q.2.val.val q.2.property pos
  obtain ⟨n,ge,gt⟩ := depth_above slow pa N
  obtain ⟨w,e,cw,ce,he,dw,de,hit⟩ := near n
  refine ⟨(⟨w,cw.mem⟩,⟨⟨e,ce.mem⟩,he⟩),?_,n,ge,gt.trans_le ?_⟩
  · rw [Metric.mem_ball,dist_comm,Prod.dist_eq]
    exact max_lt dw de
  simpa only [NNReal.coe_natCast] using hit

variable (X) in
theorem generic_pair_growth (b : V → ℕ → ℝ)
    (slow : ∀ v, Tendsto (fun n : ℕ => b v n / n) atTop (𝓝 0)) :
    ∃ S : Set pairs, IsGδ S ∧ Dense S ∧
      ∀ q ∈ S, (∀ (v : V) (N : ℕ), ∃ n : ℕ, N ≤ n ∧
          max (N:ℝ) (b v n) < contact v q.1.val q.2.val.val n) ∧
        ∀ c, ¬ HeightLE q.1.val c := by
  have hs : IsClosed {d : centered X | HeightLE d.val 0} :=
    (closed_zero X).preimage continuous_subtype_val
  have cm : CompleteSpace {d : centered X // HeightLE d.val 0} :=
    hs.isComplete.completeSpace_coe
  let A := fun i : V × ℕ => {q : pairs | ∃ n : ℕ, i.2 ≤ n ∧
    max (i.2:ℝ) (b i.1 n) < contact i.1 q.1.val q.2.val.val n}
  have all (i : V × ℕ) : IsOpen (A i) ∧ Dense (A i) :=
    pair_dense_open X i.1 (slow i.1) i.2
  have op (i) := (all i).1
  refine ⟨⋂ i, A i,IsGδ.iInter (fun i => (op i).isGδ),
    dense_iInter_of_isOpen op (fun i => (all i).2),?_⟩
  intro q hq
  have hits (v : V) (N : ℕ) := Set.mem_iInter.mp hq (v,N)
  refine ⟨hits,?_⟩
  intro c hc
  let v : V := Classical.arbitrary _
  obtain ⟨N,lt⟩ := exists_nat_gt c
  obtain ⟨n,_,gt⟩ := hits v N
  have bound : contact v q.1.val q.2.val.val n ≤ c := by
    simpa using contact_budget {v} (fun _ => (n:ℝ≥0)) hc q.2.property
  exact (lt.trans (max_lt_iff.mp gt).1).not_ge bound

end JetGeometry
