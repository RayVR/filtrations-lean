import LocalPrices

/-!
# The unit box from matrices and finite indices

A presentation contributes a signed pair and a real offset.
The pair is the kernel minus the source. The offset uses one
matrix at finite depth and finitely many primes.
The definition requires no auxiliary height.
-/

noncomputable section
open NumberField Discrete ValuedModule GaussianModel GaussianModel.Definable
  FreeAbelianGroup AdelicModel RankModule Finset IsDedekindDomain Filter Topology
open scoped NNReal House

namespace HeightGeometry.Prices

variable {K : Type} [Field K] [NumberField K] (J : Gaussian.LocalLogVolumeFamily K)

local notation "L₀" => (J.localLattices : GlobalLattices J.model)
local notation "D₀" => J.model.Definable
local notation "V" => FreeAbelianGroup J.model.Definable
local notation "sub" => J.model.M.Sub Unit
local notation "isIn(" A ")" => IsDefinableFrom J.model.steps A

/-- A single term in the variational formula for a subspace. -/
inductive Term (S : sub) : V × ℝ → Prop
  | matrix (A : D₀) (p : Matrix Unit A.ι (𝓞 K)) (q : ℕ+)
      (image : A.sub.map (p.mapAlgebraMap K) = S)
      (fits : ∀ j, Tensor.mass (p j) ≤ (q:ℝ)) (s n) :
    Term S (of (A.infKer p) - of A,GlobalLattices.index L₀ s n p A.sub - Real.log q * dim S)

variable {η : J.model.Definable → ℝ} (h : Allowed J.localLattices η)

theorem term_high {S : sub} {w : V × ℝ} (hw : Term J S w) :
    lift η w.1 + w.2 ≤ (realize J h).boxDeg 0 S := by
  cases hw with
  | matrix A p q image fits s n =>
    let P : (realize J h).Presentation S := ⟨A,p,q,image⟩
    have good : P.FitsIn 0 := by
      intro j
      simpa only [Pi.zero_apply,Real.exp_zero,mul_one] using fits j
    apply le_trans _ good.le_boxDeg
    have eq : P.deg = lift (realize J h).η (difference P) + fixed P := by
      simp only [difference,map_sub,lift_apply_of,fixed,Presentation.deg]
      change η P.kernel + P.index - η P.A - Real.log P.q * dim S =
        η P.kernel - η P.A + (P.index - Real.log P.q * dim S)
      ring
    rw [eq]
    exact add_le_add_right (truncated_le P s n) _

theorem terms_bound {S : sub} (inside : isIn(S)) (b : ℝ) :
    (realize J h).boxDeg 0 S ≤ b ↔
      ∀ w, Term J S w → lift η w.1 + w.2 ≤ b := by
  refine ⟨fun le _ t => (term_high J h t).trans le,fun test => ?_⟩
  have ne := nonempty_fitsIn (𝒜 := realize J h) inside 0
  unfold boxDeg
  refine ciSup_le fun ⟨P,hP⟩ => ?_
  have bound : fixed P ≤ b - lift η (difference P) := by
    have goal := fixed_iff (A := realize J h) (I := Unit) (Z := fun _ => S) (fun _ => P)
      (b - lift η (difference P))
    simp only [Fintype.sum_unique] at goal
    refine goal.mpr fun s n => le_sub_iff_add_le'.mpr ?_
    apply test (difference P,truncated P s n)
    exact .matrix P.A P.p P.q P.map_eq (fun j => by simpa using hP j) s n
  change P.deg ≤ b
  change fixed P ≤ b - lift (realize J h).η (difference P) at bound
  simp only [fixed,difference,map_sub,lift_apply_of] at bound
  change η P.kernel + P.index - η P.A - Real.log P.q * dim S ≤ b
  linarith! only [bound]

theorem term_near {S : sub} (inside : isIn(S)) {b : ℝ}
    (lt : b < (realize J h).boxDeg 0 S) :
    ∃ w, Term J S w ∧ b < lift η w.1 + w.2 := by
  have fail := not_le.mpr lt
  rw [terms_bound J h inside] at fail
  push Not at fail
  exact fail

end HeightGeometry.Prices
