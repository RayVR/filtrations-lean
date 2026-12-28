import New.Foundations.RankModule.Definable
import New.Foundations.RankModule.Dimension

/-!
# One coordinate controls all finite powers

A function on subspaces can gain value when a pair
passes to its relative image and preimage. If dimension
dominates the function in one coordinate, the same
bound holds in every power. Equality propagates through
both operations.
-/

noncomputable section
open RankModule ValuedModule MetricLattice Matrix
namespace HeightGeometry.Frame
variable {R : Type} [CommRing R] {M : RankModule R} {I J : Type} [Fintype I] [Fintype J]
  (f : ∀ {I : Type} [Fintype I], M.Sub I → ℝ)
  (law : ∀ {I J : Type} [Fintype I] [Fintype J] (U : M.Sub I) (p : Matrix J I R) (V : M.Sub J),
    f U + f V ≤ f (U.mapSup p V) + f (U.infComap p V))
  (zero : ∀ {I : Type} [Fintype I], f (⊥ : M.Sub I) = 0)
  (c : ℝ)
  (one : ∀ U : M.Sub Unit, f U ≤ dim U * c)

include law zero one

theorem power_bound (U : M.Sub I) : f U ≤ dim U * c := by
  classical
  suffices ∀ s : Finset I, (∀ x ∈ U, ∀ i ∉ s, x i = 0) → f U ≤ dim U * c from
    this .univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing U with
  | empty =>
    intro a
    have b : U = ⊥ := le_bot_iff.mp (fun x u => Sub.mem_bot.mpr
      (funext fun i => a x u i (Finset.notMem_empty i)))
    rw [b,zero,dim_bot,zero_mul]
  | @insert i s _ ih =>
    intro a
    let p : Matrix Unit I R := Matrix.of fun _ j => if j = i then 1 else 0
    have k := law U p ⊥
    rw [zero,add_zero] at k
    have h : f (U.infKer p) ≤ dim (U.infKer p) * c := by
      apply ih
      intro x u j l
      obtain ⟨v,z⟩ := Sub.mem_infKer.mp u
      by_cases w : j = i
      · subst j
        simpa [onTuples_apply,p,ite_smul] using congrFun z ()
      exact a x v j (by simpa only [Finset.mem_insert,not_or] using And.intro w l)
    have e := congrArg (· * c) (dim_map_add_dim_infKer p U)
    rw [add_mul] at e
    exact k.trans ((add_le_add (one (U.map p)) h).trans e.le)

theorem exact_pair {U : M.Sub I} {V : M.Sub J} (p : Matrix J I R)
    (a : f U = dim U * c) (b : f V = dim V * c) :
    f (U.mapSup p V) = dim (U.mapSup p V) * c ∧
    f (U.infComap p V) = dim (U.infComap p V) * c := by
  have s := power_bound f law zero c one (U.mapSup p V)
  have t := power_bound f law zero c one (U.infComap p V)
  have e : dim (U.mapSup p V) + dim (U.infComap p V) = dim U + dim V :=
    val_mapSup_add_val_infComap U p V
  have u := congrArg (· * c) e
  simp only [add_mul] at u
  constructor <;> linarith only [law U p V,s,t,u,a,b]

theorem exact_diagram {S : Set (M.Sub Unit)}
    (whole : ∀ {J : Type} [Fintype J], f (⊤ : M.Sub J) = dim (⊤ : M.Sub J) * c)
    (base : ∀ U ∈ S, f U = dim U * c) {U : M.Sub I} (u : IsDefinableFrom S U) :
    f U = dim U * c := by
  induction u with
  | of_mem a => exact base _ a
  | bot => rw [zero,dim_bot,zero_mul]
  | top => exact whole
  | mapSup _ p _ a b => exact (exact_pair f law zero c one p a b).1
  | infComap _ p _ a b => exact (exact_pair f law zero c one p a b).2

end HeightGeometry.Frame
