import ShearRegular
import RelativeAction

/-!
# Simultaneous preservation of all divisor pairings

Both dilations are taken in the same relabelled copy.
Only their actions on the regular coordinates differ.
The conclusion holds for every positive integer sequence,
including a sequence chosen after the actions.
-/

noncomputable section
open Discrete Discrete.PartitionProfile NumberField IsDedekindDomain ValuedModule RankModule
  MetricLattice RealFiltration CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
variable {A C D : X.M.Sub Unit}
  (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (g : IsCompl A C)
  (a : ℕ → ℕ) (m : ℕ → ℕ)
local notation "U" => (hyperfilter ℕ)
local notation "t" => (fun k => (1 + (Nat.factorial k : F) * (a k : F)))
local notation "ht" => (fun k => factorial_shear_nonzero (F := F) k (a k))
local notation "f" => (splitEquiv h t ht)
local notation "j" => (splitEquiv g t ht)
local notation "Q" => (movingDivisor X m)

variable (σ : ℕ → LocalPerm)
local notation "ρ" => (relabelEquiv X σ)
local notation "T" => (Equiv.trans ρ (Equiv.trans f (Equiv.symm ρ)))
local notation "V" => (Equiv.trans ρ (Equiv.trans j (Equiv.symm ρ)))
local notation "e" => (regularAction T (conjugate_regular X h σ t ht))
local notation "i" => (regularAction V (conjugate_regular X g σ t ht))

include ha hc hd h g in
theorem shear_joint {P : ℕ → X} (orig : PreservesPrimeData X P i)
    (dest : PreservesPrimeData X P e) (y x : X) :
    (Q).pair (e y) (e x) = (Q).pair (i y) (i x) := by
  have split : ∀ᶠ k in U, m k ≤ 1 ∨ 2 ≤ m k :=
    Eventually.of_forall fun _ => by omega
  rcases Ultrafilter.eventually_or.mp split with small | large
  · rw [moving_trivial X m small,moving_trivial X m small,
      dest.2.2.1.map_inner,orig.2.2.1.map_inner]
  have pos : ∀ᶠ k in U, 0 < Real.log (m k) := by
    filter_upwards [large] with k hk
    exact Real.log_pos (by exact_mod_cast (show 1 < m k from hk))
  rw [moving_product X m pos,moving_product X m pos (i y) (i x),
    (regular_coordinates T (conjugate_regular X h σ t ht) y).1,
    (regular_coordinates T (conjugate_regular X h σ t ht) x).1,
    (regular_coordinates T (conjugate_regular X h σ t ht) y).2,
    (regular_coordinates T (conjugate_regular X h σ t ht) x).2,
    (regular_coordinates V (conjugate_regular X g σ t ht) y).1,
    (regular_coordinates V (conjugate_regular X g σ t ht) x).1,
    (regular_coordinates V (conjugate_regular X g σ t ht) y).2,
    (regular_coordinates V (conjugate_regular X g σ t ht) x).2]
  congr 1
  change (Q).pair ((ρ).symm (f (ρ (boundedPart y)))) ((ρ).symm (f (ρ (boundedPart x)))) =
    (Q).pair ((ρ).symm (j (ρ (boundedPart y)))) ((ρ).symm (j (ρ (boundedPart x))))
  rw [← moving_relabel X m σ ((ρ).symm _) ((ρ).symm _),
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    ← moving_relabel X m σ ((ρ).symm _) ((ρ).symm _),
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,← relabel_regular,← relabel_regular]
  exact shear_regular ha hc hd h g a m large _ _

end JetGeometry
