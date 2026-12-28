import SiteInjection

/-!
# Independent choices of the copies at different sites

An array of copies has the same profile up to local permutation
when the selection of indices depends on the site.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Finset
namespace HeightGeometry.Frame
variable {I J : Type} [Fintype I] [Fintype J]
  {a : I → Site} (ha : Injective a) (x : I → ℝ)
local notation "at₀(" i "," j ")" => (relabelSite (slot Nat.pairEquiv.toEmbedding j) i)
local notation "cell(" i ")" => (Finsupp.single i (1:ℝ))
local notation "vector" => (∑ i, Finsupp.single (a i) (x i))

omit [Fintype I] [Fintype J] in
theorem slot_injective (w : I → J → ℕ) (hw : ∀ i, Injective (w i)) (inj : Injective a) :
    Injective (fun p : I × J => at₀(a p.1,w p.1 p.2)) := by
  rintro ⟨i,j⟩ ⟨l,k⟩ h
  change ((a i).1,Nat.pairEquiv (w i j,(a i).2)) =
    ((a l).1,Nat.pairEquiv (w l k,(a l).2)) at h
  have e := Prod.mk.inj (Nat.pairEquiv.injective (Prod.mk.inj h).2)
  obtain rfl := inj (Prod.ext (Prod.mk.inj h).1 e.2)
  exact Prod.ext rfl (hw _ e.1)

theorem copy_single (i : Site) (t : ℝ) (j : ℕ) :
    copy (Finsupp.single i t) j = Finsupp.single at₀(i,j) t :=
  Finsupp.mapDomain_single

include ha in
theorem transversal_profile (l : J ↪ ℕ) (w : I → J → ℕ) (hw : ∀ i, Injective (w i)) :
    ∃ g : LocalPerm, g • ofCoeffs (∑ j, copy vector (l j)) =
      ofCoeffs (∑ p : I × J, x p.1 • copy cell(a p.1) (w p.1 p.2)) := by
  obtain ⟨g,h⟩ := assigned (slot_injective (fun _ => l) (fun _ => l.injective) ha)
    (slot_injective w hw ha) (fun _ => rfl) (fun p => x p.1)
  have eq : (∑ p : I × J, Finsupp.single at₀(a p.1,l p.2) (x p.1)) =
      ∑ j, copy vector (l j) := by
    rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro j _
    change _ = move (slot Nat.pairEquiv.toEmbedding (l j)) vector
    rw [map_sum]
    exact sum_congr rfl fun i _ => (copy_single (a i) (x i) (l j)).symm
  refine ⟨g,?_⟩
  rw [← eq,h]
  simp only [copy_single,Finsupp.smul_single,smul_eq_mul,mul_one]

end HeightGeometry.Frame
