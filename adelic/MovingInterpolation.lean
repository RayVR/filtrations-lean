import SimpleInterpolation
import FibreMass

/-!
# Fixed points and moving points for polynomial interpolation

In each finite configuration choose a coordinate with no pole
on it. The old points remain simple fixed points. The next n
points record the first n values of a binary sequence.
The old points can include any finite set at each stage.
-/

noncomputable section
open NumberField ParabolicBundle Filter Matrix OnePoint
open scoped MatrixGroups

namespace JetGeometry

variable {F : Type} [Field F] [Infinite F] {p q : OnePoint F}

local notation "g(" γ ")" => RationalMap.mobius γ

private theorem finite_interpolation (ne : p ≠ q) (S : Finset (OnePoint F))
    (hp : p ∈ S) (hq : q ∈ S) (n : ℕ) :
    ∃ (γ : GL (Fin 2) F) (v : ℕ → OnePoint F) (f : (ℕ → Bool) → RationalMap F),
      (∀ a, (f a).degree ≤ 2 * S.card + n + 1) ∧
      (∀ a s, s ∈ S → f a (g(γ) s) = g(γ) s ∧
        (f a).multiplicity (g(γ) s) (g(γ) s) = 1) ∧
      ∀ a i, i < n → f a (g(γ) (v i)) = g(γ) (if a i then p else q) := by
  classical
  obtain ⟨pole,out⟩ := Infinite.exists_notMem_finset S
  obtain ⟨γ,atPole⟩ := pole_frame pole
  let g := RationalMap.mobius γ
  have inj : Function.Injective g := fun _ _ e => MulAction.injective γ (by simpa [g] using e)
  let T := (S.image g).preimage OnePoint.some OnePoint.coe_injective.injOn
  have coord (s) (hs : s ∈ S) : ∃ c : F, c ∈ T ∧ (c : OnePoint F) = g s := by
    have finite : g s ≠ ∞ := fun eq => out (inj (eq.trans (by simpa [g] using atPole.symm)) ▸ hs)
    obtain ⟨c,eq⟩ := OnePoint.ne_infty_iff_exists.mp finite
    exact ⟨c,Finset.mem_preimage.mpr (Finset.mem_image.mpr ⟨s,hs,eq.symm⟩),eq⟩
  obtain ⟨a,ha,ea⟩ := coord p hp
  obtain ⟨b,hb,eb⟩ := coord q hq
  have diff : a ≠ b := by
    intro equal
    rw [equal,eb] at ea
    exact ne (inj ea.symm)
  let u := (Set.infinite_univ.sdiff T.finite_toSet).natEmbedding
  let v : ℕ ↪ F := u.trans (Function.Embedding.subtype (· ∈ Set.univ \ (T : Set F)))
  let w := fun (x : ℕ → Bool) (i : Fin n) => if x i then a else b
  choose f degree old fresh using fun x => simple_interpolation T ha hb diff (Fin.valEmbedding.trans v)
    (fun j => (u j.val).property.2) (w x)
  refine ⟨γ,fun i => γ⁻¹ • (v i : OnePoint F),f,fun x => ?_,fun x s hs => ?_,fun x i hi => ?_⟩
  · have count : T.card ≤ S.card := by
      unfold T
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le ..).trans Finset.card_image_le
    have le := degree x
    rw [Fintype.card_fin] at le
    omega
  · obtain ⟨c,hc,eq⟩ := coord s hs
    change f x (g s) = g s ∧ (f x).multiplicity (g s) (g s) = 1
    rw [← eq]
    exact old x c hc
  have go : g (γ⁻¹ • (v i : OnePoint F)) = v i := by simp [g]
  change f x (g _) = g _
  rw [go]
  have value : f x (v i) = (w x ⟨i,hi⟩ : OnePoint F) := fresh x ⟨i,hi⟩
  rw [value]
  simp only [w]
  split <;> assumption

variable [Countable F]

/-- After any fixed point has entered the list, all sequences
give the same simple fixed point there. The moving points are
common to the entire family. -/
theorem moving_interpolation (ne : p ≠ q) (T : ℕ → Finset (OnePoint F)) :
    ∃ (γ : ℕ → GL (Fin 2) F) (v : ℕ → ℕ → OnePoint F)
        (f : (ℕ → Bool) → ℕ → RationalMap F),
      (∀ a n, (f a n).degree ≤ 2 * (T n).card + 3 * n + 5) ∧
      (∀ s, ∀ᶠ n in atTop, ∀ a, f a n (g(γ n) s) = g(γ n) s ∧
        (f a n).multiplicity (g(γ n) s) (g(γ n) s) = 1) ∧
      (∀ n s, s ∈ T n → ∀ a, f a n (g(γ n) s) = g(γ n) s ∧
        (f a n).multiplicity (g(γ n) s) (g(γ n) s) = 1) ∧
      ∀ a i, ∀ᶠ n in atTop, f a n (g(γ n) (v n i)) = g(γ n) (if a i then p else q) := by
  classical
  let : Countable (OnePoint F) := inferInstanceAs (Countable (Option F))
  obtain ⟨e,onto⟩ := exists_surjective_nat (OnePoint F)
  let S := fun n => insert p (insert q ((Finset.range n).image e ∪ T n))
  choose γ v f degree old fresh using fun n => finite_interpolation ne (S n)
    (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)) n
  refine ⟨γ,v,fun x n => f n x,fun a n => ?_,fun s => ?_,fun n s hs a => ?_,fun a i => ?_⟩
  · have count : (S n).card ≤ n + (T n).card + 2 := by
      have image : ((Finset.range n).image e).card ≤ n :=
        Finset.card_image_le.trans (Finset.card_range n).le
      have union := (Finset.card_union_le ((Finset.range n).image e) (T n)).trans
        (Nat.add_le_add image le_rfl)
      exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ
        ((Finset.card_insert_le ..).trans (Nat.succ_le_succ union)))
    have le := degree n a
    change (f n a).degree ≤ 2 * (T n).card + 3 * n + 5
    omega
  · obtain ⟨k,rfl⟩ := onto s
    filter_upwards [eventually_gt_atTop k] with n hn
    exact fun a => old n a _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hn,rfl⟩))))
  · exact old n a _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ hs)))
  filter_upwards [eventually_gt_atTop i] with n hn
  exact fresh n a i hn

end JetGeometry
