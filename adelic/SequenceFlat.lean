import ConeProductLaw
import SiteRelabel

/-!
# Countably many copies of a flat

At each site of the sequence the first copy carries
one point and the second copy carries the tail.
Only finitely many entries are nonzero. The image
of every flat in the cone of profile sums is flat.
-/

noncomputable section
open Discrete Discrete.PartitionProfile CatZeroCone
open scoped CatZeroCone RealInnerProductSpace NNReal
namespace HeightGeometry.Frame

variable {K : Type} [Field K] {G : GaussianModel K} {x y z w : G.M.Filtration}
local notation "C(" i "," x ")" => (Symmetry.copy i • x)
local notation "R(" a "," x ")" => (Symmetry.rotation a • x)
local notation "self(" x ")" =>
  (GaussianModel.IsSelfSimilar (G := G) (fun c : ℝ≥0 => c • x))
local notation "dot(" a "," i ")" => ((UnitPair.toFun a i : ℝ≥0) : ℝ)
local notation "emb(" x "," y ")" => (C(0,x) ∔ C(1,y))

namespace ProfileSum
variable {T : Set G.M.Filtration}

def place : ℕ → Symmetry
  | 0 => Symmetry.copy 0
  | n+1 => Symmetry.copy 1 * place n

inductive Sequence (G : GaussianModel K) (T : Set G.M.Filtration) : G.M.Filtration → Prop
  | nil : Sequence G T 0
  | cons {x y : G.M.Filtration} : x ∈ T → Sequence G T y → Sequence G T emb(x,y)

namespace Sequence
variable (closed : IsFlat T) (inside : ∀ x ∈ T, ProfileSum G x)

include inside in
theorem generated (u : Sequence G T x) : ProfileSum G x := by
  induction u with
  | nil => exact ProfileSum.zero G
  | cons e _ i => exact (inside _ e).pair i

include closed inside in
theorem sum (u : Sequence G T x) (v : Sequence G T y) : Sequence G T (x ∔ y) := by
  induction u generalizing y with
  | nil => simpa using v
  | @cons a b ha hb ih =>
    cases v with
    | nil => simpa using cons ha hb
    | cons hc hd =>
      rw [(product (inside _ ha) (generated inside hb) (inside _ hc) (generated inside hd)).1]
      exact cons (closed.coneAdd_mem ha hc) (ih hd)

include closed inside in
theorem linear (u : Sequence G T x) (v : Sequence G T y) (s : Sequence G T z) :
    Splits x y z := by
  induction u generalizing y z with
  | nil => simp [Splits]
  | cons ha hb ih =>
    cases v with
    | nil => simp [Splits]
    | cons hc hd =>
      cases s with
      | nil => simp [Splits]
      | cons he hf =>
        have ac := inside _ ha
        have bc := generated inside hb
        have cc := inside _ hc
        have dc := generated inside hd
        have ec := inside _ he
        have fc := generated inside hf
        unfold Splits
        rw [(product ac bc cc dc).1,(product ec fc (join ac cc) (join bc dc)).2,
          (product ec fc ac bc).2,(product ec fc cc dc).2,closed.additive he ha hc,ih hd hf]
        ring

include closed inside in
theorem flat : IsFlat {z | Sequence G T z} :=
  ⟨nil,fun _ _ u v => sum closed inside u v,fun _ _ _ a b c => linear closed inside b c a⟩

include closed in
theorem position (u : x ∈ T) (i : ℕ) : Sequence G T (place i • x) := by
  induction i with
  | zero => simpa [place,group_smul_zero] using cons u (nil (G := G))
  | succ n h => simpa [place,mul_smul,group_smul_zero] using cons closed.zero_mem h
end Sequence

theorem pair_flat (u : ProfileSum G x) (v : ProfileSum G y) :
    ∃ T : Set G.M.Filtration, IsFlat T ∧
    ∀ i, place i • x ∈ T ∧ place i • y ∈ T := by
  have e : Splits x y 0 := by simp [Splits]
  obtain ⟨D,d,a,b,_⟩ := e.exists_isFlat
  let T := D ∩ {z | ProfileSum G z}
  have t : IsFlat T := ⟨⟨d.zero_mem,zero G⟩,fun _ _ p q =>
    ⟨d.coneAdd_mem p.1 q.1,join p.2 q.2⟩,fun _ _ _ p q r => d.additive p.1 q.1 r.1⟩
  exact ⟨_,Sequence.flat t (fun _ k => k.2),fun i =>
    ⟨Sequence.position t ⟨a,u⟩ i,Sequence.position t ⟨b,v⟩ i⟩⟩

end ProfileSum
end HeightGeometry.Frame
