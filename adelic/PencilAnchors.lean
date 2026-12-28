import PencilLimits

/-!
# Two fixed reference points suffice on the pencil

Choose the larger coordinate along the ultrafilter.
The corresponding endpoint gives a determinant with
that absolute value. The divisor of this determinant
makes the height inequality sharp.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule MetricLattice RealFiltration
  CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {A C D : X.M.Sub Unit}
  (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (g : IsCompl A C)
local notation "I" => (C ⊓ D)
local notation "r" => (dim C - dim I)
local notation "U" => (hyperfilter ℕ)
local notation "Y(" a "," b ")" => (pencilSpace A C D (a : F) (b : F))
variable {p q u s : ℕ → ℤ} (left : ∀ k, IsCoprime (p k) (q k)) (right : ∀ k, IsCoprime (u k) (s k))

local notation "Y₁" => (pencilPoint (X := X) A C D p q)
local notation "Y₂" => (pencilPoint (X := X) A C D u s)
local notation "N" => (fun k => pencilSize (p k) (q k))
local notation "H(" k ")" => ((Nat.factorial k : ℝ))

local notation "d(" a "," b ")" => (ofConst U (indicator Y(a,b)) : X)
local notation "l" => (heightShare N)

theorem choose_endpoint : ∃ a b : ℤ, ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧
      IsCoprime a b ∧ ∀ᶠ k in U, (p k*b - q k*a).natAbs = N k := by
  have order : ∀ᶠ k in U, (q k).natAbs ≤ (p k).natAbs ∨ (p k).natAbs ≤ (q k).natAbs :=
    Eventually.of_forall fun _ => le_total _ _
  rcases Ultrafilter.eventually_or.mp order with first | second
  · refine ⟨0,1,.inl ⟨rfl,rfl⟩,⟨0,1,by norm_num⟩,?_⟩
    filter_upwards [first] with k hk
    simp [pencilSize,max_eq_left hk]
  refine ⟨1,0,.inr ⟨rfl,rfl⟩,⟨1,0,by norm_num⟩,?_⟩
  filter_upwards [second] with k hk
  simp [pencilSize,max_eq_right hk]

include ha hc hd h g left in
theorem pencil_endpoint :
    ∃ T : X.M.Sub Unit, (T = Y(0,1) ∨ T = Y(1,0)) ∧
      IsDefinableFrom X.steps T ∧
      (1-l) * (movingDivisor X N).excess Y₁ (ofConst U (indicator T)) = (1-l)*r := by
  obtain ⟨a,b,ends,prim,det⟩ := choose_endpoint (p := p) (q := q)
  refine ⟨Y(a,b),?_,(pencil_defined ha hc hd).map _,?_⟩
  · rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl (by simp)
    exact .inr (by simp)
  let u' := fun _ : ℕ => a
  let s' := fun _ : ℕ => b
  have fixed : pencilPoint (X := X) A C D u' s' = d(a,b) :=
    (pencil_represents u' s').unique (Represents.const _) (fun _ => rfl)
  have good (k : ℕ) : IsCoprime (u' k) (s' k) := prim
  have pos : ∀ k, 0 < N k := fun k => pencilSize_pos (left k)
  have ne : ∀ᶠ k in U, p k*s' k - q k*u' k ≠ 0 := by
    filter_upwards [det] with k hk
    exact Int.natAbs_pos.mp (hk.symm ▸ pos k)
  obtain ⟨_,big,_,rate⟩ := share_limit N pos
  have full := pencil_profile ha hc hd h g left good N pos _ big rate
  rw [BusemannPairing.excess,one_mul,← fixed,pencil_inner h g left good ne]
  refine tendsto_nhds_unique full ((rate.mul_const r).congr' ?_)
  filter_upwards [det] with k hk
  dsimp only [s',u']
  rw [hk,Nat.gcd_self]

end JetGeometry
