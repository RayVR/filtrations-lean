import PencilAnchors

/-!
# Exact height on a rational pencil

Two endpoints suffice as references for all sequences.
The criterion includes sequences whose heights have no
finite bound. The logarithmic height is in units of k!.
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

local notation "l" => (heightShare N)

theorem constant_divisor_test {T : X.M.Sub Unit}
    (ht : IsDefinableFrom X.steps T) {x : X} {b : ℝ} (cost : HeightLE x b)
    (m : ℕ → ℕ) (pos : ∀ k, 0 < m k) :
    (1-heightShare m) * (movingDivisor X m).excess x (ofConst U (indicator T)) ≤
      heightShare m * b := by
  obtain ⟨_,big,rate,vol⟩ := share_limit m pos
  exact moving_scaled_bound ht m _ big rate vol cost

include ha hc hd h g left in
theorem pencil_height_share (diff : C ≠ D) (b : ℝ) :
    HeightLE Y₁ b ↔ (1-l)*r ≤ l*b := by
  constructor
  · intro cost
    obtain ⟨T,_,defined,eq⟩ := pencil_endpoint ha hc hd h g left
    rw [← eq]
    exact constant_divisor_test defined cost N (fun k => pencilSize_pos (left k))
  intro le
  obtain ⟨mem,_,num,den⟩ := share_limit N (fun k => pencilSize_pos (left k))
  have pos : 0 < l := by
    refine mem.1.lt_of_ne fun zero => ?_
    rw [← zero,zero_mul,sub_zero,one_mul] at le
    exact (interval_width h g diff).not_ge le
  have rate : Tendsto (fun k => Real.log (N k) / H(k)) U (𝓝 ((1-l)/l)) := by
    refine (den.div num pos.ne').congr fun k => ?_
    have nonneg : 0 ≤ Real.log (N k) := Real.log_nonneg (by exact_mod_cast pencilSize_pos (left k))
    change Real.log (N k) / (H(k) + Real.log (N k)) / (H(k) / (H(k) + Real.log (N k))) = _
    field_simp
  obtain ⟨E,cost⟩ := pencil_box_upper ha hc hd h g
  have bd : HeightLE Y₁ ((1-l)/l*r) :=
    indicator_height_bound (fun k => Real.log (N k)) (fun k => Y(p k,q k))
      (fun k => (cost _ _ (left k)).1)
      (pencil_represents p q) (E := E) (fun k => (cost _ _ (left k)).2) rate
  have ub : (1-l)/l*r ≤ b := by rwa [div_mul_eq_mul_div,div_le_iff₀' pos]
  intro Λ
  simpa using (bd Λ).trans (show _ ≤ b from by simpa using ub)

include ha hc hd h g left in
theorem pencil_height_exact (diff : C ≠ D) {a : ℝ} (pos : 0 ≤ a)
    (rate : Tendsto (fun k => Real.log (N k)/H(k)) U (𝓝 a)) (b : ℝ) :
    HeightLE Y₁ b ↔ a*r ≤ b := by
  rw [pencil_height_share ha hc hd h g left diff,share_rate N rate pos]
  have eq : 1 - 1/(1+a) = 1/(1+a) * a := by field_simp; ring
  rw [eq,mul_assoc,mul_le_mul_iff_right₀ (by positivity : 0 < 1/(1+a))]

include ha hc hd h g left in
theorem pencil_height_from_endpoints (diff : C ≠ D) (b : ℝ) :
    HeightLE Y₁ b ↔ ∀ T : X.M.Sub Unit, T = Y(0,1) ∨ T = Y(1,0) →
      ∀ m : ℕ → ℕ, (∀ k, 0 < m k) →
        (1-heightShare m) * (movingDivisor X m).excess Y₁ (ofConst U (indicator T)) ≤
          heightShare m * b := by
  constructor
  · intro cost T ends
    apply constant_divisor_test _ cost
    rcases ends with rfl | rfl <;> exact (pencil_defined ha hc hd).map _
  intro all
  obtain ⟨T,ends,_,eq⟩ := pencil_endpoint ha hc hd h g left
  rw [pencil_height_share ha hc hd h g left diff,← eq]
  exact all T ends N (fun k => pencilSize_pos (left k))

include ha hc hd h g left in
theorem pencil_outside (diff : C ≠ D) (zero : l = 0) :
    Y₁ ∉ closure {y : X | ∃ b, HeightLE y b} := by
  obtain ⟨T,_,defined,eq⟩ := pencil_endpoint ha hc hd h g left
  let score := fun y => (movingDivisor X N).excess y (ofConst U (indicator T))
  have bound : {y : X | ∃ b, HeightLE y b} ⊆ {y : X | score y ≤ 0} := by
    rintro y ⟨b,cost⟩
    have test := constant_divisor_test defined cost N (fun k => pencilSize_pos (left k))
    change score y ≤ 0
    simpa only [score,zero,sub_zero,one_mul,zero_mul] using test
  intro mem
  have le : score Y₁ ≤ 0 :=
    closure_minimal bound (isClosed_le (by unfold score BusemannPairing.excess; fun_prop)
      continuous_const) mem
  simp only [zero,sub_zero,one_mul] at eq
  exact (interval_width h g diff).not_ge (eq.symm.trans_le le)

end JetGeometry
