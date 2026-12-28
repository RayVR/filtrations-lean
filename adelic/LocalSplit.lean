import LocalFactor

/-!
# Splitting a matrix modulo a prime power

Choose the pivot before the choice of rank module.
Keep the same row and column sets. The residual
matrix has one fewer active row.
-/

noncomputable section
open ValuedModule RankModule Matrix MetricLattice
namespace HeightGeometry.Tower

variable {O I J H : Type} [CommRing O] {M : RankModule O}
  [Fintype I] [Fintype J] [Fintype H]
open NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
  {n : ℕ}

omit [Fintype I] [Fintype J] in
theorem split_mod (p : Matrix I J (𝓞 F)) (s : Finset I)
    (active : ∀ i ∉ s, ∀ j, p i j ∈ v.asIdeal^n)
    (nz : ¬ ∀ i j, p i j ∈ v.asIdeal^n) :
    ∃ i ∈ s, ∃ j, ∃ (C : Matrix I Unit (𝓞 F)) (B : Matrix Unit J (𝓞 F))
      (Y : Matrix I J (𝓞 F)), C i () = 1 ∧ B () j = 1 ∧
      (∀ k, Y i k = 0) ∧ (∀ l, Y l j = 0) ∧
      (∀ l ∉ s, ∀ k, Y l k = 0) ∧
      ∀ l k, p l k - (Y + C * (p i j • B)) l k ∈ v.asIdeal^n := by
  classical
  obtain ⟨i,j,u,h⟩ := pivot v p nz
  have live : i ∈ s := Classical.byContradiction fun off => u (active _ off _)
  choose t ht using h
  let C : Matrix I Unit (𝓞 F) := Matrix.of fun l _ =>
    if l = i then 1 else if l ∈ s then t l j else 0
  let B : Matrix Unit J (𝓞 F) := Matrix.of fun _ k => if k = j then 1 else t i k
  let Y : Matrix I J (𝓞 F) := Matrix.of fun l k =>
    if l = i ∨ k = j ∨ l ∉ s then 0 else p l k - (C * (p i j • B)) l k
  refine ⟨i,live,j,C,B,Y,by simp [C],by simp [B],fun k => by simp [Y],
    fun l => by simp [Y],fun l hl k => by simp [Y,hl],fun l k => ?_⟩
  by_cases f : l = i
  · subst l
    by_cases g : k = j
    · subst k; simp [Y,C,B,Matrix.mul_apply]
    simpa [Y,C,B,Matrix.mul_apply,g] using ht i k
  by_cases w : l ∈ s
  · by_cases g : k = j
    · subst k
      simpa [Y,C,B,f,w,Matrix.mul_apply,mul_comm] using ht l j
    simp [Y,f,g,w]
  simpa [Y,C,B,f,w,Matrix.mul_apply] using active l w k

end HeightGeometry.Tower
