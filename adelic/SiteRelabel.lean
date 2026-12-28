import New.Model.Gaussian.Profile.Copies

/-!
# Relabelling the copies of a coefficient vector

An injection of the indices gives an injection of the sites
that keeps their alphabet sizes. A local permutation has
the same effect on the profile of any fixed vector.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Filter
open scoped NNReal

namespace HeightGeometry.Frame
local notation "Vec" => (Site →₀ ℝ)


/-- Transport the coefficients to the chosen copy. -/
def move (e : ℕ ↪ ℕ) : Module.End ℝ Vec := Finsupp.lmapDomain ℝ ℝ (relabelSite e)

theorem move_twice (e f : ℕ ↪ ℕ) (ξ : Vec) :
    move f (move e ξ) = move (e.trans f) ξ :=
  (Finsupp.mapDomain_comp (f := relabelSite e) (g := relabelSite f)).symm

theorem move_profile (e : ℕ ↪ ℕ) (ξ : Vec) :
    ∃ g : LocalPerm, g • ofCoeffs ξ = ofCoeffs (move e ξ) := by
  suffices ∀ᶠ D in atTop, relabelOn e D • ofCoeffs ξ = ofCoeffs (move e ξ) by
    obtain ⟨D,h⟩ := this.exists
    exact ⟨_,h⟩
  apply eventually_relabelOn_smul
  intro t ω ω'
  rw [ofCoeffs_iff,ofCoeffs_iff,sitePartition_iff]
  have inImage (n) : move e ξ (relabelSite e n) = ξ n :=
    Finsupp.mapDomain_apply_of_injective (relabelSite e).injective ξ n
  have outside (n) (h : n ∉ Set.range (relabelSite e)) : move e ξ n = 0 :=
    Finsupp.mapDomain_of_notMem_range ξ n h
  constructor
  · intro h
    refine ⟨fun n hn => h _ (by rwa [inImage]),fun le n hn => h _ (by rwa [outside _ hn])⟩
  rintro ⟨h,k⟩ n le
  by_cases mem : n ∈ Set.range (relabelSite e)
  · obtain ⟨m,rfl⟩ := mem
    rw [inImage] at le
    exact h m le
  rw [outside _ mem] at le
  exact k le n mem

/-- A coordinate in a product indexing the disjoint copies. -/
def slot {I : Type} (f : I × ℕ ↪ ℕ) (i : I) : ℕ ↪ ℕ :=
  ⟨fun n => f (i,n),fun _ _ eq => (Prod.mk.inj (f.injective eq)).2⟩

/-- The inverse of the even and odd decomposition. -/
def parity : Fin 2 × ℕ ≃ ℕ where
  toFun p := indexCopy p.1 p.2
  invFun n := (Fin.ofNat 2 n,n / 2)
  left_inv := by
    rintro ⟨i,n⟩
    apply Prod.ext
    · apply Fin.ext
      change (2*n+i.val) % 2 = i.val
      omega
    change (2*n+i.val) / 2 = n
    omega
  right_inv n := Nat.div_add_mod n 2

theorem double (ξ : Vec) :
    ∃ g : Symmetry, g • NNReal.sqrt 2 • ofCoeffs ξ =
      ofCoeffs (∑ a : Fin 2, move (indexCopy a) ξ) := by
  obtain ⟨c,h₀,h₁⟩ := UnitPair.exists_mul_sqrt_eq 1 1
  have val (a : Fin 2) : c a * NNReal.sqrt 2 = 1 := by
    fin_cases a
    · simpa [one_add_one_eq_two] using h₀
    simpa [one_add_one_eq_two] using h₁
  refine ⟨Symmetry.rotation c,?_⟩
  have sc : NNReal.sqrt 2 • ofCoeffs ξ = ofCoeffs (NNReal.sqrt 2 • ξ) :=
    by simpa using nnreal_smul_smul_ofCoeffs (NNReal.sqrt 2) 1 ξ
  rw [sc,rotate_ofCoeffs]
  congr 1
  rw [rotateCoeffs,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  change c a • move (indexCopy a) (NNReal.sqrt 2 • ξ) = move (indexCopy a) ξ
  rw [NNReal.smul_def,NNReal.smul_def,map_smul,smul_smul,← NNReal.coe_mul,val,NNReal.coe_one,one_smul]

end HeightGeometry.Frame
