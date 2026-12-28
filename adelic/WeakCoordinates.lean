import ProfileTests

/-!
# A unique solution with arbitrarily weak individual tests

Use r equal digit profiles on separate coordinates of the same
vector. Each mark receives just one coordinate at a fixed scale.
The ratio of its prescribed value to the Cauchy bound is 1/√r.
The joint criterion still recovers the filtration of all r coordinates.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open ModP DigitProfile Discrete Filter
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (A : FiltrationCone F)
  {r : ℕ}

local notation "θ" => window 1 1 2
local notation "e[" i "]" => (Pi.single i θ : Fin r → DigitProfile)

/-- Each coordinate has squared norm log 2. Its pairing with the
whole profile is also log 2. -/
theorem coordinate_profiles :
    (∑ i : Fin r, e[i]) = (fun _ => θ) ∧
    profileInner (fun _ : Fin r => θ) (fun _ => θ) = r*Real.log 2 ∧
    ∀ i : Fin r, profileInner e[i] e[i] = Real.log 2 ∧
      profileInner e[i] (fun _ => θ) = Real.log 2 := by
  have total : (∑ i : Fin r, e[i]) = fun _ => θ := by
    ext j : 1
    simp [Finset.sum_apply,Pi.single_apply]
  have self := isSupportedIn_window 1 1 2
  refine ⟨total,?_,?_⟩
  · rw [profileInner_eq_profileMass (fun _ => self)]
    simp [profileMass,logMass_window one_pos (by norm_num : (1:ℝ) ≤ 2)]
  intro i
  have le : e[i] ≤ (fun _ : Fin r => θ) := by
    intro j
    by_cases eq : j = i <;> simp [eq]
  have own (j) : (e[i] j).IsSupportedIn (e[i] j) := by
    by_cases eq : j = i
    · simpa [eq] using self
    simp [eq,IsSupportedIn]
  have mass : profileMass e[i] = Real.log 2 := by
    unfold profileMass
    rw [Finset.sum_eq_single i]
    · simp [logMass_window one_pos (by norm_num : (1:ℝ) ≤ 2)]
    · intro j _ ne
      simp [ne,logMass,logInner]
    simp
  rw [profileInner_eq_profileMass own,profileInner_eq_profileMass (fun j => self.of_le (le j)),mass]
  exact ⟨rfl,rfl⟩

/-- A single digit on the interval (1,2] has full norm on a
suitable vector in every finite dimension. -/
theorem full_digit_vector (κ : Type) [Fintype κ] :
    ∃ V : SampleSpace → κ → 𝓞 F, A.HasFullNorm (fun _ => θ) V := by
  have compact : IsCompactlySupported (fun _ : κ => θ) :=
    ⟨one_pos,fun _ => isSupportedIn_window 1 1 2⟩
  obtain ⟨V,_,full,_⟩ := exists_independent_of_eventually
    (DependsOnFinite.const (0 : κ → 𝓞 F)) (eventually_hasFullNorm (A := A) compact)
  exact ⟨V,full⟩

/-- The marks are distinct, and every prescribed value is strictly
below its individual bound. No mark has a second test. -/
theorem weak_coordinates (many : 1 < r) :
    ∃ (T : OnePoint (𝓞 F) → A → ℝ → Prop) (Ω : LimitBundleFiltration A),
      jointBound T ‖Ω‖ 0 ∧ Ω.MeetsConditions T 0 ∧ ‖Ω‖^2 = r*Real.log 2 ∧
      (∀ Ψ : LimitBundleFiltration A, Ψ.MeetsConditions T 0 → ‖Ψ‖ ≤ ‖Ω‖ → Ψ = Ω) ∧
      (∃ p : ℕ × Fin r ↪ OnePoint (𝓞 F), ∀ j, ∃ u, T (p j) u (Real.log 2)) ∧
      (∀ s u b v c, T s u b → T s v c → u = v ∧ b = c) ∧
      ∀ s u b, T s u b → b = Real.log 2 ∧ ‖u‖^2 = b ∧
        r*b^2 = (‖Ω‖*‖u‖)^2 ∧ b < ‖Ω‖*‖u‖ := by
  obtain ⟨V,full⟩ := full_digit_vector A (Fin r)
  obtain ⟨total,value,pair⟩ := coordinate_profiles (r := r)
  rw [← total] at full value pair
  have size := full.norm_sq_eq.trans value
  have each (i : Fin r) : ‖A.digitPoint e[i] V‖^2 = Real.log 2 ∧
      profileInner e[i] (∑ l : Fin r, e[l]) = Real.log 2 := by
    have le : e[i] ≤ ∑ l : Fin r, e[l] :=
      Finset.single_le_sum (f := fun l : Fin r => e[l]) (fun _ _ => zero_le)
        (Finset.mem_univ i)
    rw [(full.of_le le).norm_sq_eq]
    exact pair i
  let p : ℕ × Fin r ↪ OnePoint (𝓞 F) :=
    ⟨fun j => ((Encodable.encode j : ℕ) : 𝓞 F),
      OnePoint.coe_injective.comp (Nat.cast_injective.comp Encodable.encode_injective)⟩
  let x := A.digitPoint (∑ i : Fin r, e[i]) V
  let T (s : OnePoint (𝓞 F)) (u : A) (b : ℝ) :=
    ∃ j, s = p j ∧ u = A.digitPoint e[j.2] V ∧ b = Real.log 2
  have hit (j) : T (p j) (A.digitPoint e[j.2] V)
      (profileInner e[j.2] (∑ i : Fin r, e[i])) := ⟨j,rfl,rfl,(each j.2).2⟩
  have satisfies : (const x).MeetsConditions T 0 := by
    refine ⟨hasFiniteDegree_const x,?_⟩
    intro I _ s u b ok inj
    rw [sub_zero,parabolicDegree_const]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨j,_,h,k⟩ := ok i
    have le : e[j.2] ≤ ∑ l : Fin r, e[l] :=
      Finset.single_le_sum (f := fun l : Fin r => e[l]) (fun _ _ => zero_le)
        (Finset.mem_univ j.2)
    rw [h,k,full.inner_digitPoint_of_le le le_rfl,(each j.2).2]
  have bound := bound_of_meets satisfies (norm_const x).le
  have unique := ((profile_tests full p hit).mp bound).2
  refine ⟨T,const x,?_,satisfies,?_,?_,⟨p,fun j => ⟨_,j,rfl,rfl,rfl⟩⟩,?_,?_⟩
  · rwa [norm_const]
  · rw [norm_const]; exact size
  · rw [norm_const]; exact unique
  · rintro _ _ _ _ _ ⟨i,rfl,rfl,rfl⟩ ⟨j,h,rfl,rfl⟩
    rw [p.injective h]
    exact ⟨rfl,rfl⟩
  rintro _ _ _ ⟨j,rfl,rfl,rfl⟩
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have id : r*(Real.log 2)^2 = (‖const x‖*‖A.digitPoint e[j.2] V‖)^2 := by
    rw [mul_pow,norm_const,(each j.2).1,show ‖x‖^2 = _ from size]
    ring
  refine ⟨rfl,(each j.2).1,id,?_⟩
  apply lt_of_pow_lt_pow_left₀ 2
    (mul_nonneg (CatZeroCone.norm_nonneg _) (CatZeroCone.norm_nonneg _))
  rw [← id]
  exact lt_mul_of_one_lt_left (pow_pos pos 2) (by exact_mod_cast many)

end JetGeometry
