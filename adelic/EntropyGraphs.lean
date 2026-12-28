import EntropyBlock

/-!
# Graphs at one opposite in every entropy cone

The same finite patterns work in every cone. Their squared
distance is twice the logarithm of the field size times the
rank distance. The vertical complement is a common opposite.
-/

noncomputable section
open CatZeroCone ModP ModP.EntropyCone Discrete Discrete.PartitionProfile
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Entropy
variable (X : Type*) [CatZeroCone X] [EntropyCone X]
local notation "at₀(" x ")" => (point X (ofCoeffs x))
local notation "bits(" S ")" => (Finsupp.indicator S (fun _ _ => (1:ℝ)))

theorem profile_opposite (g : LocalPerm) (x : Site →₀ ℝ) :
    IsOpposite (point X (g • ofCoeffs x)) (point X (g • ofCoeffs (-x))) := by
  have h := isOpposite_map_neg (fun z => at₀(z)) (fun a b => point_add a b) x
  rw [← smul_point,← smul_point,IsOpposite,← group_smul_coneAdd]
  exact (congrArg (g • ·) h).trans (group_smul_zero g)

theorem profile_distance (g : LocalPerm) (x y : Site →₀ ℝ)
    (h : ∀ i, (x-y) i = 0 ∨ (x-y) i = 1 ∨ (x-y) i = -1) :
    dist (point X (g • ofCoeffs x)) (point X (g • ofCoeffs y)) ^ 2 = siteVariance (x-y) := by
  rw [← smul_point,← smul_point,(isometry_smul X g).dist_eq,difference,signs _ _ h]

theorem graph_points (k I : Type) [Field k] [Fintype k] [Fintype I] :
    ∃ (r : PartitionProfile) (p : Matrix I I k → PartitionProfile),
      ∀ A, IsOpposite (point X (p A)) (point X r) ∧
        ‖point X (p A)‖ ^ 2 = Fintype.card I * Real.log (Fintype.card k) ∧
        ∀ B, dist (point X (p A)) (point X (p B)) ^ 2 =
          2 * ((A-B).rank : ℝ) * Real.log (Fintype.card k) := by
  classical
  obtain ⟨ξ,u,binary,size,pair⟩ := Flags.graph_frames (Pi.basisFun k I)
  let g (P : Matrix I I k) := u (Matrix.toLin' P)
  refine ⟨g 0 • ofCoeffs (-ξ),fun P => g P • ofCoeffs ξ,fun A => ⟨?_,?_,?_⟩⟩
  · have eq : g 0 • ofCoeffs (-ξ) = g A • ofCoeffs (-ξ) :=
      congrArg Prod.fst (pair (Matrix.toLin' 0) (Matrix.toLin' A)).1
    rw [eq]
    exact profile_opposite ..
  · change ‖point X (g A • ofCoeffs ξ)‖ ^ 2 = _
    rw [← smul_point,norm_group_smul,← size]
    exact signs X ξ fun i => (binary i).imp_right Or.inl
  intro B
  obtain ⟨f,x,y,l,r,h,e⟩ := (pair (Matrix.toLin' A) (Matrix.toLin' B)).2
  have a : g A • ofCoeffs ξ = f • ofCoeffs x := congrArg Prod.fst l
  have b : g B • ofCoeffs ξ = f • ofCoeffs y := congrArg Prod.fst r
  change dist (point X (g A • ofCoeffs ξ)) (point X (g B • ofCoeffs ξ)) ^ 2 = _
  rw [a,b,profile_distance X f x y h,e,← map_sub]
  rfl

end HeightGeometry.Entropy
