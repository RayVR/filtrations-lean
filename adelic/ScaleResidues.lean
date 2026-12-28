import New.Lift.FullNorm.Rules

/-!
# An integer change of scale on one coordinate

If n is prime to p, multiplication by n on the first coordinate
of a pair preserves its uniform distribution modulo p.
-/

noncomputable section
open LatticeBox Discrete

namespace JetGeometry

variable {R : Type} [AddCommGroup R] {p n : ℕ} {V U : SampleSpace → R}

/-- The Bézout identity gives a right inverse after every additive
quotient that kills multiples of p. -/
theorem scale_uniform (joint : UniformMod p (pair V U)) (cop : p.Coprime n) :
    UniformMod p (pair (n • V) U) := by
  let L : R × R →+ R × R :=
    .mk' (fun x => (n • x.1,x.2)) (fun x y => by simp [smul_add])
  change UniformMod p (L ∘ pair V U)
  refine ⟨joint.dependsOnFinite.comp _,fun π onto killed => ?_⟩
  have surj : Function.Surjective (π.comp L) := by
    obtain ⟨a,b,eq⟩ := cop.isCoprime
    intro z
    obtain ⟨⟨v,u⟩,rfl⟩ := onto z
    refine ⟨(b • v,u),?_⟩
    have inv : p • (a • v) + n • (b • v) = v := by
      rw [← natCast_zsmul,← natCast_zsmul,smul_smul,smul_smul,← add_smul,
        mul_comm _ a,mul_comm _ b,eq,one_smul]
    have eq' : p • (a • v,(0:R)) + L (b • v,u) = (v,u) :=
      Prod.ext inv (by simp [L])
    have seen := congrArg π eq'
    rwa [map_add,killed,zero_add] at seen
  exact joint.uniform_comp (π.comp L) surj fun x => by rw [AddMonoidHom.comp_apply,
    map_nsmul,killed]

end JetGeometry
