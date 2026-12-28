import CentralVariance

/-!
# The dimension on one central summand

Rank and nullity add within each summand. This applies even
when the summand itself has no finite presentation by steps.
-/

noncomputable section
open NumberField ValuedModule RankModule Matrix Discrete Gaussian
open GaussianModel.Definable GlobalLattices
open scoped NNReal
namespace HeightGeometry.Prices
variable {K : Type} [Field K] [NumberField K] {I J : Type} [Fintype I] [Fintype J]
  {G : GaussianModel K} {X Y : G.M.Sub Unit}
  (away : X ⊓ Y = ⊥)
  (parts : ∀ {H : Type} [Fintype H] (U : G.M.Sub H),
    (U ⊓ X.pow H) ⊔ (U ⊓ Y.pow H) = U)
  (fixed : ∀ g : LocalPerm, (G.action (PartitionProfile.Symmetry.ofLocalPerm g)).app X = X)
local notation "part(" U "," X ")" => (U ⊓ Sub.pow X _)
local notation "rank(" U "," X ")" => (dim part(U,X))
local notation "r(" A ")" => rank((GaussianModel.Definable.sub A),X)

omit [NumberField K]
theorem part_bounds (U : G.M.Sub I) (X : G.M.Sub Unit) :
    0 ≤ rank(U,X) ∧ rank(U,X) ≤ dim U :=
  ⟨dim_bot.symm.le.trans (dim_mono bot_le),dim_mono inf_le_left⟩

theorem part_le (U : G.M.Sub I) (p : Matrix J I K) (X : G.M.Sub Unit) :
    rank(U,X) ≤ rank((U.map p),X) + rank((U.infKer p),X) := by
  have h := Frame.part_modular U ⊥ p X
  simpa only [bot_inf_eq,dim_bot,add_zero] using! h

include away parts in
theorem part_nullity (U : G.M.Sub I) (p : Matrix J I K) :
    rank((U.map p),X) + rank((U.infKer p),X) = rank(U,X) := by
  have e {H : Type} [Fintype H] (A : G.M.Sub H) : rank(A,X)+rank(A,Y) = dim A :=
    (Frame.split_iff away A).mpr (parts A)
  exact le_antisymm (by linarith only [e U,e (U.map p),e (U.infKer p),part_le U p Y,
    dim_map_add_dim_infKer p U]) (part_le U p X)

theorem part_sum (A : G.M.Sub I) (B : G.M.Sub J) (X : G.M.Sub Unit) :
    rank((A.directSum B),X) = rank(A,X) + rank(B,X) := by
  have e : part((A.directSum B),X) = (part(A,X)).directSum part(B,X) := by
    simp only [Sub.ext_iff,Sub.pow,Sub.mem_inf,Sub.mem_directSum,Sub.mem_box,
      Sum.forall,Function.comp_apply]
    tauto
  rw [e,Sub.directSum,dim_pi,Fintype.sum_bool]
  exact add_comm _ _

include fixed in
theorem part_fixed (A : G.Definable) (g : LocalPerm) : r((g • A)) = r(A) := by
  let f := G.action (PartitionProfile.Symmetry.ofLocalPerm g)
  have e : f.app (X.pow A.ι) = X.pow A.ι := by
    have b := f.isLax.map_box (fun _ : A.ι => X)
    exact b.trans (congrArg Sub.box (funext fun _ => fixed g))
  change dim (f.app A.sub ⊓ X.pow A.ι) = _
  have z := f.dim_app part((A.sub),X)
  rw [f.app_inf,e] at z
  exact z

end HeightGeometry.Prices
