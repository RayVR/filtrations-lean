import SplitScale
import New.Foundations.RankModule.Definable

/-!
# A common source for two flags

The rows (1,1) and (t,1) act on A ⊕ D. The lift of a subspace
by the first row maps to its scaled image by the second.
The same source will serve at every prime.
-/

noncomputable section
open ValuedModule RankModule Matrix MetricLattice RealFiltration
namespace JetGeometry
variable {F : Type} [Field F] {M : RankModule F} {A D : M.Sub Unit}
local notation "J" => (Unit ⊕ Unit)

def scaleRow {R : Type} [CommRing R] (t : R) : Matrix Unit J R :=
  (t • (1 : Matrix Unit Unit R)).fromCols 1

def splitLift (A D S : M.Sub Unit) : M.Sub J :=
  (A.directSum D).infComap (scaleRow 1) S


theorem scaleRow_apply {R : Type} [CommRing R] {N : RankModule R} (t : R)
    (x : J → N.Carrier) : (scaleRow t).onTuples x = t • (x ∘ Sum.inl) + x ∘ Sum.inr := by
  simp [scaleRow,onTuples_fromCols]

theorem scaleRow_algebra {R : Type} [CommRing R] [Algebra R F] (t : R) :
    (scaleRow t).mapAlgebraMap F = scaleRow (algebraMap R F t) := by
  ext i j
  cases j <;> simp [scaleRow,Matrix.fromCols]
  rw [Algebra.smul_def,mul_one]

theorem splitLift_top : splitLift A D ⊤ = A.directSum D := by
  ext x
  simp [splitLift,Sub.mem_infComap]

theorem splitLift_mono : Monotone (splitLift A D) :=
  fun _ _ le => Sub.infComap_mono le_rfl le

theorem splitLift_mem {S : M.Sub Unit} {x : J → M.Carrier} :
    x ∈ splitLift A D S ↔ x ∘ Sum.inl ∈ A ∧ x ∘ Sum.inr ∈ D ∧
      x ∘ Sum.inl + x ∘ Sum.inr ∈ S := by
  simp only [splitLift,Sub.mem_infComap,Sub.mem_directSum,scaleRow_apply,one_smul,and_assoc]

variable (h : IsCompl A D)
include h

theorem splitLift_scaled {t : F} (ht : t ≠ 0) (S : M.Sub Unit) :
    (splitLift A D S).map (scaleRow t) = (splitScale h t ht).app S := by
  refine Sub.ext fun x => ?_
  simp only [Sub.mem_map,splitLift_mem,scaleRow_apply,splitScale_mem]
  constructor
  · rintro ⟨u,⟨ha,hd,hs⟩,eq⟩
    exact ⟨_,ha,_,hd,hs,eq⟩
  rintro ⟨a,ha,d,hd,hs,eq⟩
  exact ⟨Sum.elim a d,⟨ha,hd,hs⟩,eq⟩

theorem splitLift_add (S : M.Sub Unit) : (splitLift A D S).map (scaleRow 1) = S := by
  rw [splitLift_scaled h one_ne_zero]
  refine Sub.ext fun x => ?_
  rw [splitScale_mem h]
  simp only [one_smul]
  constructor
  · rintro ⟨_,_,_,_,hs,rfl⟩
    exact hs
  intro hs
  obtain ⟨a,ha,d,hd,eq⟩ := split_sum h x
  rw [Sub.pow_unit] at ha hd
  exact ⟨a,ha,d,hd,eq.symm ▸ hs,eq⟩

theorem splitLift_rank (S : M.Sub Unit) : dim (splitLift A D S) = dim S := by
  let V := splitLift A D S
  have ker : V.infKer (scaleRow 1) = ⊥ := by
    refine le_bot_iff.mp fun x hx => Sub.mem_bot.mpr ?_
    obtain ⟨mem,hx⟩ := Sub.mem_infKer.mp hx
    obtain ⟨ha,hd,_⟩ := splitLift_mem.mp mem
    have eq : (1:F) • (x ∘ Sum.inl) + x ∘ Sum.inr = (1:F) • (0 : Unit → M.Carrier) + 0 := by
      simpa only [scaleRow_apply,smul_zero,add_zero] using hx
    have ma : x ∘ Sum.inl ∈ A.pow Unit := by rwa [Sub.pow_unit]
    have md : x ∘ Sum.inr ∈ D.pow Unit := by rwa [Sub.pow_unit]
    obtain ⟨l,r⟩ := split_unique h ma (zero_mem _) md (zero_mem _) one_ne_zero eq
    funext i
    cases i with
    | inl j => exact congrFun l j
    | inr j => exact congrFun r j
  have rank := dim_map_add_dim_infKer (scaleRow 1) V
  rw [ker,dim_bot,add_zero,show V.map (scaleRow 1) = S from splitLift_add h S] at rank
  exact rank.symm

end JetGeometry
