import SplitScale
import New.Foundations.RankModule.Definable

/-!
# A fixed linear relation measures motion in a splitting

Let C and D both complement A. The coordinates (b,a,d)
satisfy b ∈ A ∩ (C + D), a ∈ A, d ∈ D and a + d ∈ C.
The output b + d determines all three coordinates.
The condition b = n a gives the scaled copy of C.
-/

noncomputable section
open RankModule ValuedModule Matrix MetricLattice RealFiltration

namespace JetGeometry
variable {F : Type} [Field F] {M : RankModule F} {A C D S : M.Sub Unit}

local notation "J" => (Unit ⊕ Unit ⊕ Unit)

/-- The three rows on a triple select b, select a,
and return b + d, respectively. -/
def firstRow (R : Type) [CommRing R] : Matrix Unit J R :=
  (1 : Matrix Unit Unit R).fromCols 0

def secondRow (R : Type) [CommRing R] : Matrix Unit J R :=
  (0 : Matrix Unit Unit R).fromCols ((1 : Matrix Unit Unit R).fromCols 0)

def sumRow (R : Type) [CommRing R] : Matrix Unit J R :=
  (1 : Matrix Unit Unit R).fromCols ((0 : Matrix Unit Unit R).fromCols 1)

def splitRelation (A C D : M.Sub Unit) : M.Sub J :=
  (A ⊓ (C ⊔ D)).directSum
    ((A.directSum D).infComap ((1 : Matrix Unit Unit F).fromCols 1) C)

variable {𝒰 : Set (M.Sub Unit)}

theorem splitRelation_defined (ha : IsDefinableFrom 𝒰 A)
    (hc : IsDefinableFrom 𝒰 C) (hd : IsDefinableFrom 𝒰 D) :
    IsDefinableFrom 𝒰 (splitRelation A C D) :=
  (ha.inf (hc.sup hd)).directSum ((ha.directSum hd).infComap _ hc)

local notation "x₀" x:max => x ∘ Sum.inl
local notation "x₁" x:max => x ∘ Sum.inr ∘ Sum.inl
local notation "x₂" x:max => x ∘ Sum.inr ∘ Sum.inr

theorem splitRelation_mem {x : J → M.Carrier} :
    x ∈ splitRelation A C D ↔
      (x₀ x ∈ A ∧ x₀ x ∈ C ⊔ D) ∧ (x₁ x ∈ A ∧ x₂ x ∈ D) ∧ x₁ x + x₂ x ∈ C := by
  simp [splitRelation,Sub.mem_infComap,onTuples_fromCols,Function.comp_assoc]

theorem sumRow_apply (x : J → M.Carrier) :
    (sumRow F).onTuples x = x₀ x + x₂ x := by
  simp [sumRow,onTuples_fromCols,Function.comp_assoc]

theorem firstRow_apply (x : J → M.Carrier) :
    (firstRow F).onTuples x = x₀ x := by
  simp [firstRow,onTuples_fromCols]

theorem secondRow_apply (x : J → M.Carrier) :
    (secondRow F).onTuples x = x₁ x := by
  simp [secondRow,onTuples_fromCols,Function.comp_assoc]

variable (h : IsCompl A D) (g : IsCompl A C)

include h g in
theorem splitRelation_injective {W : M.Sub J} (hw : W ≤ splitRelation A C D) :
    dim (W.map (sumRow F)) = dim W := by
  have ker : W.infKer (sumRow F) = ⊥ := by
    refine le_bot_iff.mp fun x hx => Sub.mem_bot.mpr ?_
    obtain ⟨mem,zero⟩ := Sub.mem_infKer.mp hx
    obtain ⟨⟨hb,_⟩,⟨ha,hd⟩,hc⟩ := splitRelation_mem.mp (hw mem)
    rw [sumRow_apply] at zero
    have beq : x₀ x = 0 := by
      have hd' : x₀ x ∈ D := neg_eq_of_add_eq_zero_left zero ▸ neg_mem hd
      exact Sub.mem_bot.mp (h.inf_eq_bot ▸ (Sub.mem_inf.mpr ⟨hb,hd'⟩) : x₀ x ∈ (⊥ : M.Sub Unit))
    have deq : x₂ x = 0 := by simpa only [beq,zero_add] using zero
    rw [deq,add_zero] at hc
    have aeq : x₁ x = 0 :=
      Sub.mem_bot.mp (g.inf_eq_bot ▸ (Sub.mem_inf.mpr ⟨ha,hc⟩) : x₁ x ∈ (⊥ : M.Sub Unit))
    funext i
    rcases i with (i | i | i)
    · exact congrFun beq i
    · exact congrFun aeq i
    exact congrFun deq i
  simpa only [ker,dim_bot,add_zero] using dim_map_add_dim_infKer (sumRow F) W

theorem splitScale_interval {t : F} (ht : t ≠ 0) :
    C ⊓ D ≤ (splitScale h t ht).app C ∧ (splitScale h t ht).app C ≤ C ⊔ D := by
  constructor
  · intro x hx
    obtain ⟨hc,hd⟩ := Sub.mem_inf.mp hx
    exact (splitScale_mem h ht).mpr ⟨0,zero_mem _,x,hd,by simpa,by simp⟩
  intro x hx
  obtain ⟨a,_,d,hd,hc,rfl⟩ := (splitScale_mem h ht).mp hx
  have hd' : d ∈ C ⊔ D := (le_sup_right : D ≤ C ⊔ D) hd
  have ha : a ∈ C ⊔ D := by simpa using! sub_mem ((le_sup_left : C ≤ C ⊔ D) hc) hd'
  exact add_mem (subspace_smul t ha) hd'

include g in
/-- In the fixed space of triples restrict the output to S.
The middle kernel contains all triples above the intersection
with the moving subspace. The last kernel maps into C ∩ D. -/
theorem splitRelation_ranks (S : M.Sub Unit) {t : F} (ht : t ≠ 0) :
    let W := (splitRelation A C D).infComap (sumRow F) S
    let K := W.infKer (firstRow F - t • secondRow F)
    let V := K.infKer (firstRow F)
    dim W ≤ dim ((C ⊔ D) ⊓ S) ∧
      dim ((splitScale h t ht).app C ⊓ S) ≤ dim K ∧ dim V ≤ dim ((C ⊓ D) ⊓ S) := by
  intro W K V
  have inc : K ≤ W := Sub.infComap_le_left ..
  have last : V ≤ K := Sub.infComap_le_left ..
  have base : W ≤ splitRelation A C D := Sub.infComap_le_left ..
  refine ⟨?_,?_,?_⟩
  · rw [← splitRelation_injective h g base]
    apply dim_mono
    rintro _ hy
    obtain ⟨x,hx,rfl⟩ := Sub.mem_map.mp hy
    obtain ⟨mem,hs⟩ := Sub.mem_infComap.mp hx
    obtain ⟨⟨_,hb⟩,⟨_,hd⟩,_⟩ := splitRelation_mem.mp mem
    exact Sub.mem_inf.mpr ⟨by rw [sumRow_apply]; exact add_mem hb ((le_sup_right : D ≤ C ⊔ D) hd),hs⟩
  · rw [← splitRelation_injective h g (inc.trans base)]
    apply dim_mono
    intro x hx
    obtain ⟨hy,hs⟩ := Sub.mem_inf.mp hx
    obtain ⟨a,ha,d,hd,hc,rfl⟩ := (splitScale_mem h ht).mp hy
    have b : t • a ∈ C ⊔ D := by
      have hd' : d ∈ C ⊔ D := (le_sup_right : D ≤ C ⊔ D) hd
      simpa using! sub_mem ((splitScale_interval h ht).2 hy) hd'
    let u : J → M.Carrier := Sum.elim (t • a) (Sum.elim a d)
    have image : (sumRow F).onTuples u = t • a + d := sumRow_apply _
    refine Sub.mem_map.mpr ⟨u,Sub.mem_infKer.mpr ⟨Sub.mem_infComap.mpr
      ⟨splitRelation_mem.mpr ⟨⟨subspace_smul t ha,b⟩,⟨ha,hd⟩,hc⟩,image.symm ▸ hs⟩,?_⟩,image⟩
    rw [map_sub,_root_.map_smul,LinearMap.sub_apply,LinearMap.smul_apply,firstRow_apply,
      secondRow_apply]
    exact sub_self (t • a)
  rw [← splitRelation_injective h g (last.trans (inc.trans base))]
  apply dim_mono
  rintro _ hy
  obtain ⟨x,hx,rfl⟩ := Sub.mem_map.mp hy
  obtain ⟨hk,beq⟩ := Sub.mem_infKer.mp hx
  obtain ⟨hw,rel⟩ := Sub.mem_infKer.mp hk
  obtain ⟨mem,hs⟩ := Sub.mem_infComap.mp hw
  obtain ⟨_,⟨_,hd⟩,hc⟩ := splitRelation_mem.mp mem
  rw [firstRow_apply] at beq
  rw [map_sub,_root_.map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    firstRow_apply,secondRow_apply,beq,zero_sub,neg_eq_zero] at rel
  have aeq := (smul_eq_zero.mp rel).resolve_left ht
  rw [aeq,zero_add] at hc
  exact Sub.mem_inf.mpr ⟨by rw [sumRow_apply,beq,zero_add]; exact Sub.mem_inf.mpr ⟨hc,hd⟩,hs⟩

end JetGeometry
