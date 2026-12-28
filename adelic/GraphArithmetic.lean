import AxisOps
import PowerSumBounds

/-!
# What an isomorphism that fixes the frame must preserve

If a correspondence preserves the order, the three axes
and the diagonal, it respects ring expressions on the
graphs it identifies. In particular it must respect
the fixed power sums used for height.
-/

noncomputable section
open Set Function

namespace HeightGeometry.Coordinates
variable {R : Type} [CommRing R]
local notation "Sub" R:max => AddSubgroup (R × R × R)
variable {S : Type} [CommRing S] {e : Sub R ≃o Sub S}

def Framed (e : Sub R ≃o Sub S) : Prop :=
  e (X R) = X S ∧ e (Y R) = Y S ∧ e (Z R) = Z S ∧ e (D R) = D S

variable (h : Framed e) {a b : R} {c d : S}
include h

theorem Framed.zero : e (line 0) = line 0 := by
  rw [line_zero,e.map_sup,h.1,h.2.2.1,← line_zero]

theorem Framed.one : e (line 1) = line 1 := by
  rw [line_one,e.map_sup,h.2.2.2,h.2.2.1,← line_one]

theorem Framed.sub (ha : e (line a) = line c) (hb : e (line b) = line d) :
    e (line (a-b)) = line (c-d) := by
  rw [line_sub,line_sub]
  simp only [difference,toThird,e.map_inf,e.map_sup,h.1,h.2.1,h.2.2.1,h.2.2.2,ha,hb]

theorem Framed.mul (ha : e (line a) = line c) (hb : e (line b) = line d) :
    e (line (a*b)) = line (c*d) := by
  rw [line_mul,line_mul]
  simp only [product,toLastTwo,toThird,fromThird,e.map_inf,e.map_sup,h.1,h.2.1,
    h.2.2.1,h.2.2.2,ha,hb]

theorem Framed.add (ha : e (line a) = line c) (hb : e (line b) = line d) :
    e (line (a+b)) = line (c+d) := by
  simpa using h.sub ha (h.sub h.zero hb)

theorem Framed.nat (n : ℕ) : e (line (n:R)) = line (n:S) := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => simpa using h.add ih h.one

theorem Framed.pow (ha : e (line a) = line c) (n : ℕ) : e (line (a^n)) = line (c^n) := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => simpa only [pow_succ] using h.mul ih ha

variable {ι : Type} {x : ι → R} {y : ι → S}

theorem Framed.sum (hs : ∀ i, e (line (x i)) = line (y i)) (s : Finset ι) :
    e (line (∑ i ∈ s, x i)) = line (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using h.add (hs i) ih

theorem Framed.probe [Fintype ι] (hs : ∀ i, e (line (x i)) = line (y i)) (n : ℕ) :
    e (line (Powers.probe x n)) = line (Powers.probe y n) :=
  h.sum (fun i => h.mul (h.nat (Powers.weight i)) (h.pow (hs i) n)) Finset.univ

end HeightGeometry.Coordinates
