import BasisGain

/-!
# Common shifts of all basis weights

For a spanning family each basis contains exactly the
number of rows. A common translation therefore changes
the optimum by a fixed multiple of the translation.
-/

noncomputable section
open Set Matrix Module

namespace HeightGeometry.Bases
variable {K I R : Type} [Field K] [Fintype R]
  {v : I → Matrix R Unit K} (span : Submodule.span K (range v) = ⊤)

include span

theorem basis_size {b : Finset I} (h : Full K v b) :
    b.card = Fintype.card R := by
  rw [full_size h,span]
  simp [Module.finrank_matrix]

variable [Fintype I]

theorem best_constant (c : ℝ) : best K v (fun _ => c) = Fintype.card R * c := by
  obtain ⟨b,h,e⟩ := attained K v (fun _ => c)
  rw [← e,Finset.sum_const,basis_size span h,nsmul_eq_mul]

theorem translate (c : ℝ) (x : I → ℝ) :
    best K v (fun i => c+x i) = Fintype.card R*c + best K v x := by
  obtain ⟨b,h,e⟩ := attained K v (fun i => c+x i)
  obtain ⟨d,k,p⟩ := attained K v x
  apply le_antisymm
  · rw [← e,Finset.sum_add_distrib,Finset.sum_const,basis_size span h,nsmul_eq_mul]
    exact add_le_add le_rfl (le_best h x)
  have z := le_best k (fun i => c+x i)
  rwa [Finset.sum_add_distrib,Finset.sum_const,basis_size span k,nsmul_eq_mul,p] at z

end HeightGeometry.Bases
