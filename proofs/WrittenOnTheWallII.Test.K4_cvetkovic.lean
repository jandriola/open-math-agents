import FormalConjectures.WrittenOnTheWallII.Test

/-! The characteristic determinant factors into four linear terms. -/

open SimpleGraph Matrix Polynomial

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.K4_cvetkovic := by
  let s : Multiset ℝ := ↑([3, -1, -1, -1] : List ℝ)
  have h : ((completeGraph (Fin 4)).adjMatrix ℝ).charpoly = (s.map (X - C ·)).prod := by
    simp [charpoly, det_succ_row_zero, Fin.sum_univ_succ, charmatrix_apply, Fin.succAbove, s, map_ofNat]
    ring
  rw [cvetkovic, h, roots_multiset_prod_X_sub_C]
  norm_num [s]
