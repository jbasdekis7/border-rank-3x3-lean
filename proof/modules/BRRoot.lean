import Upper
import BRLower

theorem OMA.solution : type_of% @OMA.S_aist_border_rank_3x3_matrix_multiplication.main := by
  exact ⟨OMA.S_aist_border_rank_3x3_matrix_multiplication.Smirnov.upper, BR.lower⟩
