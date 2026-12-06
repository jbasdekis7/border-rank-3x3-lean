import ExactRoot

example : (type_of% @_root_.OMA.solution) =
    (type_of% @_root_.OMA.S_aist_border_rank_3x3_matrix_multiplication.main) := rfl

example : type_of% @_root_.OMA.S_aist_border_rank_3x3_matrix_multiplication.main := OMA.solution

#print axioms OMA.solution
