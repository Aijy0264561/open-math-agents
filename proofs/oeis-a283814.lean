import OMAStatements.S_oeis_a283814
import Mathlib

namespace OMA.A283814proof
open OMA.S_oeis_a283814

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem thm : type_of% @OMA.S_oeis_a283814.main := by
  decide +kernel

end OMA.A283814proof

theorem OMA.solution : type_of% @OMA.S_oeis_a283814.main := OMA.A283814proof.thm
