import Numeric
namespace A097399Numeric
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem subchunk_0_3 : checkTree 7 [-4, 0] [-3, -2, -1, 1, 2, 3, 4] = true := by
  decide +kernel
#print axioms subchunk_0_3
end A097399Numeric
