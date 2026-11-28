import SubChunk00
import SubChunk01
import SubChunk02
import SubChunk03
import SubChunk04
import SubChunk05
import SubChunk06
import SubChunk07
namespace A097399Numeric
theorem chunk_0 : checkTree 8 [-4] [-3, -2, -1, 0, 1, 2, 3, 4] = true := by
  change (checkTree 7 [-4, -3] [-2, -1, 0, 1, 2, 3, 4] && (checkTree 7 [-4, -2] [-3, -1, 0, 1, 2, 3, 4] && (checkTree 7 [-4, -1] [-3, -2, 0, 1, 2, 3, 4] && (checkTree 7 [-4, 0] [-3, -2, -1, 1, 2, 3, 4] && (checkTree 7 [-4, 1] [-3, -2, -1, 0, 2, 3, 4] && (checkTree 7 [-4, 2] [-3, -2, -1, 0, 1, 3, 4] && (checkTree 7 [-4, 3] [-3, -2, -1, 0, 1, 2, 4] && (checkTree 7 [-4, 4] [-3, -2, -1, 0, 1, 2, 3] && true)))))))) = true
  rw [subchunk_0_0, subchunk_0_1, subchunk_0_2, subchunk_0_3, subchunk_0_4, subchunk_0_5, subchunk_0_6, subchunk_0_7]
  rfl
#print axioms chunk_0
end A097399Numeric
