import GeometricEncoding

namespace OMA.S_oeis_a400778
set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
theorem primitive_graph_2 :
    ∀ mask : Fin 8, ∀ a b : Fin 20,
      primitiveGraph 2 mask.val a b ↔
        A400778Research.edgeRelation (primitiveEdges 2 mask.val) a b := by decide

#print axioms primitive_graph_2
end OMA.S_oeis_a400778
