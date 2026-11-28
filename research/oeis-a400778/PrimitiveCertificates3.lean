import GeometricEncoding

namespace OMA.S_oeis_a400778
set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
theorem primitive_graph_3 :
    ∀ mask : Fin 32, ∀ a b : Fin 30,
      primitiveGraph 3 mask.val a b ↔
        A400778Research.edgeRelation (primitiveEdges 3 mask.val) a b := by decide

#print axioms primitive_graph_3
end OMA.S_oeis_a400778
