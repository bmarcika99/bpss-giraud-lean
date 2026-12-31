import QHD.Log.TangentResidue
import QHD.StacksBridge.NormalMultiplication
import QHD.StacksBridge.AffineForest
import QHD.StacksBridge.ChainSections

/-! # Local calculations independent of global descent

This target can be checked directly on top of SymbolObstruction.
It includes the ideal-module construction, affine forest exactness
and the two-pointed component calculation. -/

#print axioms QHD.StacksBridge.OpenCech.Forest.affine_glue
#print axioms QHD.StacksBridge.chain_glue_of_reading
