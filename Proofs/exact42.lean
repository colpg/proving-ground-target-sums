import Cuts.exact42_by_bounds
import Proofs.upper42
import Proofs.lower42
-- The closing proof of cut exact42_by_bounds: written from names, and judged like any other answer.

theorem TargetSums.exact42 : TargetSums.exact42.Statement := TargetSums.exact42_by_bounds TargetSums.upper42 TargetSums.lower42
