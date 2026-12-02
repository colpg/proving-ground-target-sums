import Cuts.exact101_by_bounds
import Proofs.upper101
import Proofs.lower101
-- The closing proof of cut exact101_by_bounds: written from names, and judged like any other answer.

theorem TargetSums.exact101 : TargetSums.exact101.Statement := TargetSums.exact101_by_bounds TargetSums.upper101 TargetSums.lower101
