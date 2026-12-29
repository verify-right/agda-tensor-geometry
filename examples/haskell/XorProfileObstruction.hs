-- Run with: runghc XorProfileObstruction.hs
--
-- Regression against an unjustified common-frame realisation.
-- Sites A, B are binary and C = A xor B. Each pair AB, AC, BC is a coordinate
-- system of the same four patterns, and the profile with coefficient one on both
-- coordinates is the same profile in all three frames. A frame-independent scalar
-- assignment X, linear in each frame, would satisfy
--   X_A + X_B = X_A + X_C = X_B + X_C,
-- which forces X_A = X_B = X_C, while Var(X_A - X_B) in the AB frame is 2 log 2.
-- Rank modules do not assume such an assignment, so there is no contradiction there.
import Data.List (nub)

patterns :: [(Int, Int, Int)]
patterns = [(a, b, a `xor'` b) | a <- [0, 1], b <- [0, 1]]
  where xor' x y = (x + y) `mod` 2

main :: IO ()
main = do
  -- each pair of coordinates is injective on the four patterns
  let inj f = length (nub (map f patterns)) == 4
  print (inj (\(a, b, _) -> (a, b)), inj (\(a, _, c) -> (a, c)), inj (\(_, b, c) -> (b, c)))
  -- all integer solutions in a box of the three-equation system are constant
  let box = [-6 .. 6]
      sols = [(a, b, c) | a <- box, b <- box, c <- box, a + b == a + c, a + c == b + c]
  print (all (\(a, b, c) -> a == b && b == c) sols)
  -- within L2 distance delta of one vector, pairwise differences have norm <= 2 delta
  putStrLn ("minimal delta = " ++ show (sqrt (2 * log 2) / 2) ++ ", required variance = " ++ show (2 * log 2))
