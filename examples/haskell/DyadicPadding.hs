-- runghc examples/haskell/DyadicPadding.hs
-- One local map from m copies of a y-dimensional space to x coordinates.
import Data.Ratio ((%))

type Matrix = [[Rational]]

pad :: Int -> Int -> Int -> Matrix -> Matrix
pad x y m a = map expand a ++ replicate y (replicate (m * (x+y)) 0)
  where
    expand row = concat [replicate x 0 ++ take y (drop (j*y) row) | j <- [0..m-1]]

project :: Int -> Int -> Int -> Matrix -> Matrix
project x y m = map shrink . take x
  where
    shrink row = concat [take y (drop (j*(x+y)+x) row) | j <- [0..m-1]]

main :: IO ()
main = do
  let a = [[1%2, -2, 1, 0]]
      b = pad 1 2 2 a
      heightOne r = abs r <= 2 && fromInteger (round (2*r)) == 2*r
  if project 1 2 2 b == a && all heightOne (concat b)
    then mapM_ print b
    else fail "padding changed entries or exceeded height one"
