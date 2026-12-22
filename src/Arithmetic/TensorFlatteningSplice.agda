{-# OPTIONS --safe --without-K #-}
-- Adjoining a leg of dimension 1 does not change the flattening rank when the new leg is a column leg.
--
--   rk (ins-sel ds es bs) (splice ds es T) ≡ rk bs T                       (`rank-splice`)
--
-- `splice ds es T` (`Arithmetic.SquarePriceTransport`) inserts a leg of dimension 1 after the legs ds; the new
-- leg is not selected by `ins-sel`.  The rows are unchanged and the columns gain the factor Fin 1, so the two
-- flattenings differ by the index maps `rowIn`, `colOut` and their inverses `rowOut`, `colIn`; reindexing
-- (`Arithmetic.RationalRankMono.rank-reindex`) in both directions gives equal ranks.  The cases ds = [] (a leg in
-- front) and es = [] (a leg at the end) are the push laws of T. Eto, *The Integers We Thought We Knew*, v1,
-- Definition 3.2 (law (push)), https://hexagonmath.org/pdf/2612.04265v1#page=9 , for a flattening preflat.
module Arithmetic.TensorFlatteningSplice where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties using (≤-antisym)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Tensor.Index using (Shape; Index)
open import Arithmetic.TensorFlattening
open import Arithmetic.RationalRankMono using (rank-reindex; rank-cong)
import Arithmetic.SquarePriceTransport QS as Transport
open Transport using (splice; drop-mid; insert-mid; drop-insert-mid)
open import Tensor.Finite QS using (Tensor)

-- The new leg is a column leg.
ins-sel : ∀ ds es → Sel (ds ++ es) → Sel (ds ++ 1 ∷ es)
ins-sel [] es bs = false , bs
ins-sel (d ∷ ds) es (t , bs) = t , ins-sel ds es bs

rowIn : ∀ ds es (bs : Sel (ds ++ es)) → Index (inS (ds ++ 1 ∷ es) (ins-sel ds es bs)) → Index (inS (ds ++ es) bs)
rowIn [] es bs r = r
rowIn (d ∷ ds) es (true , bs) (i , r) = i , rowIn ds es bs r
rowIn (d ∷ ds) es (false , bs) r = rowIn ds es bs r

rowOut : ∀ ds es (bs : Sel (ds ++ es)) → Index (inS (ds ++ es) bs) → Index (inS (ds ++ 1 ∷ es) (ins-sel ds es bs))
rowOut [] es bs r = r
rowOut (d ∷ ds) es (true , bs) (i , r) = i , rowOut ds es bs r
rowOut (d ∷ ds) es (false , bs) r = rowOut ds es bs r

colOut : ∀ ds es (bs : Sel (ds ++ es)) → Index (outS (ds ++ 1 ∷ es) (ins-sel ds es bs)) → Index (outS (ds ++ es) bs)
colOut [] es bs (k , c) = c
colOut (d ∷ ds) es (true , bs) c = colOut ds es bs c
colOut (d ∷ ds) es (false , bs) (j , c) = j , colOut ds es bs c

colIn : ∀ ds es (bs : Sel (ds ++ es)) → Index (outS (ds ++ es) bs) → Index (outS (ds ++ 1 ∷ es) (ins-sel ds es bs))
colIn [] es bs c = zero , c
colIn (d ∷ ds) es (true , bs) c = colIn ds es bs c
colIn (d ∷ ds) es (false , bs) (j , c) = j , colIn ds es bs c

rowIn-Out : ∀ ds es bs r → rowIn ds es bs (rowOut ds es bs r) ≡ r
rowIn-Out [] es bs r = refl
rowIn-Out (d ∷ ds) es (true , bs) (i , r) = cong (i ,_) (rowIn-Out ds es bs r)
rowIn-Out (d ∷ ds) es (false , bs) r = rowIn-Out ds es bs r

colOut-In : ∀ ds es bs c → colOut ds es bs (colIn ds es bs c) ≡ c
colOut-In [] es bs c = refl
colOut-In (d ∷ ds) es (true , bs) c = colOut-In ds es bs c
colOut-In (d ∷ ds) es (false , bs) (j , c) = cong (j ,_) (colOut-In ds es bs c)

-- Merging the spliced indices inserts the fresh coordinate into the merged index.
merge-ins : ∀ ds es bs r c →
  drop-mid ds es (merge (ds ++ 1 ∷ es) (ins-sel ds es bs) r c) ≡ merge (ds ++ es) bs (rowIn ds es bs r) (colOut ds es bs c)
merge-ins [] es bs r (zero , c) = refl
merge-ins [] es bs r (suc () , c)
merge-ins (d ∷ ds) es (true , bs) (i , r) c = cong (i ,_) (merge-ins ds es bs r c)
merge-ins (d ∷ ds) es (false , bs) r (j , c) = cong (j ,_) (merge-ins ds es bs r c)

-- The inverse direction.
ins-merge : ∀ ds es bs r c →
  merge (ds ++ 1 ∷ es) (ins-sel ds es bs) (rowOut ds es bs r) (colIn ds es bs c) ≡ insert-mid ds es (merge (ds ++ es) bs r c)
ins-merge [] es bs r c = refl
ins-merge (d ∷ ds) es (true , bs) (i , r) c = cong (i ,_) (ins-merge ds es bs r c)
ins-merge (d ∷ ds) es (false , bs) r (j , c) = cong (j ,_) (ins-merge ds es bs r c)

module _ (ds es : Shape) (bs : Sel (ds ++ es)) (T : Tensor (ds ++ es)) where
  private
    bs′ = ins-sel ds es bs
    A = Flat bs T
    A′ = Flat bs′ (splice ds es T)

    f : Fin (size (inS (ds ++ 1 ∷ es) bs′)) → Fin (size (inS (ds ++ es) bs))
    f i = idx _ (rowIn ds es bs (enum _ i))
    g : Fin (size (outS (ds ++ 1 ∷ es) bs′)) → Fin (size (outS (ds ++ es) bs))
    g j = idx _ (colOut ds es bs (enum _ j))
    f′ : Fin (size (inS (ds ++ es) bs)) → Fin (size (inS (ds ++ 1 ∷ es) bs′))
    f′ i = idx _ (rowOut ds es bs (enum _ i))
    g′ : Fin (size (outS (ds ++ es) bs)) → Fin (size (outS (ds ++ 1 ∷ es) bs′))
    g′ j = idx _ (colIn ds es bs (enum _ j))

    down : ∀ i j → A′ i j ≡ A (f i) (g j)
    down i j = trans (cong T (merge-ins ds es bs _ _))
      (sym (cong₂ (flatI bs T) (enum-idx _ _) (enum-idx _ _)))

    up : ∀ i j → A′ (f′ i) (g′ j) ≡ A i j
    up i j = trans (cong₂ (flatI bs′ (splice ds es T)) (enum-idx _ _) (enum-idx _ _))
      (trans (cong T (trans (cong (drop-mid ds es) (ins-merge ds es bs _ _)) (drop-insert-mid ds es _)))
        refl)

    below : rk bs′ (splice ds es T) ≤ₙ rk bs T
    below = rank-reindex f g A (rk-cert bs T) (rank-cong down (rk-cert bs′ (splice ds es T)))

    above : rk bs T ≤ₙ rk bs′ (splice ds es T)
    above = rank-reindex f′ g′ A′ (rk-cert bs′ (splice ds es T)) (rank-cong (λ i j → sym (up i j)) (rk-cert bs T))

  rank-splice : rk (ins-sel ds es bs) (splice ds es T) ≡ rk bs T
  rank-splice = ≤-antisym below above
