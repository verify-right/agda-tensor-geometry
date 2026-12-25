{-# OPTIONS --safe --without-K #-}
-- Adjoining a leg of dimension 1 does not change the flattening rank when the new leg is a row leg.
--
--   rk (ins-selʳ ds es bs) (splice ds es T) ≡ rk bs T                      (`rank-spliceʳ`)
--
-- Companion of `Arithmetic.TensorFlatteningSplice.rank-splice` (column leg), with the same proof:
-- the columns are unchanged, the rows gain the factor Fin 1, and reindexing in both directions
-- (`Arithmetic.RationalRankMono.rank-reindex`) gives equal ranks.
-- Law (push) for a dimension-one leg: T. Eto, *The Integers We Thought We Knew*, v1, Definition 3.2,
-- https://hexagonmath.org/pdf/2612.04265v1#page=9 .
module Arithmetic.TensorFlatteningSpliceRow where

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
ins-selʳ : ∀ ds es → Sel (ds ++ es) → Sel (ds ++ 1 ∷ es)
ins-selʳ [] es bs = true , bs
ins-selʳ (d ∷ ds) es (t , bs) = t , ins-selʳ ds es bs

rowIn : ∀ ds es (bs : Sel (ds ++ es)) → Index (inS (ds ++ 1 ∷ es) (ins-selʳ ds es bs)) → Index (inS (ds ++ es) bs)
rowIn [] es bs (k , r) = r
rowIn (d ∷ ds) es (true , bs) (i , r) = i , rowIn ds es bs r
rowIn (d ∷ ds) es (false , bs) r = rowIn ds es bs r

rowOut : ∀ ds es (bs : Sel (ds ++ es)) → Index (inS (ds ++ es) bs) → Index (inS (ds ++ 1 ∷ es) (ins-selʳ ds es bs))
rowOut [] es bs r = zero , r
rowOut (d ∷ ds) es (true , bs) (i , r) = i , rowOut ds es bs r
rowOut (d ∷ ds) es (false , bs) r = rowOut ds es bs r

colOut : ∀ ds es (bs : Sel (ds ++ es)) → Index (outS (ds ++ 1 ∷ es) (ins-selʳ ds es bs)) → Index (outS (ds ++ es) bs)
colOut [] es bs c = c
colOut (d ∷ ds) es (true , bs) c = colOut ds es bs c
colOut (d ∷ ds) es (false , bs) (j , c) = j , colOut ds es bs c

colIn : ∀ ds es (bs : Sel (ds ++ es)) → Index (outS (ds ++ es) bs) → Index (outS (ds ++ 1 ∷ es) (ins-selʳ ds es bs))
colIn [] es bs c = c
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
  drop-mid ds es (merge (ds ++ 1 ∷ es) (ins-selʳ ds es bs) r c) ≡ merge (ds ++ es) bs (rowIn ds es bs r) (colOut ds es bs c)
merge-ins [] es bs (zero , r) c = refl
merge-ins [] es bs (suc () , r) c
merge-ins (d ∷ ds) es (true , bs) (i , r) c = cong (i ,_) (merge-ins ds es bs r c)
merge-ins (d ∷ ds) es (false , bs) r (j , c) = cong (j ,_) (merge-ins ds es bs r c)

-- The inverse direction.
ins-merge : ∀ ds es bs r c →
  merge (ds ++ 1 ∷ es) (ins-selʳ ds es bs) (rowOut ds es bs r) (colIn ds es bs c) ≡ insert-mid ds es (merge (ds ++ es) bs r c)
ins-merge [] es bs r c = refl
ins-merge (d ∷ ds) es (true , bs) (i , r) c = cong (i ,_) (ins-merge ds es bs r c)
ins-merge (d ∷ ds) es (false , bs) r (j , c) = cong (j ,_) (ins-merge ds es bs r c)

module _ (ds es : Shape) (bs : Sel (ds ++ es)) (T : Tensor (ds ++ es)) where
  private
    bs′ = ins-selʳ ds es bs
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

  rank-spliceʳ : rk (ins-selʳ ds es bs) (splice ds es T) ≡ rk bs T
  rank-spliceʳ = ≤-antisym below above
