{-# OPTIONS --safe --without-K #-}
-- Term count after expanding a sign/correction expression built from m copies, cn multiplier bits,
-- and d local maps each contributing an exponent in a window of 2Kn+1 integers.
--
-- Expanding such an expression as a sum of monomials produces at most one term per choice of
--   (copy index, multiplier bit, exponent choice for each of the d local maps),
-- i.e. at most one term per element of  Fin m × Fin cn × Vec (Fin (2Kn+1)) d.
-- This is the term-counting step used to bound the number of monomials arising from Bini-style
-- partial-derivative expansions with bounded exponent windows (Eto, arXiv:2612.04265v1, the
-- combinatorial bound preceding the interpolation-node count in §4.3).
--
-- The combinatorial content is: a tuple of `Fin` choices, one per factor of a product of bounds
-- b₁ , … , bₖ, is in bijection with a single `Fin (b₁ * (b₂ * (… * bₖ)))`.  We prove this once, for
-- an arbitrary list of bounds (`Tuple`/`encode`/`decode` below), by iterating the standard library's
-- `combine : Fin m → Fin n → Fin (m * n)` bijection (`Data.Fin.Properties.combine`,
-- `remQuot-combine`, `combine-remQuot`), then specialise to the bound list
--   m ∷ cn ∷ replicate d (2Kn+1)
-- to get the term-index bijection with  Fin m × Fin cn × Vec (Fin (2Kn+1)) d  (`TermIndex`).
module Arithmetic.SignTermCount where

open import Data.Nat.Base using (ℕ; zero; suc; _*_)
open import Data.Fin.Base as Fin using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.List.Base using (List; []; _∷_; replicate)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)

-- A tuple of `Fin` choices, one per bound in the list.
data Tuple : List ℕ → Set where
  []  : Tuple []
  _∷_ : ∀ {b bs} → Fin b → Tuple bs → Tuple (b ∷ bs)

-- The number of such tuples.
product : List ℕ → ℕ
product []       = 1
product (b ∷ bs) = b * product bs

-- Packing a tuple into one `Fin`, by iterating `combine`.
encode : ∀ bs → Tuple bs → Fin (product bs)
encode []       []       = Fin.zero
encode (b ∷ bs) (x ∷ xs) = combine x (encode bs xs)

-- Unpacking, by iterating `remQuot` (the section/retraction pair for `combine`).
decode : ∀ bs → Fin (product bs) → Tuple bs
decode []       _ = []
decode (b ∷ bs) n = let (x , r) = remQuot (product bs) n in x ∷ decode bs r

decode-encode : ∀ bs (t : Tuple bs) → decode bs (encode bs t) ≡ t
decode-encode []       []       = refl
decode-encode (b ∷ bs) (x ∷ xs) =
  trans (cong (λ p → proj₁ p ∷ decode bs (proj₂ p)) (remQuot-combine x (encode bs xs)))
        (cong (x ∷_) (decode-encode bs xs))

encode-decode : ∀ bs (n : Fin (product bs)) → encode bs (decode bs n) ≡ n
encode-decode []       Fin.zero = refl
encode-decode (b ∷ bs) n =
  trans (cong (λ (x : Fin (product bs)) → combine {m = b} (proj₁ r) x) (encode-decode bs (proj₂ r)))
        (combine-remQuot {n = b} (product bs) n)
  where r = remQuot {m = b} (product bs) n

-- `encode` is injective (in fact bijective, via `decode`), which is the term-count bound: distinct
-- tuples of choices land in distinct `Fin` indices, so the number of tuples is at most (here,
-- exactly, since `decode` is a two-sided inverse) `product bs`.
encode-injective : ∀ bs (t t′ : Tuple bs) → encode bs t ≡ encode bs t′ → t ≡ t′
encode-injective bs t t′ eq =
  trans (sym (decode-encode bs t)) (trans (cong (decode bs) eq) (decode-encode bs t′))

------------------------------------------------------------------------
-- Specialisation to the term-counting problem: m copies, cn multiplier bits, and d local maps each
-- with an exponent ranging over a window of 2Kn+1 integers (e.g. [−Kn,Kn], shifted to [0,2Kn]).

-- One exponent choice per local map, window size 2Kn+1.
Exponents : ℕ → ℕ → Set
Exponents Kn d = Vec (Fin (suc (Kn * 2))) d

-- List of bounds: one copy index of size m, one multiplier-bit index of size cn, and d exponent
-- slots of size 2Kn+1 each.
bounds : ℕ → ℕ → ℕ → ℕ → List ℕ
bounds m cn Kn d = m ∷ cn ∷ replicate d (suc (Kn * 2))

-- The term index: a copy, a multiplier bit, and an exponent choice for each local map.
TermIndex : ℕ → ℕ → ℕ → ℕ → Set
TermIndex m cn Kn d = Fin m × Fin cn × Exponents Kn d

-- Round-trip between the natural `Fin m × Fin cn × Vec` presentation and `Tuple (bounds m cn Kn d)`,
-- on the exponent-vector part.
toExpTuple : ∀ Kn d → Exponents Kn d → Tuple (replicate d (suc (Kn * 2)))
toExpTuple Kn zero    []       = []
toExpTuple Kn (suc d) (x ∷ xs) = x ∷ toExpTuple Kn d xs

fromExpTuple : ∀ Kn d → Tuple (replicate d (suc (Kn * 2))) → Exponents Kn d
fromExpTuple Kn zero    []       = []
fromExpTuple Kn (suc d) (x ∷ xs) = x ∷ fromExpTuple Kn d xs

fromExpTuple-toExpTuple : ∀ Kn d (xs : Exponents Kn d) → fromExpTuple Kn d (toExpTuple Kn d xs) ≡ xs
fromExpTuple-toExpTuple Kn zero    []       = refl
fromExpTuple-toExpTuple Kn (suc d) (x ∷ xs) = cong (x ∷_) (fromExpTuple-toExpTuple Kn d xs)

toTuple : ∀ m cn Kn d → TermIndex m cn Kn d → Tuple (bounds m cn Kn d)
toTuple m cn Kn d (i , j , xs) = i ∷ j ∷ toExpTuple Kn d xs

fromTuple : ∀ m cn Kn d → Tuple (bounds m cn Kn d) → TermIndex m cn Kn d
fromTuple m cn Kn d (i ∷ j ∷ xs) = i , j , fromExpTuple Kn d xs

fromTuple-toTuple : ∀ m cn Kn d (t : TermIndex m cn Kn d) → fromTuple m cn Kn d (toTuple m cn Kn d t) ≡ t
fromTuple-toTuple m cn Kn d (i , j , xs) = cong (λ e → i , j , e) (fromExpTuple-toExpTuple Kn d xs)

-- The number of terms: m copies × cn multiplier bits × (2Kn+1) choices per local map, d of them.
cardinality : ℕ → ℕ → ℕ → ℕ → ℕ
cardinality m cn Kn d = product (bounds m cn Kn d)

-- The term-counting encoding: a copy, a multiplier bit and an exponent choice for each local map,
-- packed into a single `Fin` of size  m * (cn * (2Kn+1) ^ d)  (= `cardinality m cn Kn d`).
encodeTerm : ∀ m cn Kn d → TermIndex m cn Kn d → Fin (cardinality m cn Kn d)
encodeTerm m cn Kn d t = encode (bounds m cn Kn d) (toTuple m cn Kn d t)

decodeTerm : ∀ m cn Kn d → Fin (cardinality m cn Kn d) → TermIndex m cn Kn d
decodeTerm m cn Kn d n = fromTuple m cn Kn d (decode (bounds m cn Kn d) n)

-- `decodeTerm` is a two-sided inverse of `encodeTerm`, so the count is exact.
decodeTerm-encodeTerm : ∀ m cn Kn d (t : TermIndex m cn Kn d) → decodeTerm m cn Kn d (encodeTerm m cn Kn d t) ≡ t
decodeTerm-encodeTerm m cn Kn d t =
  trans (cong (fromTuple m cn Kn d) (decode-encode (bounds m cn Kn d) (toTuple m cn Kn d t)))
        (fromTuple-toTuple m cn Kn d t)

-- The headline result: distinct term indices (copy, multiplier bit, exponent choice per local map)
-- encode to distinct terms, so the number of monomials after expanding m copies, cn multiplier bits
-- and d local maps with exponents ranging over a window of size 2Kn+1 is at most
--   m * cn * (2Kn+1) ^ d
-- (exactly `cardinality m cn Kn d`, with `encodeTerm` a bijection witnessed by `decodeTerm`).
encodeTerm-injective : ∀ m cn Kn d (t t′ : TermIndex m cn Kn d) →
                        encodeTerm m cn Kn d t ≡ encodeTerm m cn Kn d t′ → t ≡ t′
encodeTerm-injective m cn Kn d t t′ eq =
  trans (sym (decodeTerm-encodeTerm m cn Kn d t))
        (trans (cong (decodeTerm m cn Kn d) eq) (decodeTerm-encodeTerm m cn Kn d t′))
