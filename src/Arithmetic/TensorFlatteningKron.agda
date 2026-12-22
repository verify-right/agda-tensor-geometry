{-# OPTIONS --safe --without-K #-}
-- The flattening of a legwise Kronecker product is the Kronecker product of the flattenings,
-- up to a permutation of rows and columns; hence flattening rank is multiplicative.
--
--   rk (flat_G (kron z S T)) = rk (flat_G S) · rk (flat_G T)          (`rank-kron`)
--
-- A selection of the legs of ds is carried along the zip z : Zip _*_ ds es fs to es and fs
-- (`zsel₂`, `zsel₃`), and restricts to zips of the row legs (`zIn`) and of the column legs (`zOut`).
-- Then `unpair z` of a merged index merges the unpaired row and column indices (`unpair₁-merge`,
-- `unpair₂-merge`).  The entries of the flattening are those of `Matrix.Kronecker._⊗_`
-- read at the index maps f, g (forward) and f′, g′ (backward), which `unpair`/`pairI` make mutually
-- inverse (`unpair-pairI`, `enum-idx`); `Arithmetic.RationalRankMono.rank-reindex` gives both inequalities
-- and `Arithmetic.RationalRankKronecker.rank-⊗` the product.
-- T. Eto, *The Integers We Thought We Knew*, v1, Definition 3.2 (law (mul)),
-- https://hexagonmath.org/pdf/2612.04265v1#page=9 , for the flattening preflat.
module Arithmetic.TensorFlatteningKron where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _×ₙ_; _≤_ to _≤ₙ_)
open import Data.Nat.Properties using (≤-antisym)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Rational.Base using (ℚ; _*_)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Tensor.Index using (Shape; Index)
open import Tensor.Legwise using (Zip; end; leg; unpair)
import Tensor.Legwise
open import Arithmetic.TensorFlattening
open import Arithmetic.RationalRank using (Rank; unique)
open import Arithmetic.RationalRankMono using (rank-reindex; rank-cong)
open import Arithmetic.RationalRankKronecker using (rank-⊗)

open import Tensor.Finite QS using (Tensor; Matrix; _≋_)
open Tensor.Legwise.Ops QS using (kron)
open import Matrix.Kronecker QS using (_⊗_; entry)

------------------------------------------------------------------------
-- Selections along a zip

zsel₂ : ∀ {op ds es fs} → Zip op ds es fs → Sel ds → Sel es
zsel₂ end tt = tt
zsel₂ (leg z) (b , bs) = b , zsel₂ z bs

zsel₃ : ∀ {op ds es fs} → Zip op ds es fs → Sel ds → Sel fs
zsel₃ end tt = tt
zsel₃ (leg z) (b , bs) = b , zsel₃ z bs

zIn : ∀ {op ds es fs} (z : Zip op ds es fs) (bs : Sel ds) →
  Zip op (inS ds bs) (inS es (zsel₂ z bs)) (inS fs (zsel₃ z bs))
zIn end tt = end
zIn (leg z) (true , bs) = leg (zIn z bs)
zIn (leg z) (false , bs) = zIn z bs

zOut : ∀ {op ds es fs} (z : Zip op ds es fs) (bs : Sel ds) →
  Zip op (outS ds bs) (outS es (zsel₂ z bs)) (outS fs (zsel₃ z bs))
zOut end tt = end
zOut (leg z) (true , bs) = zOut z bs
zOut (leg z) (false , bs) = leg (zOut z bs)

-- The inverse of `unpair`.
pairI : ∀ {ds es fs} → Zip _×ₙ_ ds es fs → Index ds → Index es → Index fs
pairI end tt tt = tt
pairI (leg {d} {e} z) (j , x) (k , y) = combine j k , pairI z x y

unpair-pairI : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) x y → unpair z (pairI z x y) ≡ (x , y)
unpair-pairI end tt tt = refl
unpair-pairI (leg {d} {e} z) (j , x) (k , y) =
  trans (cong (λ p → (proj₁ p , proj₁ (unpair z (pairI z x y))) , (proj₂ p , proj₂ (unpair z (pairI z x y))))
          (remQuot-combine {d} {e} j k))
    (cong (λ p → (j , proj₁ p) , (k , proj₂ p)) (unpair-pairI z x y))

-- unpair of a merged index merges the unpaired parts.
unpair₁-merge : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) bs r c →
  proj₁ (unpair z (merge fs (zsel₃ z bs) r c)) ≡
  merge ds bs (proj₁ (unpair (zIn z bs) r)) (proj₁ (unpair (zOut z bs) c))
unpair₁-merge end tt tt tt = refl
unpair₁-merge (leg {d} {e} z) (true , bs) (i , r) c =
  cong (proj₁ (remQuot {d} e i) ,_) (unpair₁-merge z bs r c)
unpair₁-merge (leg {d} {e} z) (false , bs) r (j , c) =
  cong (proj₁ (remQuot {d} e j) ,_) (unpair₁-merge z bs r c)

unpair₂-merge : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) bs r c →
  proj₂ (unpair z (merge fs (zsel₃ z bs) r c)) ≡
  merge es (zsel₂ z bs) (proj₂ (unpair (zIn z bs) r)) (proj₂ (unpair (zOut z bs) c))
unpair₂-merge end tt tt tt = refl
unpair₂-merge (leg {d} {e} z) (true , bs) (i , r) c =
  cong (proj₂ (remQuot {d} e i) ,_) (unpair₂-merge z bs r c)
unpair₂-merge (leg {d} {e} z) (false , bs) r (j , c) =
  cong (proj₂ (remQuot {d} e j) ,_) (unpair₂-merge z bs r c)

-- The entries of the flattening of a Kronecker product.
flat-kron : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) bs (S : Tensor ds) (T : Tensor es) r c →
  flatI (zsel₃ z bs) (kron z S T) r c ≡
  flatI bs S (proj₁ (unpair (zIn z bs) r)) (proj₁ (unpair (zOut z bs) c)) *
  flatI (zsel₂ z bs) T (proj₂ (unpair (zIn z bs) r)) (proj₂ (unpair (zOut z bs) c))
flat-kron z bs S T r c = cong₂ _*_
  (cong S (unpair₁-merge z bs r c)) (cong T (unpair₂-merge z bs r c))

------------------------------------------------------------------------
-- Rank

module _ {ds es fs} (z : Zip _×ₙ_ ds es fs) (bs : Sel ds) (S : Tensor ds) (T : Tensor es) where
  private
    bs₂ = zsel₂ z bs
    bs₃ = zsel₃ z bs
    zi = zIn z bs
    zo = zOut z bs
    A = Flat bs S
    B = Flat bs₂ T
    K = Flat bs₃ (kron z S T)

    f : Fin (size (inS fs bs₃)) → Fin (size (inS ds bs) ×ₙ size (inS es bs₂))
    f x = combine (idx _ (proj₁ (unpair zi (enum _ x)))) (idx _ (proj₂ (unpair zi (enum _ x))))

    g : Fin (size (outS fs bs₃)) → Fin (size (outS ds bs) ×ₙ size (outS es bs₂))
    g y = combine (idx _ (proj₁ (unpair zo (enum _ y)))) (idx _ (proj₂ (unpair zo (enum _ y))))

    f′ : Fin (size (inS ds bs) ×ₙ size (inS es bs₂)) → Fin (size (inS fs bs₃))
    f′ x = idx _ (pairI zi (enum _ (proj₁ (remQuot {size (inS ds bs)} (size (inS es bs₂)) x)))
                           (enum _ (proj₂ (remQuot {size (inS ds bs)} (size (inS es bs₂)) x))))

    g′ : Fin (size (outS ds bs) ×ₙ size (outS es bs₂)) → Fin (size (outS fs bs₃))
    g′ y = idx _ (pairI zo (enum _ (proj₁ (remQuot {size (outS ds bs)} (size (outS es bs₂)) y)))
                           (enum _ (proj₂ (remQuot {size (outS ds bs)} (size (outS es bs₂)) y))))

    forward : ∀ x y → (A ⊗ B) (f x) (g y) ≡ K x y
    forward x y = trans (entry A B _ _ _ _) (trans
      (cong₂ _*_
        (cong₂ (flatI bs S) (enum-idx _ _) (enum-idx _ _))
        (cong₂ (flatI bs₂ T) (enum-idx _ _) (enum-idx _ _)))
      (sym (flat-kron z bs S T (enum _ x) (enum _ y))))

    backward : ∀ x y → K (f′ x) (g′ y) ≡ (A ⊗ B) x y
    backward x y = trans
      (cong₂ (flatI bs₃ (kron z S T)) (enum-idx _ _) (enum-idx _ _))
      (trans (flat-kron z bs S T _ _)
        (cong₂ _*_
          (cong₂ (flatI bs S) (cong proj₁ (unpair-pairI zi _ _)) (cong proj₁ (unpair-pairI zo _ _)))
          (cong₂ (flatI bs₂ T) (cong proj₂ (unpair-pairI zi _ _)) (cong proj₂ (unpair-pairI zo _ _)))))

    cert⊗ : Rank (A ⊗ B) (rk bs S ×ₙ rk bs₂ T)
    cert⊗ = rank-⊗ (rk-cert bs S) (rk-cert bs₂ T)

    below : rk bs₃ (kron z S T) ≤ₙ (rk bs S ×ₙ rk bs₂ T)
    below = rank-reindex f g (A ⊗ B) cert⊗ (rank-cong (λ x y → sym (forward x y)) (rk-cert bs₃ (kron z S T)))

    above : (rk bs S ×ₙ rk bs₂ T) ≤ₙ rk bs₃ (kron z S T)
    above = rank-reindex f′ g′ K (rk-cert bs₃ (kron z S T)) (rank-cong (λ x y → sym (backward x y)) cert⊗)

  -- rk (flat_G (S ⊗ T)) = rk (flat_G S) · rk (flat_G T).
  rank-kron : rk (zsel₃ z bs) (kron z S T) ≡ rk bs S ×ₙ rk (zsel₂ z bs) T
  rank-kron = ≤-antisym below above
