{-# OPTIONS --safe --without-K #-}
-- Move the distinguished fresh site, inserted first by `UnitPrefix`,
-- past the other k auxiliary fresh sites, landing it immediately
-- before the original shape. An explicit permutation of the Index of
-- `unitPrefix (suc k) ds`, with explicit inverse, plus the tensor law
-- it induces by reindexing.
-- Eto, The Integers We Thought We Knew, §3 (site relabelling) and
-- Appendix A.1(a) (auxiliary points added before a submodularity push).
-- https://hexagonmath.org/pdf/2612.04265v1#page=8
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.ExchangePrefix {c ℓ} (R : CommutativeSemiring c ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (zero)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Arithmetic.UnitPrefix R public

------------------------------------------------------------------------
-- Index-level exchange.
--
-- `unitPrefix (suc k) ds` has suc k fresh unit legs in front: the
-- head leg is the distinguished new site, the remaining k legs are
-- auxiliary. `exchange k` bubbles the head past each auxiliary leg in
-- turn, landing it in position k, immediately before `ds`.

exchange : (k : ℕ) {ds : Shape} →
  Index (unitPrefix (suc k) ds) → Index (unitPrefix (suc k) ds)
exchange zero    (x , is)     = x , is
exchange (suc k) (x , y , is) = y , exchange k (x , is)

-- Its inverse: pull the leg k positions back out and put it in front.

unexchange : (k : ℕ) {ds : Shape} →
  Index (unitPrefix (suc k) ds) → Index (unitPrefix (suc k) ds)
unexchange zero    is       = is
unexchange (suc k) (y , is) = let (x , is′) = unexchange k is in x , y , is′

------------------------------------------------------------------------
-- `exchange` and `unexchange` are mutually inverse.

unexchange-exchange : ∀ k {ds} (is : Index (unitPrefix (suc k) ds)) →
  unexchange k (exchange k is) ≡ is
unexchange-exchange zero    (x , is)     = refl
unexchange-exchange (suc k) (x , y , is) =
  cong (λ p → proj₁ p , y , proj₂ p) (unexchange-exchange k (x , is))

exchange-unexchange : ∀ k {ds} (is : Index (unitPrefix (suc k) ds)) →
  exchange k (unexchange k is) ≡ is
exchange-unexchange zero    (x , is) = refl
exchange-unexchange (suc k) (y , is) =
  cong (y ,_) (exchange-unexchange k is)

------------------------------------------------------------------------
-- Placement: the canonical fresh-site index built by `insert`, which
-- puts suc k zeros in front (`UnitPrefix`'s convention), is a fixed
-- point of `exchange`. Every fresh leg has a single index, `zero`, so
-- bubbling the head past the k auxiliary legs never changes the
-- value, only which leg it is read off; this records that the two
-- prefix conventions (UnitPrefix's `insert`, this module's exchange)
-- agree on the canonical point.

placement : ∀ k {ds} (is : Index ds) →
  exchange k (insert (suc k) is) ≡ insert (suc k) is
placement zero    is = refl
placement (suc k) is = cong (zero ,_) (placement k is)

------------------------------------------------------------------------
-- Tensor-level reindexing along `exchange`/`unexchange`.

exchangeT : (k : ℕ) {ds : Shape} →
  Tensor (unitPrefix (suc k) ds) → Tensor (unitPrefix (suc k) ds)
exchangeT k T is = T (unexchange k is)

unexchangeT : (k : ℕ) {ds : Shape} →
  Tensor (unitPrefix (suc k) ds) → Tensor (unitPrefix (suc k) ds)
unexchangeT k T is = T (exchange k is)

-- Pointwise reindexing law: reading `exchangeT k T` at an `exchange`d
-- index recovers the original entry of `T` at the un-permuted index,
-- by `unexchange-exchange` transported along `T`.
exchangeT-exchange : ∀ k {ds} (T : Tensor (unitPrefix (suc k) ds))
  (is : Index (unitPrefix (suc k) ds)) →
  exchangeT k T (exchange k is) ≡ T is
exchangeT-exchange k T is = cong T (unexchange-exchange k is)

-- The dual law for the inverse reindexing.
unexchangeT-unexchange : ∀ k {ds} (T : Tensor (unitPrefix (suc k) ds))
  (is : Index (unitPrefix (suc k) ds)) →
  unexchangeT k T (unexchange k is) ≡ T is
unexchangeT-unexchange k T is = cong T (exchange-unexchange k is)

-- `exchangeT` and `unexchangeT` are themselves mutually inverse, as
-- operations on tensors: reindexing out and back reproduces every
-- entry of the original tensor.
exchangeT-unexchangeT : ∀ k {ds} (T : Tensor (unitPrefix (suc k) ds))
  (is : Index (unitPrefix (suc k) ds)) →
  exchangeT k (unexchangeT k T) is ≡ T is
exchangeT-unexchangeT k T is = cong T (exchange-unexchange k is)

unexchangeT-exchangeT : ∀ k {ds} (T : Tensor (unitPrefix (suc k) ds))
  (is : Index (unitPrefix (suc k) ds)) →
  unexchangeT k (exchangeT k T) is ≡ T is
unexchangeT-exchangeT k T is = cong T (unexchange-exchange k is)
