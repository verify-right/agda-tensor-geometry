{-# OPTIONS --safe --without-K #-}
-- OpenAI, Arithmetic tensor geometry, Lemma 5.2, addition.
module Arithmetic.DyadicComparisonAddition where

open import Data.Nat.Base using (ℕ; _+_; _≤_)
open import Data.List.Base using ([]; _∷_; length; zipWith)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Maybe.Base using (just)
open import Data.Rational.Base using (0ℚ)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; subst)
open import Algebra.Bundles using (CommutativeSemiring)
open import Arithmetic.HeightBoundedRestrictionEntry using (CS; Dy-0)
open import Arithmetic.HeightBoundedRestriction using (dsumMaps)
open import Arithmetic.DyadicComparison
open import Arithmetic.DyadicPadding using (module Padding; transport-tests)
open import Arithmetic.DyadicSelectorHeight
open import Arithmetic.DyadicEntryHeight using (EntryDyadic; Dyadic; dsum-⪯M)
open import Arithmetic.DyadicDirectEntries using (direct-pres)
open import Arithmetic.DyadicDirectProjection using (SelRestricts-projL)
open import Arithmetic.DyadicRestrictionCoc using (SelRestricts-direct; SelRestricts-refl)
open import Arithmetic.DyadicRestrictionCopies using (dsum-act)
open import Arithmetic.RankPricePlacement using (lenZ₃)
open import Matrix.Identity (CommutativeSemiring.semiring CS) using (I-sym)
open import Tensor.Finite CS
open import Tensor.Zero CS using (Z)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (direct)
open import Tensor.DirectSumRestriction CS using (direct-cong)
open import Tensor.Restriction CS using (restricts)

private
  variable
    ds es fs gs hs is : Shape

  zero-dyadic : Dyadic 0ℚ
  zero-dyadic = 0 , proj₁ (Dy-0 0) , proj₂ (proj₂ (Dy-0 0))

  columns-id : ∀ ds → Columns (idMaps ds)
  columns-id [] = []
  columns-id (_ ∷ ds) = (λ j → just j , λ i → I-sym i j) ∷ columns-id ds

  extend : (z : Zip _+_ ds gs fs) (w : Zip _+_ es gs hs)
    {Y : Tensor ds} {Y′ : Tensor es} (T : Tensor gs) → ColRestricts Y Y′ →
    ColRestricts (direct z Y T) (direct w Y′ T)
  extend {gs = gs} z w {Y} T (restricts A a , c) =
    restricts (dsumMaps z w A (idMaps gs))
      (λ i → trans (dsum-act z w A (idMaps gs) Y T i) (direct-cong w a (act-id gs T) i)) ,
    blocks z w c (columns-id gs)

  -- The two sum shapes determine a common padding and its sum with T.
  align : Zip _+_ ds gs hs → Zip _+_ es gs is → Zip _+_ ds es (zipWith _+_ ds es)
  align end end = end
  align (leg z) (leg w) = leg (align z w)

  join : Zip _+_ ds gs hs → Zip _+_ es gs is →
    Zip _+_ (zipWith _+_ ds es) gs (zipWith _+_ (zipWith _+_ ds es) gs)
  join end end = end
  join (leg z) (leg w) = leg (join z w)

addition : ∀ {d e g ds es gs hs is}
  (u : Zip _+_ (d ∷ ds) (g ∷ gs) hs) (v : Zip _+_ (e ∷ es) (g ∷ gs) is)
  {X : Tensor (d ∷ ds)} {Y : Tensor (e ∷ es)} {T : Tensor (g ∷ gs)} →
  EntryDyadic T → Definition51 X Y → Definition51 (direct u X T) (direct v Y T)
addition {d} {e} {g} {ds} {es} {gs} u@(leg a) v@(leg b) {X} {Y} {T} dt
  r@(pts , eq , dx , dy , _) =
  subst (2 ≤_) (sym (lenZ₃ u)) pts , trans (lenZ₃ u) (trans eq (sym (lenZ₃ v))) ,
  direct-pres Dyadic zero-dyadic a dx dt , direct-pres Dyadic zero-dyadic b dy dt ,
  transport-tests
    (SelRestricts-direct w u (SelRestricts-projL z X (Z (e ∷ es))) (SelRestricts-refl T))
    (extend v w T P.embed-supply)
    (comparison→tests (dsum-⪯M w {X = P.padX} {Y = P.padY} {Z = T}
      (direct-pres Dyadic zero-dyadic z dx (λ _ → zero-dyadic))
      (direct-pres Dyadic zero-dyadic z (λ _ → zero-dyadic) dy)
      dt (P.paper→padded r)))
  where
  z = align a b
  w = join u v
  module P = Padding z X Y
