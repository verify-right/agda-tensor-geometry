{-# OPTIONS --safe --without-K #-}

-- Push along any map of legs, including maps with empty fibres.
-- Empty fibres may leave extra sites on the output grid. Deleting
-- them can change rank-one terms, which evaluate to zero since λ(1)=0.
open import Data.Nat.Base using (ℕ)
module Arithmetic.PreflatPricePush (k : ℕ) where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonDedupOrder using (_≟v_)
import Arithmetic.CroftonInactivePrice as I
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonPriceOnFinerGrid as G
import Arithmetic.CroftonRefine as R
open import Arithmetic.CroftonSectors using (sectors)
import Arithmetic.CroftonTwoSitePrice as TS
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PreflatActiveSites k
open import Arithmetic.PreflatPosition k using (Place; push∗; _∘ʰ_)
open import Arithmetic.PreflatRational using (ℚ-semiring; ℚ-≟; ℚ-inv; ℚ-1≉0)
import Arithmetic.PreflatSitePrice as P
open import Arithmetic.PreflatSiteRank k using (siteRank; siteRank-set)
open import Arithmetic.PreflatWorld ℚ-semiring ℚ-≟ ℚ-inv ℚ-1≉0 k using (Obj; IsZeroᵒ)
import Arithmetic.PrimeVecEvFrac as V
open import Data.List.Base using (tabulate)
open import Data.List.Relation.Unary.Unique.DecPropositional.Properties using (deduplicate-!)
open import Data.Product.Base using (Σ; proj₁)
open import Relation.Binary.PropositionalEquality using (sym)
open import Relation.Nullary using (¬_)

module WithTotal (K : OrderedDomain) (E : Embedding K)
  (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v)) where
  open P.WithTotal k K E tl using (value; value-dedup; push-dedup)
  open I.WithTotal K E tl using (inactive-price)
  open G.WithTotal K E tl using (price-on-finer-grid)
  open R.WithTotal K E tl using (priceOver)
  open TS.WithTotal K E tl using (price)
  private
    infix 4 _≐_
    _≐_ = V._≐_ K E
    coeff = TS.coeff K E

  F : Place Point → Obj → V.Vec K E
  F y X = value y X (tabulate y)

  -- Work first on the finer grid, then return to the occupied grid.
  remove-inactive : ∀ y h X → ¬ IsZeroᵒ X →
    value (y ∘ʰ h) X (active y) ≐ value (y ∘ʰ h) X (active (y ∘ʰ h))
  remove-inactive y h X nz =
    V.ev-≋₁ K E {price rk ys} {price rk xs} λ n ne →
      CP.≈-trans K E {coeff n (price rk ys)} {coeff n (priceOver rk xs (sectors ys))}
        {coeff n (price rk xs)}
        (inactive-price (keep z) rk xs ys
          (deduplicate-! _≟v_ (tabulate z)) (deduplicate-! _≟v_ (tabulate y))
          (active-push y h) (siteRank-filter z X) (siteRank-[] z X nz)
          (siteRank-active z X nz) (siteRank-set z X) n ne)
        (price-on-finer-grid rk xs ys (λ {x} m → proj₁ (proj₁ (active-push y h x) m)) n)
    where
    z = y ∘ʰ h
    xs = active z
    ys = active y
    rk = siteRank z X

  push : ∀ y {X} h → ¬ IsZeroᵒ X → F y (push∗ h X) ≐ F (y ∘ʰ h) X
  push y {X} h nz p =
    CP.≈-trans K E {F y (push∗ h X) p} {value z X (active y) p} {F z X p}
      (push-dedup y h X p)
      (CP.≈-trans K E {value z X (active y) p} {value z X (active z) p} {F z X p}
        (remove-inactive y h X nz p) (sym (value-dedup z X (tabulate z) p)))
    where z = y ∘ʰ h
