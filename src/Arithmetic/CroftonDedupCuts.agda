{-# OPTIONS --safe --without-K #-}
-- Prefix-cut terms of a site list and of its deduplication.
--
-- Let L be a list of sites ordered by a key and D = `adjDedup L` (adjacent equal sites merged;
-- Arithmetic.CroftonDedupOrder). `cutTerms rk w sub [] L` has one term (rk P , w (q − p)) for every pair of
-- neighbours p, q in L, with P the prefix of L ending at p (Arithmetic.CroftonPrice).
--
-- Assume
--  * `SetDet rk`: rk P depends only on the set of members of P, and
--  * w (x − x) ≈ 0, as for the sector weight, `wt 0 A B ≈ 0` (Arithmetic.CroftonDiagonalFacts.wt-zero).
--
-- Theorem `cutAll`.  cutTerms rk w sub [] L ≋ cutTerms rk w sub [] (adjDedup L).
-- Proof. Induction on L, generalised to a prefix pre of L and a prefix preD of D with the same members
-- once the current site p is added (`Same (pre ++ p) (preD ++ p)`).
--  * If p = q, the term of the cut p|q has gap q − p = 0 and weight ≈ 0; it is dropped (`≋-drop`), and the
--    prefix set does not change.
--  * If p ≠ q, the terms have equal weights, and equal ranks by `SetDet`.
--
-- Theorem `sector-dedup`.  If ⟨A+B,·⟩ is injective on the sites, the price terms of the sector (A,B) of
-- `sites` and of `dedupSites sites` are ≋-equal. With `orderOn-dedup` (Arithmetic.CroftonDedupOrder) the
-- lists of cuts are those of L = orderOn (A+B) sites and its merge.
--
-- This does not prove `price rk sites ≋ price rk (dedupSites sites)`: that needs the rays of both lists to
-- give the same sectors up to refinement, which is a separate statement.
module Arithmetic.CroftonDedupCuts where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonDedupOrder using (adjDedup; keep; dedupSites; Inj; adjDedup-head; orderOn-dedup; _≟v_)
import Arithmetic.CroftonDiagonalFacts as DF
import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonPrice using (cutTerms)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonTwoSitePrice as TS
open import Arithmetic.CroftonSectors using (_⊟_; orderOn) renaming (_⊞_ to _⊞v_)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

-- Lists with the same members.
Same : List Point → List Point → Set
Same L L′ = ∀ x → (x ∈ L → x ∈ L′) × (x ∈ L′ → x ∈ L)

-- A rank function that depends only on the set of members.
SetDet : (List Point → ℕ) → Set
SetDet rk = ∀ {L L′} → Same L L′ → rk L ≡ rk L′

private
  snoc⁺ : ∀ {A B : List Point} {q x} → (x ∈ A → x ∈ B) → x ∈ A ++ q ∷ [] → x ∈ B ++ q ∷ []
  snoc⁺ {A} {B} f h with ∈-++⁻ A h
  ... | inj₁ a = ∈-++⁺ˡ (f a)
  ... | inj₂ r = ∈-++⁺ʳ B r

snoc-same : ∀ {A B : List Point} q → Same A B → Same (A ++ q ∷ []) (B ++ q ∷ [])
snoc-same q s x = snoc⁺ (proj₁ (s x)) , snoc⁺ (proj₂ (s x))

-- Adding p again to a prefix that ends in p changes no member.
dup-same : ∀ {A B : List Point} {p} → Same (A ++ p ∷ []) (B ++ p ∷ []) → Same ((A ++ p ∷ []) ++ p ∷ []) (B ++ p ∷ [])
dup-same {A} {B} {p} s x = fwd , λ h → ∈-++⁺ˡ (proj₂ (s x) h)
  where
  fwd : x ∈ (A ++ p ∷ []) ++ p ∷ [] → x ∈ B ++ p ∷ []
  fwd h with ∈-++⁻ (A ++ p ∷ []) h
  ... | inj₁ a = proj₁ (s x) a
  ... | inj₂ r = ∈-++⁺ʳ B r

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (0#)
  open Lengths K E using (IsLenK)

  private
    Frac = CP.Frac K E
    fr = CP.fr K E
    _≈_ = CP._≈_ K E
    _⊞_ = CP._⊞_ K E
    infix 4 _≋_
    _≋_ : CP.LogSum Frac → CP.LogSum Frac → Set
    _≋_ = TS._≋_ K E
    coeff = TS.coeff K E
    ≈-refl : ∀ {x} → x ≈ x
    ≈-refl {x} = CP.≈-refl K E {x}
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
    ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}

  ≋-refl : ∀ {L} → L ≋ L
  ≋-refl {L} n = ≈-refl {coeff n L}

  ≋-cons : ∀ {r r′ w L L′} → r ≡ r′ → L ≋ L′ → ((r , w) ∷ L) ≋ ((r′ , w) ∷ L′)
  ≋-cons {r} {w = w} {L} {L′} refl h n =
    CS.⊞F-cong K E {TS.pick K E (r ℕP.≟ n) w} {TS.pick K E (r ℕP.≟ n) w} {coeff n L} {coeff n L′}
      (≈-refl {TS.pick K E (r ℕP.≟ n) w}) (h n)

  -- A term of weight ≈ 0 does not change the formal sum.
  ≋-drop : ∀ {r w L L′} → w ≈ fr 0# → L ≋ L′ → ((r , w) ∷ L) ≋ L′
  ≋-drop {r} {w} {L} {L′} hw h n =
    ≈-trans {TS.pick K E (r ℕP.≟ n) w ⊞ coeff n L} {fr 0# ⊞ coeff n L} {coeff n L′}
      (CS.⊞F-cong K E {TS.pick K E (r ℕP.≟ n) w} {fr 0#} {coeff n L} {coeff n L} (≈-trans {TS.pick K E (r ℕP.≟ n) w} {TS.pick K E (r ℕP.≟ n) (fr 0#)} {fr 0#}
                         (TS.pick-cong K E (r ℕP.≟ n) hw) (TS.pick-0 K E (r ℕP.≟ n))) (≈-refl {coeff n L}))
      (≈-trans {fr 0# ⊞ coeff n L} {coeff n L ⊞ fr 0#} {coeff n L′} (CS.⊞F-comm K E (fr 0#) (coeff n L))
        (≈-trans {coeff n L ⊞ fr 0#} {coeff n L} {coeff n L′} (CS.⊞F-zeroʳ K E (coeff n L)) (h n)))

  module Cut (rk : List Point → ℕ) (sd : SetDet rk) (w : Point → Frac) (sub : Point → Point → Point)
             (z : ∀ x → w (sub x x) ≈ fr 0#) where

    Goal : List Point → List Point → List Point → Set
    Goal pre preD L = cutTerms rk w sub pre L ≋ cutTerms rk w sub preD (adjDedup L)

    step : ∀ pre preD p q ps (d : Dec (p ≡ q)) → Same (pre ++ p ∷ []) (preD ++ p ∷ []) →
      (∀ pre′ preD′ → Same (pre′ ++ q ∷ []) (preD′ ++ q ∷ []) → Goal pre′ preD′ (q ∷ ps)) →
      cutTerms rk w sub pre (p ∷ q ∷ ps) ≋ cutTerms rk w sub preD (keep d p (adjDedup (q ∷ ps)))
    step pre preD p .p ps (yes refl) s ih =
      ≋-drop {rk (pre ++ p ∷ [])} {w (sub p p)} {cutTerms rk w sub (pre ++ p ∷ []) (p ∷ ps)} {cutTerms rk w sub preD (adjDedup (p ∷ ps))}
        (z p) (ih (pre ++ p ∷ []) preD (dup-same s))
    step pre preD p q ps (no _) s ih = go (adjDedup-head q ps)
      where
      go : Σ (List Point) (λ r → adjDedup (q ∷ ps) ≡ q ∷ r) →
        cutTerms rk w sub pre (p ∷ q ∷ ps) ≋ cutTerms rk w sub preD (p ∷ adjDedup (q ∷ ps))
      go (r , eq) = subst (λ X → cutTerms rk w sub pre (p ∷ q ∷ ps) ≋ cutTerms rk w sub preD (p ∷ X)) (sym eq)
        (≋-cons {rk (pre ++ p ∷ [])} {rk (preD ++ p ∷ [])} {w (sub q p)}
          {cutTerms rk w sub (pre ++ p ∷ []) (q ∷ ps)} {cutTerms rk w sub (preD ++ p ∷ []) (q ∷ r)} (sd s) (subst (λ X → cutTerms rk w sub (pre ++ p ∷ []) (q ∷ ps) ≋ cutTerms rk w sub (preD ++ p ∷ []) X) eq
          (ih (pre ++ p ∷ []) (preD ++ p ∷ []) (snoc-same q s))))

    cut : ∀ ps pre preD p → Same (pre ++ p ∷ []) (preD ++ p ∷ []) → Goal pre preD (p ∷ ps)
    cut []       pre preD p s = ≋-refl {[]}
    cut (q ∷ ps) pre preD p s = step pre preD p q ps (p ≟v q) s (λ pre′ preD′ s′ → cut ps pre′ preD′ q s′)

    -- Theorem `cutAll`.
    cutAll : ∀ L → cutTerms rk w sub [] L ≋ cutTerms rk w sub [] (adjDedup L)
    cutAll []       = ≋-refl {[]}
    cutAll (p ∷ ps) = cut ps [] [] p (λ x → (λ h → h) , (λ h → h))

  module WithTotal (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v)) where
    open CS.WithTotal K E tl using (wt)
    open TS.WithTotal K E tl using (sectorTerms)
    open DF.WithTotal K E tl using (wt-zero)

    -- Theorem `sector-dedup`.
    sector-dedup : ∀ rk → SetDet rk → ∀ A B sites → Inj (A ⊞v B) sites →
      sectorTerms rk sites (A , B) ≋ sectorTerms rk (dedupSites sites) (A , B)
    sector-dedup rk sd A B sites inj =
      subst (λ X → sectorTerms rk sites (A , B) ≋ cutTerms rk (λ d → wt d A B) _⊟_ [] X)
        (orderOn-dedup (A ⊞v B) sites inj) (Cut.cutAll rk sd (λ d → wt d A B) _⊟_ z (orderOn (A ⊞v B) sites))
      where
      z : ∀ x → wt (x ⊟ x) A B ≈ fr 0#
      z x = subst (λ v → wt v A B ≈ fr 0#) (sym (DF.⊟-self x)) (wt-zero A B)
