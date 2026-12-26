{-# OPTIONS --safe --without-K #-}
-- Deleting an inactive site joins the two adjacent gaps at the same rank.
-- Gaps before the first retained site or after the last have rank one.
module Arithmetic.CroftonInactiveCuts where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonPrice using (cutTerms)
open import Arithmetic.CroftonSectors using (_⊟_; 0v)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonTwoSitePrice as TS
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; filterᵇ)
open import Data.List.Properties using (++-assoc; ++-identityʳ; filter-++)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; T?)

module _ (K : OrderedDomain) (E : Embedding K) where
  private
    infix 4 _≈_
    infixl 6 _⊞_
    Frac = CP.Frac K E
    _≈_ = CP._≈_ K E
    _⊞_ = CP._⊞_ K E
    zeroF = CP.fr K E (OrderedDomain.0# K)
    coeff = TS.coeff K E

    via : ∀ a b c → a ≈ b → b ≈ c → a ≈ c
    via a b c = CP.≈-trans K E {a} {b} {c}

    module Scan (keep : Point → Bool) (rk : List Point → ℕ) (w : Point → Frac)
      (stable : ∀ L → rk L ≡ rk (filterᵇ keep L))
      (add : ∀ x y z → w (z ⊟ x) ≈ w (y ⊟ x) ⊞ w (z ⊟ y))
      (n : ℕ) (neq : n ≢ 1) where

      f = filterᵇ keep

      gap : List Point → Point → Point → Frac
      gap p x y = TS.pick K E (rk p ℕP.≟ n) (w (y ⊟ x))

      skip : ∀ p x y a → rk p ≡ 1 → gap p x y ⊞ a ≈ a
      skip p x y a h = go (rk p ℕP.≟ n)
        where
        go : (d : Dec (rk p ≡ n)) → TS.pick K E d (w (y ⊟ x)) ⊞ a ≈ a
        go (yes e) = ⊥-elim (neq (trans (sym e) h))
        go (no _) = via (zeroF ⊞ a) (a ⊞ zeroF) a (CS.⊞F-comm K E zeroF a) (CS.⊞F-zeroʳ K E a)

      gap-add : ∀ p x y z → gap p x y ⊞ gap p y z ≈ gap p x z
      gap-add p x y z =
        via (gap p x y ⊞ gap p y z) (TS.pick K E d (u ⊞ v)) (gap p x z)
          (TS.pick-⊞ K E d u v)
          (TS.pick-cong K E d {u ⊞ v} {w (z ⊟ x)} (sym (add x y z)))
        where
        d = rk p ℕP.≟ n
        u = w (y ⊟ x)
        v = w (z ⊟ y)

      -- p is the prefix already scanned. x is its last position, or an
      -- arbitrary starting point when the prefix is empty.
      run : List Point → Point → List Point → Frac
      run p x [] = zeroF
      run p x (y ∷ ys) = gap p x y ⊞ run (p ++ y ∷ []) y ys

      join : ∀ p x y zs → rk (p ++ zs) ≡ 1 →
        gap p x y ⊞ run p y zs ≈ run p x zs
      join p x y [] h = skip p x y zeroF (trans (cong rk (sym (++-identityʳ p))) h)
      join p x y (z ∷ zs) h =
        via (a ⊞ (b ⊞ c)) ((a ⊞ b) ⊞ c) (gap p x z ⊞ c)
          (sym (CS.⊞F-assoc K E a b c))
          (CS.⊞F-congˡ K E {a ⊞ b} {gap p x z} {c} (gap-add p x y z))
        where
        a = gap p x y
        b = gap p y z
        c = run (p ++ z ∷ []) z zs

      Goal : List Point → Point → List Point → Set
      Goal p x xs = ∀ q → f p ≡ q → rk (q ++ f xs) ≡ 1 → run p x xs ≈ run q x (f xs)

      same-gap : ∀ p q x y → f p ≡ q → gap p x y ≈ gap q x y
      same-gap p q x y eq =
        subst (λ r → gap p x y ≈ TS.pick K E (r ℕP.≟ n) (w (y ⊟ x)))
          (trans (stable p) (cong rk eq)) (CP.≈-refl K E {gap p x y})

      step : ∀ p x y ys → Goal (p ++ y ∷ []) y ys → Goal p x (y ∷ ys)
      step p x y ys ih q eq h with keep y | filter-++ (λ a → T? (keep a)) p (y ∷ [])
      ... | true | ext = CS.⊞F-cong K E {gap p x y} {gap q x y} {run (p ++ y ∷ []) y ys} {run (q ++ y ∷ []) y (f ys)}
        (same-gap p q x y eq)
        (ih (q ++ y ∷ []) eq′ (trans (cong rk (++-assoc q (y ∷ []) (f ys))) h))
        where
        eq′ : f (p ++ y ∷ []) ≡ q ++ y ∷ []
        eq′ = trans ext (cong (_++ y ∷ []) eq)
      ... | false | ext =
        via (gap p x y ⊞ run (p ++ y ∷ []) y ys) (gap q x y ⊞ run q y (f ys)) (run q x (f ys))
          (CS.⊞F-cong K E {gap p x y} {gap q x y} {run (p ++ y ∷ []) y ys} {run q y (f ys)}
            (same-gap p q x y eq) (ih q eq′ h))
          (join q x y (f ys) h)
        where
        eq′ : f (p ++ y ∷ []) ≡ q
        eq′ = trans ext (trans (++-identityʳ (f p)) eq)

      scan : ∀ p x xs → Goal p x xs
      scan p x [] q eq h = CP.≈-refl K E {zeroF}
      scan p x (y ∷ ys) = step p x y ys (scan (p ++ y ∷ []) y ys)

      cuts : List Point → List Point → Frac
      cuts p xs = coeff n (cutTerms rk w _⊟_ p xs)

      tail : ∀ p y ys → cuts p (y ∷ ys) ≡ run (p ++ y ∷ []) y ys
      tail p y [] = refl
      tail p y (z ∷ zs) = cong (gap (p ++ y ∷ []) y z ⊞_) (tail (p ++ y ∷ []) z zs)

      start : ∀ xs → rk [] ≡ 1 → run [] 0v xs ≈ cuts [] xs
      start [] h = CP.≈-refl K E {zeroF}
      start (y ∷ ys) h = subst (λ a → run [] 0v (y ∷ ys) ≈ a) (sym (tail [] y ys))
        (skip [] 0v y (run (y ∷ []) y ys) h)

  inactive-cuts : ∀ (keep : Point → Bool) (rk : List Point → ℕ) (w : Point → Frac) →
    (∀ L → rk L ≡ rk (filterᵇ keep L)) → rk [] ≡ 1 →
    (∀ x y z → w (z ⊟ x) ≈ w (y ⊟ x) ⊞ w (z ⊟ y)) →
    ∀ L → rk (filterᵇ keep L) ≡ 1 → ∀ n → n ≢ 1 →
    coeff n (cutTerms rk w _⊟_ [] L) ≈ coeff n (cutTerms rk w _⊟_ [] (filterᵇ keep L))
  inactive-cuts keep rk w stable empty add L full n neq =
    via (cuts [] L) (run [] 0v L) (cuts [] (f L)) (sym (start L empty))
      (via (run [] 0v L) (run [] 0v (f L)) (cuts [] (f L))
        (scan [] 0v L [] refl full) (start (f L) empty))
    where open Scan keep rk w stable add n neq
