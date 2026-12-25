{-# OPTIONS --safe --without-K #-}
-- The finite Crofton price of a set of sites, and its value for two sites.
--
-- A sector (A , B) orders the sites by ⟨A+B,·⟩. Each prefix of this order is a
-- cut; it contributes the rank of the prefix with the weight of the gap to
-- the next site (Arithmetic.CroftonPrice.cutTerms). The price is the list of
-- all these terms, with every weight multiplied by 1/4:
--
--   price rk sites : LogSum Frac          a term (r , w) denotes w · log₂ r
--
-- `L ≋ L′` says that every rank n has the same total coefficient in L and L′.
-- This is equality of formal sums. It says nothing about real values of
-- logarithms, and no order on formal sums is defined here.
--
-- Theorem `two-site-price`. For p ≠ q, ℓ the length of p − q in K, and a rank
-- function with rk {p} = rk {q} = r,
--
--   price rk (p ∷ q ∷ []) ≋ (r , fr ℓ) ∷ []          i.e. ‖p−q‖ · log₂ r.
--
-- The hypothesis rk {p} = rk {q} is the equality of the ranks of complementary
-- cuts. It is needed because p comes first on one arc of the circle and q on the
-- other. That a given tensor network has these ranks is not proved here.
module Arithmetic.CroftonTwoSitePrice where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonPrice as CP
open CP using (LogSum; cutTerms)
open import Arithmetic.CroftonSectors using (_⊟_; 0v; orderOn; sectors) renaming (_⊞_ to _⊞v_)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonTwoSite as CT
import Arithmetic.CroftonWire as CW
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec; dot; neg)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; -_) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _-_ to _-ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no; ⌊_⌋)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Bool.Base using (if_then_else_)

------------------------------------------------------------------------
-- The gap p − q and the order of p and q

⊟-flip : ∀ p q → q ⊟ p ≡ neg (p ⊟ q)
⊟-flip (p₁ , p₂) (q₁ , q₂) = cong₂ _,_ (go p₁ q₁) (go p₂ q₂)
  where go : ∀ a b → b -ℚ a ≡ - (a -ℚ b)
        go = solve-∀

⊟-zero : ∀ p q → p ⊟ q ≡ 0v → p ≡ q
⊟-zero (p₁ , p₂) (q₁ , q₂) h = cong₂ _,_ (go p₁ q₁ (cong proj₁ h)) (go p₂ q₂ (cong proj₂ h))
  where
  add-back : ∀ a b → a ≡ (a -ℚ b) +ℚ b
  add-back = solve-∀
  go : ∀ a b → a -ℚ b ≡ 0ℚ → a ≡ b
  go a b z = trans (add-back a b) (trans (cong (_+ℚ b) z) (Q.+-identityˡ b))

private
  dot-⊟ : ∀ m p q → dot m p ≡ dot m (p ⊟ q) +ℚ dot m q
  dot-⊟ (m₁ , m₂) (p₁ , p₂) (q₁ , q₂) = go m₁ m₂ p₁ p₂ q₁ q₂
    where go : ∀ m₁ m₂ p₁ p₂ q₁ q₂ → m₁ *ℚ p₁ +ℚ m₂ *ℚ p₂ ≡
               (m₁ *ℚ (p₁ -ℚ q₁) +ℚ m₂ *ℚ (p₂ -ℚ q₂)) +ℚ (m₁ *ℚ q₁ +ℚ m₂ *ℚ q₂)
          go = solve-∀

gap-nonpos : ∀ m p q → dot m p ≤ dot m q → ¬ (0ℚ < dot m (p ⊟ q))
gap-nonpos m p q h 0<g = Q.≤⇒≯ h
  (subst (dot m q <_) (sym (dot-⊟ m p q))
    (subst (_< dot m (p ⊟ q) +ℚ dot m q) (Q.+-identityˡ (dot m q)) (Q.+-monoˡ-< (dot m q) 0<g)))

gap-pos : ∀ m p q → ¬ (dot m p ≤ dot m q) → 0ℚ < dot m (p ⊟ q)
gap-pos m p q n = Q.≰⇒> (λ g≤0 → n
  (subst (_≤ dot m q) (sym (dot-⊟ m p q))
    (subst (dot m (p ⊟ q) +ℚ dot m q ≤_) (Q.+-identityˡ (dot m q)) (Q.+-monoˡ-≤ (dot m q) g≤0))))

------------------------------------------------------------------------
-- Prices with coefficients in the fractions over K

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; 0#; 1#; _+_; _*_)
  open Lemmas K
  open S using (solve; _:+_; _:*_; _:=_; con)
  open Lengths K E using (IsLenK)
  open CP.Frac
  private
    Frac = CP.Frac K E
    fr = CP.fr K E
    infix 4 _≈_
    infixl 6 _⊞_
    _≈_ : Frac → Frac → Set
    _≈_ = CP._≈_ K E
    _⊞_ : Frac → Frac → Frac
    _⊞_ = CP._⊞_ K E
    ≈-refl : ∀ {x} → x ≈ x
    ≈-refl {x} = CP.≈-refl K E {x}
    ≈-sym : ∀ {x y} → x ≈ y → y ≈ x
    ≈-sym {x} {y} = CP.≈-sym K E {x} {y}
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
    ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}
    ⊞-congʳ : ∀ {c a b} → a ≈ b → c ⊞ a ≈ c ⊞ b
    ⊞-congʳ {c} {a} {b} = CP.⊞-congʳ K E {c} {a} {b}
    quarter = CW.quarter K E
    four = CW.four K E

  ----------------------------------------------------------------
  -- Equality of formal sums: equal total coefficient of every rank

  pick : ∀ {r n : ℕ} → Dec (r ≡ n) → Frac → Frac
  pick (yes _) w = w
  pick (no _)  _ = fr 0#

  coeff : ℕ → LogSum Frac → Frac
  coeff n []            = fr 0#
  coeff n ((r , w) ∷ L) = pick (r ℕP.≟ n) w ⊞ coeff n L

  infix 4 _≋_
  _≋_ : LogSum Frac → LogSum Frac → Set
  L ≋ L′ = ∀ n → coeff n L ≈ coeff n L′

  pick-cong : ∀ {r n} (d : Dec (r ≡ n)) {v w} → v ≈ w → pick d v ≈ pick d w
  pick-cong (yes _) h = h
  pick-cong (no _)  _ = ≈-refl {fr 0#}

  pick-⊞ : ∀ {r n} (d : Dec (r ≡ n)) v w → pick d v ⊞ pick d w ≈ pick d (v ⊞ w)
  pick-⊞ (yes _) v w = ≈-refl {v ⊞ w}
  pick-⊞ (no _)  v w = CS.⊞F-zeroʳ K E (fr 0#)

  pick-0 : ∀ {r n} (d : Dec (r ≡ n)) → pick d (fr 0#) ≈ fr 0#
  pick-0 (yes _) = ≈-refl {fr 0#}
  pick-0 (no _)  = ≈-refl {fr 0#}

  ----------------------------------------------------------------
  -- The calibration 1/4 is additive

  quarter-⊞ : ∀ x y → quarter x ⊞ quarter y ≈ quarter (x ⊞ y)
  quarter-⊞ x y = go (num x) (num y) (den x) (den y) four
    where
    go : ∀ a b c d f → (a * (f * d) + b * (f * c)) * (f * (c * d)) ≡ (a * d + b * c) * ((f * c) * (f * d))
    go = λ a b c d f → solve 5 (λ a b c d f →
      ((a :* (f :* d)) :+ (b :* (f :* c))) :* (f :* (c :* d)) := ((a :* d) :+ (b :* c)) :* ((f :* c) :* (f :* d))) refl a b c d f

  quarter-0 : quarter (fr 0#) ≈ fr 0#
  quarter-0 = trans (*-zeroˡ 1#) (sym (*-zeroˡ (four * 1#)))

  calibrate : LogSum Frac → LogSum Frac
  calibrate = map (λ t → proj₁ t , quarter (proj₂ t))

  module WithTotal (tl : ∀ v → Σ Carrier (IsLenK v)) where
    open CS.WithTotal K E tl using (wt; signedW; signedW-pos; signedW-neg; sumW)
    open CT.WithTotal K E tl using (wire-quarter)

    -- Terms of one sector, and the price of the sites.
    sectorTerms : (List Point → ℕ) → List Point → Vec × Vec → LogSum Frac
    sectorTerms rk sites (A , B) = cutTerms rk (λ d → wt d A B) _⊟_ [] (orderOn (A ⊞v B) sites)

    price : (List Point → ℕ) → List Point → LogSum Frac
    price rk sites = calibrate (concatMap (sectorTerms rk sites) (sectors sites))

    ----------------------------------------------------------------
    -- Two sites: one term per sector, with the signed weight of p − q

    module _ (rk : List Point → ℕ) (p q : Point) (r : ℕ) (rp : rk (p ∷ []) ≡ r) (rq : rk (q ∷ []) ≡ r) where
      term : Vec × Vec → ℕ × Frac
      term s = r , signedW (p ⊟ q) s

      sector-two : ∀ s → sectorTerms rk (p ∷ q ∷ []) s ≡ term s ∷ []
      sector-two (A , B) = go (dot m p Q.≤? dot m q)
        where
        m = A ⊞v B
        go : (d : Dec (dot m p ≤ dot m q)) →
          cutTerms rk (λ d → wt d A B) _⊟_ [] (if ⌊ d ⌋ then p ∷ q ∷ [] else q ∷ p ∷ []) ≡ term (A , B) ∷ []
        go (yes h) = cong₂ (λ n w → (n , w) ∷ []) rp
          (trans (cong (λ d → wt d A B) (⊟-flip p q)) (sym (signedW-neg (p ⊟ q) A B (gap-nonpos m p q h))))
        go (no n)  = cong₂ (λ n w → (n , w) ∷ []) rq (sym (signedW-pos (p ⊟ q) A B (gap-pos m p q n)))

      terms-two : ∀ ps → concatMap (sectorTerms rk (p ∷ q ∷ [])) ps ≡ map term ps
      terms-two []       = refl
      terms-two (s ∷ ps) = cong₂ _++_ (sector-two s) (terms-two ps)

      coeff-terms : ∀ n ps → coeff n (calibrate (map term ps)) ≈ pick (r ℕP.≟ n) (quarter (sumW (p ⊟ q) ps))
      coeff-terms n [] = ≈-sym {pick d (quarter (fr 0#))} {fr 0#}
        (≈-trans {pick d (quarter (fr 0#))} {pick d (fr 0#)} {fr 0#} (pick-cong d {quarter (fr 0#)} {fr 0#} quarter-0) (pick-0 d))
        where d = r ℕP.≟ n
      coeff-terms n (s ∷ ps) =
        ≈-trans {pick d w ⊞ coeff n (calibrate (map term ps))} {pick d w ⊞ pick d W} {pick d (quarter (signedW (p ⊟ q) s ⊞ sumW (p ⊟ q) ps))}
          (⊞-congʳ {pick d w} {coeff n (calibrate (map term ps))} {pick d W} (coeff-terms n ps))
          (≈-trans {pick d w ⊞ pick d W} {pick d (w ⊞ W)} {pick d (quarter (signedW (p ⊟ q) s ⊞ sumW (p ⊟ q) ps))}
            (pick-⊞ d w W)
            (pick-cong d {w ⊞ W} {quarter (signedW (p ⊟ q) s ⊞ sumW (p ⊟ q) ps)} (quarter-⊞ (signedW (p ⊟ q) s) (sumW (p ⊟ q) ps))))
        where
        d = r ℕP.≟ n
        w W : Frac
        w = quarter (signedW (p ⊟ q) s)
        W = quarter (sumW (p ⊟ q) ps)

      two-site-price : ∀ {ℓ} → p ≢ q → IsLenK (p ⊟ q) ℓ → price rk (p ∷ q ∷ []) ≋ (r , fr ℓ) ∷ []
      two-site-price {ℓ} p≢q lE n =
        subst (λ L → coeff n (calibrate L) ≈ pick d (fr ℓ) ⊞ fr 0#) (sym (terms-two secs))
          (≈-trans {coeff n (calibrate (map term secs))} {pick d (quarter (sumW (p ⊟ q) secs))} {pick d (fr ℓ) ⊞ fr 0#}
            (coeff-terms n secs)
            (≈-trans {pick d (quarter (sumW (p ⊟ q) secs))} {pick d (fr ℓ)} {pick d (fr ℓ) ⊞ fr 0#}
              (pick-cong d {quarter (sumW (p ⊟ q) secs)} {fr ℓ}
                (wire-quarter (p ∷ q ∷ []) {p ⊟ q} {ℓ} (here refl) (λ z → p≢q (⊟-zero p q z)) lE))
              (≈-sym {pick d (fr ℓ) ⊞ fr 0#} {pick d (fr ℓ)} (CS.⊞F-zeroʳ K E (pick d (fr ℓ))))))
        where
        d = r ℕP.≟ n
        secs = sectors (p ∷ q ∷ [])

    -- The same theorem at the length given by tl, for instances of K.
    two-site-price-total : ∀ rk p q r → rk (p ∷ []) ≡ r → rk (q ∷ []) ≡ r → p ≢ q →
      price rk (p ∷ q ∷ []) ≋ (r , fr (proj₁ (tl (p ⊟ q)))) ∷ []
    two-site-price-total rk p q r rp rq p≢q =
      two-site-price rk p q r rp rq {proj₁ (tl (p ⊟ q))} p≢q (proj₂ (tl (p ⊟ q)))
