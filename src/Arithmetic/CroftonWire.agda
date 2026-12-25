{-# OPTIONS --safe --without-K #-}
-- Full-circle wire law with the 1/4 calibration, over an ordered domain K.
--
-- For a gap e = (e₁,e₂) of length ℓ (in K) the circle splits at ±J e into two
-- half circles. On the half from −Je to Je the integrand |⟨u,e⟩| equals ⟨u,e⟩,
-- on the other half it equals ⟨u,−e⟩. A counterclockwise chain of sectors on
-- each half has weight 2ℓ (`Arithmetic.CroftonPrice.half-wire`, applied to e
-- and to −e), so the full circle has weight 4ℓ, and with the factor 1/4
--
--   quarter (fr (ℓ+ℓ) ⊞ fr (ℓ+ℓ)) ≈ fr ℓ.
--
-- Theorem `full-circle-wire`. For chains c₁ from −Je to Je (gap e) and c₂ from
-- Je to −Je (gap −e), the total weight is ≈ fr(4ℓ), and `quarter` of it is ≈ fr ℓ.
-- `wire-price` restates `cutTerms-two`: a two-site placement has the single
-- term (rk {p} , w (q − p)). With w the calibrated circle total of the gap, the
-- coefficient is ≈ fr ℓ by `full-circle-quarter`, i.e. the price is ℓ · log₂ rk{p}.
--
-- Not proved here: that every closed sector list of `CroftonSectors` splits
-- into two such chains (rotation at ±m′), and invariance of φ under positive
-- scaling. Lengths (K) and log prices (formal sums) stay separate; the order on
-- formal sums is not asserted.
module Arithmetic.CroftonWire where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonPrice as CP
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
import Data.Rational.Base as ℚ
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (+_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K
  open Lemmas K
  open Embedding E
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)
  open Lengths K E using (IsLenK)
  open IsLenK
  open CP.Frac
  Frac = CP.Frac K E
  Ray = CP.Ray K E
  infix 4 _≈_
  infixl 6 _⊞_
  _≈_ = CP._≈_ K E
  _⊞_ = CP._⊞_ K E
  fr = CP.fr K E
  φ = CP.φ K E
  chainSum = CP.chainSum K E
  lastRay = CP.lastRay K E
  ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
  ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}
  ⊞-congʳ : ∀ {c a b} → a ≈ b → c ⊞ a ≈ c ⊞ b
  ⊞-congʳ {c} {a} {b} = CP.⊞-congʳ K E {c} {a} {b}
  module Wire = CP.Wire K E

  -- The calibration 1/4 applied to a fraction.
  four : Carrier
  four = (1# + 1#) + (1# + 1#)

  four≢0 : four ≢ 0#
  four≢0 h = 4≢0ℚ (ι-inj0 (trans ι4 h))
    where
    4≢0ℚ : (ℚ.1ℚ ℚ.+ ℚ.1ℚ) ℚ.+ (ℚ.1ℚ ℚ.+ ℚ.1ℚ) ≢ ℚ.0ℚ
    4≢0ℚ ()
    ι4 : ι ((ℚ.1ℚ ℚ.+ ℚ.1ℚ) ℚ.+ (ℚ.1ℚ ℚ.+ ℚ.1ℚ)) ≡ four
    ι4 = trans (ι-+ _ _) (cong₂ _+_ (trans (ι-+ _ _) (cong₂ _+_ ι-1 ι-1)) (trans (ι-+ _ _) (cong₂ _+_ ι-1 ι-1)))

  mul≢0 : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#
  mul≢0 a≠0 b≠0 p with no-zero-divisors p
  ... | inj₁ z = a≠0 z
  ... | inj₂ z = b≠0 z

  quarter : Frac → Frac
  quarter x = record { num = num x ; den = four * den x ; den≢0 = mul≢0 four≢0 (den≢0 x) }

  ⊞-comm : ∀ x y → x ⊞ y ≈ y ⊞ x
  ⊞-comm x y = go (num x) (num y) (den x) (den y)
    where
    go : ∀ a b c d → (a * d + b * c) * (d * c) ≡ (b * c + a * d) * (c * d)
    go = λ a b c d → solve 4 (λ a b c d → ((a :* d) :+ (b :* c)) :* (d :* c) := ((b :* c) :+ (a :* d)) :* (c :* d)) refl a b c d

  ⊞-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x ⊞ y ≈ x′ ⊞ y′
  ⊞-cong {x} {x′} {y} {y′} hx hy =
    ≈-trans {x ⊞ y} {x ⊞ y′} {x′ ⊞ y′} (⊞-congʳ {x} {y} {y′} hy)
      (≈-trans {x ⊞ y′} {y′ ⊞ x} {x′ ⊞ y′} (⊞-comm x y′)
        (≈-trans {y′ ⊞ x} {y′ ⊞ x′} {x′ ⊞ y′} (⊞-congʳ {y′} {x} {x′} hx) (⊞-comm y′ x′)))

  quarter-cong : ∀ {x y} → x ≈ y → quarter x ≈ quarter y
  quarter-cong {x} {y} h = go (num x) (num y) (den x) (den y) h
    where
    go : ∀ a b c d → a * d ≡ b * c → a * (four * d) ≡ b * (four * c)
    go a b c d h = trans (sw a four d) (trans (cong (four *_) h) (sym (sw b four c)))
      where sw : ∀ a f d → a * (f * d) ≡ f * (a * d)
            sw = λ a f d → solve 3 (λ a f d → a :* (f :* d) := f :* (a :* d)) refl a f d

  -- (ℓ+ℓ) + (ℓ+ℓ) over 1·1, calibrated, equals ℓ.
  quarter-4 : ∀ ℓ → quarter (fr (ℓ + ℓ) ⊞ fr (ℓ + ℓ)) ≈ fr ℓ
  quarter-4 ℓ = go ℓ
    where
    go : ∀ ℓ → ((ℓ + ℓ) * 1# + (ℓ + ℓ) * 1#) * 1# ≡ ℓ * (four * (1# * 1#))
    go = λ ℓ → solve 1 (λ ℓ → (((ℓ :+ ℓ) :* con (+ 1)) :+ ((ℓ :+ ℓ) :* con (+ 1))) :* con (+ 1)
                 := ℓ :* (((con (+ 1) :+ con (+ 1)) :+ (con (+ 1) :+ con (+ 1))) :* (con (+ 1) :* con (+ 1)))) refl ℓ

  module Circle (e₁ e₂ : ℚ) (ℓ : Carrier) (lE : IsLenK (e₁ , e₂) ℓ) (lE′ : IsLenK (ℚ.- e₁ , ℚ.- e₂) ℓ) (ℓ≢0 : ℓ ≢ 0#) where
    module W₁ = Wire e₁ e₂ ℓ lE ℓ≢0
    module W₂ = Wire (ℚ.- e₁) (ℚ.- e₂) ℓ lE′ ℓ≢0

    -- Chain c₁ (gap e) from −Je to Je and chain c₂ (gap −e) from Je to −Je.
    full-circle-wire : ∀ {S₁ rest₁ S₂ rest₂} →
      lastRay S₁ rest₁ ≡ W₁.rJ → lastRay S₂ rest₂ ≡ W₂.rJ →
      chainSum W₁.e W₁.rJ′ S₁ rest₁ ⊞ chainSum W₂.e W₂.rJ′ S₂ rest₂ ≈ fr (ℓ + ℓ) ⊞ fr (ℓ + ℓ)
    full-circle-wire {S₁} {rest₁} {S₂} {rest₂} q₁ q₂ =
      ⊞-cong {chainSum W₁.e W₁.rJ′ S₁ rest₁} {fr (ℓ + ℓ)} {chainSum W₂.e W₂.rJ′ S₂ rest₂} {fr (ℓ + ℓ)}
        (W₁.half-wire {W₁.rJ′} {S₁} {rest₁} W₁.φ-J′ (subst (λ R → φ W₁.e R ≈ fr (- ℓ)) (sym q₁) W₁.φ-J))
        (W₂.half-wire {W₂.rJ′} {S₂} {rest₂} W₂.φ-J′ (subst (λ R → φ W₂.e R ≈ fr (- ℓ)) (sym q₂) W₂.φ-J))

    -- With the 1/4 calibration the circle integral of |⟨u,e⟩| gives the length ℓ.
    full-circle-quarter : ∀ {S₁ rest₁ S₂ rest₂} →
      lastRay S₁ rest₁ ≡ W₁.rJ → lastRay S₂ rest₂ ≡ W₂.rJ →
      quarter (chainSum W₁.e W₁.rJ′ S₁ rest₁ ⊞ chainSum W₂.e W₂.rJ′ S₂ rest₂) ≈ fr ℓ
    full-circle-quarter {S₁} {rest₁} {S₂} {rest₂} q₁ q₂ =
      ≈-trans {quarter (chainSum W₁.e W₁.rJ′ S₁ rest₁ ⊞ chainSum W₂.e W₂.rJ′ S₂ rest₂)}
              {quarter (fr (ℓ + ℓ) ⊞ fr (ℓ + ℓ))} {fr ℓ}
        (quarter-cong {chainSum W₁.e W₁.rJ′ S₁ rest₁ ⊞ chainSum W₂.e W₂.rJ′ S₂ rest₂} {fr (ℓ + ℓ) ⊞ fr (ℓ + ℓ)} (full-circle-wire {S₁} {rest₁} {S₂} {rest₂} q₁ q₂))
        (quarter-4 ℓ)

  -- One-cut price of a two-site placement: terms (rank , weight) of
  -- `CroftonPrice.cutTerms` for the sites p, q, where the weight of the gap is
  -- the calibrated circle total. It equals the formal sum ℓ · log₂ rk{p}.
  wire-price : ∀ (rk : List Point → ℕ) (w : Point → Frac) (sub : Point → Point → Point) p q →
    CP.cutTerms rk w sub [] (p ∷ q ∷ []) ≡ (rk (p ∷ []) , w (sub q p)) ∷ []
  wire-price rk w sub p q = CP.cutTerms-two rk w sub p q
