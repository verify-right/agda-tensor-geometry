{-# OPTIONS --safe --without-K #-}
-- Pi-free core of  ∫₀^{2π} |⟨e, (cos θ, sin θ)⟩| dθ = 4 |e|.
--
-- The primitive of the unit vector u(θ) = (cos θ, sin θ) is J u = (sin θ, −cos θ),
-- which is linear in the point u. Hence the integral of ⟨e,u⟩ over an arc of the
-- unit circle from a to b is ⟨e, J b − J a⟩, a rational expression in a and b.
-- |⟨e,u⟩| changes sign exactly at the two unit points ±a with ⟨e,a⟩ = 0, so
--   ∫ over a half circle = ±⟨e, J(−a) − J a⟩ = ∓2⟨e, J a⟩,
-- and Lagrange's identity  ⟨e,Ja⟩² + ⟨e,a⟩² = |e|²|a|²  gives  ⟨e,Ja⟩² = |e|².
-- No sine, cosine or π occurs; the length |e| enters only through its square.
-- Elementary mathematics; no source theorem is ported.
module Arithmetic.CircleArcPrimitive where

open import Arithmetic.ProjectionChain using (Vec; dot)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as R using (ℚ)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; sym)

-- Primitive of the unit vector: rotation by −90°.
J : Vec → Vec
J (x , y) = (y , R.- x)

-- Lagrange identity.
lagrange : ∀ e a → (dot e (J a) R.* dot e (J a)) R.+ (dot e a R.* dot e a)
                 ≡ dot e e R.* dot a a
lagrange (e₁ , e₂) (a₁ , a₂) = go e₁ e₂ a₁ a₂
  where
  go : ∀ e₁ e₂ a₁ a₂ →
       ((e₁ R.* a₂ R.+ e₂ R.* (R.- a₁)) R.* (e₁ R.* a₂ R.+ e₂ R.* (R.- a₁)))
       R.+ ((e₁ R.* a₁ R.+ e₂ R.* a₂) R.* (e₁ R.* a₁ R.+ e₂ R.* a₂))
       ≡ (e₁ R.* e₁ R.+ e₂ R.* e₂) R.* (a₁ R.* a₁ R.+ a₂ R.* a₂)
  go = solve-∀

-- At a unit point a orthogonal to e, the half-circle integral ⟨e,Ja⟩ has square |e|².
half-circle-square : ∀ e a → dot e a ≡ R.0ℚ → dot a a ≡ R.1ℚ
                   → dot e (J a) R.* dot e (J a) ≡ dot e e
half-circle-square e a orth unit = trans (pad x) (trans step (trans (cong (ee R.*_) unit) (one ee)))
  where
  x ee : ℚ
  x  = dot e (J a) R.* dot e (J a)
  ee = dot e e
  pad : ∀ y → y ≡ y R.+ (R.0ℚ R.* R.0ℚ)
  pad = solve-∀
  one : ∀ y → y R.* R.1ℚ ≡ y
  one = solve-∀
  step : x R.+ (R.0ℚ R.* R.0ℚ) ≡ ee R.* dot a a
  step = trans (cong₂ R._+_ (refl {x = x}) (sym (cong₂ R._*_ orth orth))) (lagrange e a)
