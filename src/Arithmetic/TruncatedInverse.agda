{-# OPTIONS --safe --without-K #-}
-- Inverses modulo Xⁿ: a polynomial whose constant coefficient is a unit has an inverse in A[X]/(Xⁿ).
--
-- Write f = u + X·g with u a unit, v = u⁻¹, and e = X·(v·g), so that v·f = 1 + e. The partial sums
--   G₀ = 0,   G_(k+1) = 1 − e·G_k
-- satisfy (1 + e)·G_k = 1 − (−e)^k (`geo`), by induction. Since e is divisible by X, (−e)^n = Xⁿ·(−v g)ⁿ is zero
-- modulo Xⁿ, hence f·(v·G_n) ≡ 1 mod Xⁿ (`inverse-mod`). Over a commutative ring, with no division or field.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §9 (units of power series rings).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Arithmetic.TruncatedInverse {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

open import Polynomial.ListRing.Propositional isRing
open import Polynomial.ListTruncated.Propositional isRing
open import Algebra.Bundles using (CommutativeRing)

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
import Ring.IntegerSolver polyRing as P
open P using (_:=_; _:+_; _:*_)
open import Data.Integer.Base using (+_)

Unit : A → Set
Unit u = Σ A (λ v → u * v ≡ 1#)

private
  one : Poly
  one = const 1#

  -- (−e)^k and the partial sums G_k.
  W : Poly → ℕ → Poly
  W e zero = one
  W e (suc k) = (-ₚ e) *ₚ W e k

  G : Poly → ℕ → Poly
  G e zero = []
  G e (suc k) = one +ₚ (-ₚ e) *ₚ G e k

  geo : ∀ e k → (one +ₚ e) *ₚ G e k ≈ₚ one +ₚ (-ₚ W e k)
  geo e zero = ≈-trans (*-zeroʳ (one +ₚ e)) (≈-sym (sub-self one))
  geo e (suc k) = ≈-trans (expand e (G e k))
    (≈-trans (+-cong ≈-refl (*-congʳ (-ₚ e) (geo e k))) (final e (W e k)))
    where
    expand : ∀ e g → (one +ₚ e) *ₚ (one +ₚ (-ₚ e) *ₚ g) ≈ₚ (one +ₚ e) +ₚ (-ₚ e) *ₚ ((one +ₚ e) *ₚ g)
    expand = P.solve 2 (λ e g → (P.con (+ 1) :+ e) :* (P.con (+ 1) :+ (P.:- e) :* g) :=
                               (P.con (+ 1) :+ e) :+ (P.:- e) :* ((P.con (+ 1) :+ e) :* g)) ≈-refl
    final : ∀ e w → (one +ₚ e) +ₚ (-ₚ e) *ₚ (one +ₚ (-ₚ w)) ≈ₚ one +ₚ (-ₚ ((-ₚ e) *ₚ w))
    final = P.solve 2 (λ e w → (P.con (+ 1) :+ e) :+ (P.:- e) :* (P.con (+ 1) :+ (P.:- w)) :=
                              P.con (+ 1) :+ (P.:- ((P.:- e) :* w))) ≈-refl

  Xshift : ∀ p → X *ₚ p ≈ₚ (0# ∷ p)
  Xshift p = ≈-trans (*-comm X p) (≈-trans (*-shift p (1# ∷ [])) (cons-cong refl (*-identityʳ p)))

  Pw : Poly → ℕ → Poly
  Pw z zero = one
  Pw z (suc k) = z *ₚ Pw z k

  -- (−X w)^k = Xᵏ · (−w)^k.
  W-low : ∀ w k → W (X *ₚ w) k ≈ₚ Xpow k *ₚ Pw (-ₚ w) k
  W-low w zero = ≈-sym (*-identityˡ one)
  W-low w (suc k) = ≈-trans (*-congʳ (-ₚ (X *ₚ w)) (W-low w k))
    (≈-trans (mix X w (Xpow k) (Pw (-ₚ w) k))
      (*-congˡ (-ₚ w *ₚ Pw (-ₚ w) k) (≈-trans (Xshift (Xpow k)) ≈-refl)))
    where
    mix : ∀ x w a b → (-ₚ (x *ₚ w)) *ₚ (a *ₚ b) ≈ₚ (x *ₚ a) *ₚ ((-ₚ w) *ₚ b)
    mix = P.solve 4 (λ x w a b → (P.:- (x :* w)) :* (a :* b) := (x :* a) :* ((P.:- w) :* b)) ≈-refl

  W-zero : ∀ w n → W (X *ₚ w) n ≈[ n ] []
  W-zero w n = trans′ (lift (W-low w n)) (trans′ (*-congˡ′ n (Pw (-ₚ w) n) (Xⁿ≈0 n)) (lift (*-comm-zero (Pw (-ₚ w) n))))
    where *-comm-zero : ∀ q → [] *ₚ q ≈ₚ []
          *-comm-zero q = ≈-refl

  module R = CommutativeRing Ring

  cons1 : ∀ w → (1# ∷ w) ≈ₚ one +ₚ (0# ∷ w)
  cons1 w = coeffs go
    where
    go : ∀ n → coeff (1# ∷ w) n ≡ coeff (one +ₚ (0# ∷ w)) n
    go zero = sym (trans (coeff-+ one (0# ∷ w) zero) (R.+-identityʳ 1#))
    go (suc n) = sym (trans (coeff-+ one (0# ∷ w) (suc n)) (R.+-identityˡ (coeff w n)))

  -- v · f = 1 + X·(v · tl f) when v · hd f = 1.
  scale-f : ∀ v f → v * hd f ≡ 1# → v · f ≈ₚ one +ₚ X *ₚ (v · tl f)
  scale-f v f vu = ≈-trans (·-cong refl (split f))
    (≈-trans (cons-cong vu ≈-refl) (≈-trans (cons1 (v · tl f)) (+-cong (≈-refl {one}) (≈-sym (Xshift (v · tl f))))))

-- A polynomial with unit constant coefficient is invertible modulo Xⁿ.
inverse-mod : ∀ n f → Unit (hd f) → Σ Poly (λ C → f *ₚ C ≈[ n ] const 1#)
inverse-mod n f (v , uv) = v · G e n , trans′ (lift step) (trans′ (+-cong′ refl′ (neg-cong′ (W-zero w n))) (lift cancel))
  where
  w = v · tl f
  e = X *ₚ w
  vu : v * hd f ≡ 1#
  vu = trans (R.*-comm v (hd f)) uv
  step : f *ₚ (v · G e n) ≈ₚ one +ₚ (-ₚ W e n)
  step = ≈-trans (*-· f v (G e n)) (≈-trans (≈-sym (·-* v f (G e n))) (≈-trans (*-congˡ (G e n) (scale-f v f vu)) (geo e n)))
  cancel : one +ₚ (-ₚ []) ≈ₚ one
  cancel = +-identityʳₚ one
