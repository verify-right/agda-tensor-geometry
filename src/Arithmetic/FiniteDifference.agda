{-# OPTIONS --safe --without-K #-}
-- Finite differences of functions ℤ → A over a commutative ring A.
--
-- Backward difference   Δ f s = f s − f (s − 1)
-- Forward difference    ∇ f s = f (s + 1) − f s.
--
-- Results.
--   Δ^L f s = Σ_{a=0}^{L} (−1)^a C(L,a) f(s − a)        (`Δ^-formula`, Pascal induction)
--   ∇^L f s = Δ^L f (s + L)                              (`forward-backward`)
--   Δ(P ⋆ g) = P ⋆ Δg for a finitely supported P, where
--   (P ⋆ g) s = Σ_{j<n} P j · g(s − j)                   (`conv-Δ`, `conv-Δ^`)
--   zero kernel gives zero (`conv-zero`), the delta at 0 gives the identity
--   (`conv-delta`), hence Δ^L (δ ⋆ f) = Δ^L f (`Δ^-delta`).
-- Forward difference is the backward difference evaluated at s + L, not the
-- negative of it for odd L.
--
-- The binomial coefficient is `Arithmetic.WeightedPolynomial.choose`
-- (Pascal's recursion).  `n × x` is stdlib's n-fold sum.
-- The formula is the finite-difference identity found in e.g.
--   Graham, Knuth, Patashnik, Concrete Mathematics, 2nd ed., (5.40)-(5.42).
-- Constructive; no field, order or division is used.
open import Algebra.Bundles using (CommutativeRing)

module Arithmetic.FiniteDifference {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; pred) renaming (suc to sucℤ)
import Data.Integer.Properties as ZP
open import Data.Maybe.Base using (nothing)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Arithmetic.WeightedPolynomial using (choose; choose-zero)

open CommutativeRing R renaming (Carrier to A)
open import Algebra.Properties.Monoid.Mult +-monoid using (_×_; ×-homo-+; ×-congʳ)
open import Tactic.RingSolver.Core.AlmostCommutativeRing using (fromCommutativeRing)
open import Tactic.RingSolver.NonReflective (fromCommutativeRing R (λ _ → nothing))
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.BoundedSum using (hom)
open import Polynomial.BoundedSum R using (sumN; sumN-rules; sumN-cong; sumN-head; sumN-zero; sumN-+)
open import Polynomial.Elimination +-monoid using (homomorphism)
open import Algebra.Properties.AbelianGroup +-abelianGroup using (⁻¹-∙-comm; ε⁻¹≈ε)

infix 4 _≐_
_≐_ : (ℤ → A) → (ℤ → A) → Set ℓ
f ≐ g = ∀ s → f s ≈ g s

------------------------------------------------------------------------
-- Operators

Δ ∇ : (ℤ → A) → ℤ → A
Δ f s = f s - f (pred s)
∇ f s = f (sucℤ s) - f s

Δ^ ∇^ : ℕ → (ℤ → A) → ℤ → A
Δ^ zero    f = f
Δ^ (suc L) f = Δ (Δ^ L f)
∇^ zero    f = f
∇^ (suc L) f = ∇ (∇^ L f)

-- s ↓ a = pred^a s, the point a steps back; `↓≡-` identifies it with s − a.
_↓_ : ℤ → ℕ → ℤ
s ↓ zero  = s
s ↓ suc a = pred s ↓ a

up : ℕ → ℤ → ℤ
up zero    s = s
up (suc L) s = sucℤ (up L s)

-- Negation is a homomorphism of (A, +), so it commutes with finite sums.
sumN-sub : ∀ g h n → sumN n (λ a → g a - h a) ≈ sumN n g - sumN n h
sumN-sub g h n = trans (sumN-+ n g (λ a → - h a)) (+-congˡ
  (sym (hom +-monoid +-monoid sumN-rules sumN-rules (homomorphism -‿cong (λ x y → sym (⁻¹-∙-comm x y)) ε⁻¹≈ε) n h)))

------------------------------------------------------------------------
-- Δ^L as an alternating binomial sum

-- (−1)^a
sgn : ℕ → A
sgn zero    = 1#
sgn (suc a) = - sgn a

-- a-th term of the expansion of Δ^L f at s
term : ℕ → (ℤ → A) → ℤ → ℕ → A
term L f s a = sgn a * (choose L a × 1#) * f (s ↓ a)

-- Pascal: the (a+1)-st term of level L+1 is the (a+1)-st term of level L
-- minus the a-th term of level L at the previous point.
term-pascal : ∀ L f s a → term (suc L) f s (suc a) ≈ term L f s (suc a) - term L f (pred s) a
term-pascal L f s a =
  trans (*-cong (*-cong refl (×-homo-+ 1# (choose L a) (choose L (suc a)))) refl)
    (trans (solve 4 (λ m u v x → (((m ⊗ (u ⊕ v)) ⊗ x) ⊜ (((m ⊗ v) ⊗ x) ⊕ ((m ⊗ u) ⊗ x))))
              refl (- sgn a) (choose L a × 1#) (choose L (suc a) × 1#) (f (pred s ↓ a)))
      (+-cong refl (trans (*-cong (sym (-‿distribˡ-* (sgn a) (choose L a × 1#))) refl)
                          (sym (-‿distribˡ-* (sgn a * (choose L a × 1#)) (f (pred s ↓ a)))))))
  where open import Algebra.Properties.Ring ring using (-‿distribˡ-*)

term-top : ∀ L f s → term L f s (suc L) ≈ 0#
term-top L f s =
  ≡.subst (λ n → sgn (suc L) * (n × 1#) * f (s ↓ suc L) ≈ 0#) (≡.sym (choose-zero L (suc L) (NP.n<1+n L)))
    (trans (*-cong (zeroʳ _) refl) (zeroˡ _))

-- Δ^L f s = Σ_{a=0}^{L} (−1)^a C(L,a) f(s − a)
Δ^-formula : ∀ L f s → Δ^ L f s ≈ sumN (suc L) (term L f s)
Δ^-formula zero f s = sym (trans (+-identityˡ _) (trans (*-cong (*-identityˡ _) refl) (trans (*-cong (+-identityʳ 1#) refl) (*-identityˡ _))))
Δ^-formula (suc L) f s = begin
  Δ^ L f s - Δ^ L f (pred s)
    ≈⟨ +-cong (Δ^-formula L f s) (-‿cong (Δ^-formula L f (pred s))) ⟩
  sumN (suc L) (term L f s) - sumN (suc L) (term L f (pred s))
    ≈⟨ +-cong (sumN-head L (term L f s)) refl ⟩
  (h + q) - w
    ≈⟨ solve 3 (λ h q w → ((h ⊕ q) ⊕ ⊝ w) ⊜ (h ⊕ (q ⊕ ⊝ w))) refl h q w ⟩
  h + (q - w)
    ≈⟨ +-cong refl (+-cong (sym (trans (+-cong refl (term-top L f s)) (+-identityʳ q))) refl) ⟩
  h + ((q + term L f s (suc L)) - w)
    ≈⟨ +-cong refl (sym (trans (sumN-sub (λ a → term L f s (suc a)) (term L f (pred s)) (suc L))
                              (+-cong (+-cong refl refl) refl))) ⟩
  h + sumN (suc L) (λ a → term L f s (suc a) - term L f (pred s) a)
    ≈⟨ +-cong refl (sym (sumN-cong (suc L) (λ a _ → term-pascal L f s a))) ⟩
  h + sumN (suc L) (λ a → term (suc L) f s (suc a))
    ≈⟨ sym (sumN-head (suc L) (term (suc L) f s)) ⟩
  sumN (suc (suc L)) (term (suc L) f s) ∎
  where
  h = term L f s 0
  q = sumN L (λ a → term L f s (suc a))
  w = sumN (suc L) (term L f (pred s))

------------------------------------------------------------------------
-- Congruence and the forward difference

Δ-cong : ∀ {f g} → f ≐ g → Δ f ≐ Δ g
Δ-cong e s = +-cong (e s) (-‿cong (e (pred s)))

Δ^-cong : ∀ L {f g} → f ≐ g → Δ^ L f ≐ Δ^ L g
Δ^-cong zero    e = e
Δ^-cong (suc L) e = Δ-cong (Δ^-cong L e)

pred-↓ : ∀ s a → pred (s ↓ a) ≡ pred s ↓ a
pred-↓ s zero    = ≡.refl
pred-↓ s (suc a) = pred-↓ (pred s) a

up-suc : ∀ L s → up L (sucℤ s) ≡ sucℤ (up L s)
up-suc zero    s = ≡.refl
up-suc (suc L) s = ≡.cong sucℤ (up-suc L s)

-- ∇^L f s = Δ^L f (s + L)
forward-backward : ∀ L f s → ∇^ L f s ≈ Δ^ L f (up L s)
forward-backward zero    f s = refl
forward-backward (suc L) f s =
  trans (+-cong (forward-backward L f (sucℤ s)) (-‿cong (forward-backward L f s)))
    (reflexive (≡.cong₂ (λ x y → Δ^ L f x - Δ^ L f y) (up-suc L s) (≡.sym (ZP.pred-suc (up L s)))))

------------------------------------------------------------------------
-- Convolution with a finitely supported kernel

-- (P ⋆ g) s = Σ_{j<n} P j · g (s − j)
conv : (ℕ → A) → ℕ → (ℤ → A) → ℤ → A
conv P n g s = sumN n (λ j → P j * g (s ↓ j))

mul-sub : ∀ p x y → p * (x - y) ≈ p * x - p * y
mul-sub p x y = trans (distribˡ p x (- y)) (+-cong refl (sym (-‿distribʳ-* p y)))
  where open import Algebra.Properties.Ring ring using (-‿distribʳ-*)

conv-Δ : ∀ P n g s → Δ (conv P n g) s ≈ conv P n (Δ g) s
conv-Δ P n g s = begin
  conv P n g s - conv P n g (pred s)
    ≈⟨ sym (sumN-sub (λ j → P j * g (s ↓ j)) (λ j → P j * g (pred s ↓ j)) n) ⟩
  sumN n (λ j → P j * g (s ↓ j) - P j * g (pred s ↓ j))
    ≈⟨ sumN-cong n (λ j _ → trans (sym (mul-sub (P j) _ _))
                                 (*-cong refl (+-cong refl (-‿cong (reflexive (≡.cong g (≡.sym (pred-↓ s j)))))))) ⟩
  conv P n (Δ g) s ∎

conv-Δ^ : ∀ L P n g → Δ^ L (conv P n g) ≐ conv P n (Δ^ L g)
conv-Δ^ zero    P n g s = refl
conv-Δ^ (suc L) P n g s = trans (Δ-cong (conv-Δ^ L P n g) s) (conv-Δ P n (Δ^ L g) s)

-- The zero kernel gives zero.
conv-zero : ∀ n g s → conv (λ _ → 0#) n g s ≈ 0#
conv-zero n g s = sumN-zero n _ (λ j _ → zeroˡ _)

-- The delta at 0 is the identity.
delta : ℕ → A
delta zero    = 1#
delta (suc _) = 0#

conv-delta : ∀ n g s → conv delta (suc n) g s ≈ g s
conv-delta n g s =
  trans (sumN-head n (λ j → delta j * g (s ↓ j)))
    (trans (+-cong (*-identityˡ _) (sumN-zero n _ (λ j _ → zeroˡ _))) (+-identityʳ _))

Δ^-delta : ∀ L n f → Δ^ L (conv delta (suc n) f) ≐ Δ^ L f
Δ^-delta L n f = Δ^-cong L (conv-delta n f)

-- The iterated predecessor is integer subtraction.
↓≡- : ∀ s a → s ↓ a ≡ s ℤ.- ℤ.+ a
↓≡- s zero    = ≡.sym (ZP.+-identityʳ s)
↓≡- s (suc a) = ≡.trans (↓≡- (pred s) a) (≡.trans (ZP.pred-+ s (ℤ.- ℤ.+ a)) (≡.sym (≡.trans (≡.cong (λ z → s ℤ.+ z) (ZP.neg-suc a)) (ZP.+-pred s (ℤ.- ℤ.+ a)))))
