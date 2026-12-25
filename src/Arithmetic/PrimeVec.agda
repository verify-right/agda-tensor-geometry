{-# OPTIONS --safe --without-K #-}
-- Prime-exponent vectors with coefficients in an ordered abelian group, and the log-cone order.
--
-- A vector v : ℕ → A is a formal sum Σ_p v(p)·log₂ p.  For c ∈ A and n ≥ 1 put
--     c·λ(n)  :=  (p ↦ v_p(n)·c),        v_p(n)·c the ℕ-multiple of `Arithmetic.OrderedAbGroup`.
-- λ is multiplicative: c·λ(mn) = c·λ(m) + c·λ(n) (`lam-mul`), and c·λ(1) = 0 (`lam-1`).
-- The cone order is
--     x ≤ y   iff   y = x + Σ_j (c_j·λ(n_j) − c_j·λ(m_j)),   P c_j,  1 ≤ m_j ≤ n_j.
-- Reflexivity, transitivity, translation invariance and cancellation hold for every ordered
-- abelian group; antisymmetry is in Arithmetic.PrimeVecSeparator.
-- With A = ℤ-valued coefficients this is Arithmetic.LogCone with the generators of
-- Arithmetic.LogConeSeparator (c ∈ ℕ).
open import Arithmetic.OrderedAbGroup

module Arithmetic.PrimeVec (G : OrderedAbGroup) where

open import Algebra.Bundles using (AbelianGroup)
open import Arithmetic.PrimeExponent using (pv; pv-1; pv-mul)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Level using (0ℓ)

open OrderedAbGroup G
open Laws G
open import Algebra.Properties.Group (AbelianGroup.group (OrderedAbGroup.abGroup G)) using (∙-cancelˡ; ∙-cancelʳ)
open import Relation.Binary.Reasoning.Setoid setoid

Vec : Set
Vec = ℕ → Carrier

infix 4 _≐_
_≐_ : Vec → Vec → Set
u ≐ v = ∀ p → u p ≈ v p

infixl 6 _⊕_
_⊕_ : Vec → Vec → Vec
(u ⊕ v) p = u p ∙ v p

𝟎 : Vec
𝟎 _ = ε

⊖_ : Vec → Vec
(⊖ v) p = v p ⁻¹

-- Vec is an abelian group under pointwise operations.
vecGroup : AbelianGroup 0ℓ 0ℓ
vecGroup = record
  { Carrier = Vec ; _≈_ = _≐_ ; _∙_ = _⊕_ ; ε = 𝟎 ; _⁻¹ = ⊖_
  ; isAbelianGroup = record
    { isGroup = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record
            { isEquivalence = record { refl = λ _ → refl ; sym = λ h p → sym (h p) ; trans = λ h k p → trans (h p) (k p) }
            ; ∙-cong = λ h k p → ∙-cong (h p) (k p) }
          ; assoc = λ u v w p → assoc (u p) (v p) (w p) }
        ; identity = (λ v p → identityˡ (v p)) , (λ v p → identityʳ (v p)) }
      ; inverse = (λ v p → inverseˡ (v p)) , (λ v p → inverseʳ (v p))
      ; ⁻¹-cong = λ h p → ⁻¹-cong (h p) }
    ; comm = λ u v p → comm (u p) (v p) } }

------------------------------------------------------------------------
-- c·λ(n) and the generators

-- v_p(n)·c
lam : Carrier → ℕ → Vec
lam c n p = pv p n · c

lam-1 : ∀ c → lam c 1 ≐ 𝟎
lam-1 c p = ·-ℕ-cong (pv-1 p) c

-- multiplicativity: c·λ(m·n) = c·λ(m) + c·λ(n) for m, n ≥ 1
lam-mul : ∀ c a b → lam c (suc a ℕ.* suc b) ≐ lam c (suc a) ⊕ lam c (suc b)
lam-mul c a b p = trans (·-ℕ-cong (pv-mul p a b) c) (·-+ (pv p (suc a)) (pv p (suc b)) c)

------------------------------------------------------------------------
-- The cone order

-- g(c,n,m) = c·λ(n) − c·λ(m)
gen : Carrier → ℕ → ℕ → Vec
gen c n m = lam c n ⊕ ⊖ lam c m

Term : Set
Term = Carrier × ℕ × ℕ

Valid : Term → Set
Valid (c , n , m) = P c × 1 ℕ.≤ m × m ℕ.≤ n

sum : List Term → Vec
sum [] = 𝟎
sum ((c , n , m) ∷ r) = gen c n m ⊕ sum r

sum-++ : ∀ a b → sum (a ++ b) ≐ sum a ⊕ sum b
sum-++ [] b p = sym (identityˡ (sum b p))
sum-++ ((c , n , m) ∷ a) b p = trans (∙-cong refl (sum-++ a b p)) (sym (assoc (gen c n m p) (sum a p) (sum b p)))

infix 4 _≤v_
_≤v_ : Vec → Vec → Set
x ≤v y = ∃ λ s → All Valid s × (∀ p → y p ≈ x p ∙ sum s p)

≤v-refl : ∀ {x} → x ≤v x
≤v-refl {x} = [] , [] , λ p → sym (identityʳ (x p))

≤v-trans : ∀ {x y z} → x ≤v y → y ≤v z → x ≤v z
≤v-trans {x} (s , cs , e) (t , ct , f) = s ++ t , ++⁺ cs ct , λ p →
  trans (f p) (trans (∙-cong (e p) refl) (trans (assoc (x p) (sum s p) (sum t p)) (∙-cong refl (sym (sum-++ s t p)))))

≤v-translate : ∀ {x y} z → x ≤v y → x ⊕ z ≤v y ⊕ z
≤v-translate {x} z (s , cs , e) = s , cs , λ p → trans (∙-cong (e p) refl) (swap3 (x p) (sum s p) (z p))

≤v-cancel : ∀ {x y} z → x ⊕ z ≤v y ⊕ z → x ≤v y
≤v-cancel {x} {y} z (s , cs , e) = s , cs , λ p → ∙-cancelʳ (z p) (y p) (x p ∙ sum s p) (trans (e p) (swap3 (x p) (z p) (sum s p)))

-- the order contains the equality ≐
≤v-≐ : ∀ {x y} → x ≐ y → x ≤v y
≤v-≐ {x} h = [] , [] , λ p → trans (sym (h p)) (sym (identityʳ (x p)))
