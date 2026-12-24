{-# OPTIONS --safe --without-K #-}
-- Affine maps x ↦ a * x + b over a semiring form a monoid under composition, and Horner's rule is a foldMap into it.
--
-- A pair (a , b) stands for the map (`apply`). Applying (c , d) first and (a , b) second gives (a * c , a * d + b)
-- (`_∘ₐ_`, `apply-∘`). It is the composition of `Algebra.AffineComposition` in the opposite order. A semiring has the
-- units and the law a * 0 = 0 that are missing there, so this is a monoid (`monoid`).
--
-- Horner's rule  h [] = 0,  h (c ∷ cs) = c + y * h cs  is not a foldMap by itself. Together with the power y ^ n it is
-- the foldMap of c ↦ (y , c) (`horner`). The law for ++ then says how to evaluate a concatenation (`horner-++`):
--     h (cs ++ ds) = h cs + y ^ length cs * h ds.
open import Algebra.Bundles using (Semiring; Monoid)
module Algebra.AffineMonoid {c ℓ} (S : Semiring c ℓ) where

open Semiring S
open import Algebra.FoldMapVec using (IsFoldMapᵛ; rules; module Laws)
open import Algebra.Properties.Semiring.Exp S using (_^_)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; _++_)

Affine : Set c
Affine = Carrier × Carrier

apply : Affine → Carrier → Carrier
apply (a , b) x = a * x + b

infixr 9 _∘ₐ_
_∘ₐ_ : Affine → Affine → Affine
(a , b) ∘ₐ (a′ , b′) = a * a′ , a * b′ + b

infix 4 _≈ₐ_
_≈ₐ_ : Affine → Affine → Set ℓ
(a , b) ≈ₐ (a′ , b′) = a ≈ a′ × b ≈ b′

private
  expand : ∀ a b c d e → a * (c * e + d) + b ≈ (a * c) * e + (a * d + b)
  expand a b c d e = trans (+-congʳ (trans (distribˡ a (c * e) d) (+-congʳ (sym (*-assoc a c e))))) (+-assoc _ _ _)

apply-∘ : ∀ f g x → apply (f ∘ₐ g) x ≈ apply f (apply g x)
apply-∘ (a , b) (c , d) x = sym (expand a b c d x)

monoid : Monoid c ℓ
monoid = record { Carrier = Affine ; _≈_ = _≈ₐ_ ; _∙_ = _∘ₐ_ ; ε = 1# , 0# ; isMonoid = record
  { isSemigroup = record
    { isMagma = record
      { isEquivalence = record { refl = refl , refl ; sym = λ (p , q) → sym p , sym q ; trans = λ (p , q) (p′ , q′) → trans p p′ , trans q q′ }
      ; ∙-cong = λ (p , q) (p′ , q′) → *-cong p p′ , +-cong (*-cong p q′) q }
    ; assoc = λ (a , b) (c , d) (e , f) → *-assoc a c e , sym (expand a b c d f) }
  ; identity = (λ (a , b) → *-identityˡ a , trans (+-identityʳ _) (*-identityˡ b))
             , (λ (a , b) → *-identityʳ a , trans (+-congʳ (zeroʳ a)) (+-identityˡ b)) } }

module _ {y} {h : ∀ {n} → Vec Carrier n → Carrier} (at-[] : h [] ≈ 0#)
  (at-∷ : ∀ c {n} (cs : Vec Carrier n) → h (c ∷ cs) ≈ c + y * h cs) where

  horner : IsFoldMapᵛ monoid (λ c → y , c) (λ {n} cs → y ^ n , h cs)
  horner = rules (refl , at-[]) (λ c cs → refl , trans (at-∷ c cs) (+-comm c _))

  horner-++ : ∀ {m n} (cs : Vec Carrier m) (ds : Vec Carrier n) → h (cs ++ ds) ≈ h cs + y ^ m * h ds
  horner-++ cs ds = trans (proj₂ (Laws.++-homo monoid {h = λ {n} cs → y ^ n , h cs} horner cs ds)) (+-comm _ _)
