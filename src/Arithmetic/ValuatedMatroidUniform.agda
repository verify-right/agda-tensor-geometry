{-# OPTIONS --safe --without-K #-}
-- The uniform matroid U_{1,n} with the zero valuation.
--
-- The bases are the singletons {a}, represented pointwise as `ind a`. Every simultaneous exchange
-- of {i} ∈ B₁ and {b} = B₂ with i ∉ B₂ gives {b} and {i}. This is the smallest instance of
-- `Arithmetic.ValuatedMatroidLocal.Exchange`; with modular weights (`Arithmetic.ValuatedMatroidWeights.weighted`)
-- the objective is the weight of the selected element.
module Arithmetic.ValuatedMatroidUniform where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FP
open import Data.Bool.Base using (Bool; true; false)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; Dec; ¬_)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.ValuatedMatroidLocal

module _ {n : ℕ} where

  ind : Fin n → Subset n
  ind a k = does (k FP.≟ a)

  ind-true : ∀ {k a} → ind a k ≡ true → k ≡ a
  ind-true {k} {a} = go (k FP.≟ a)
    where
    go : (d : Dec (k ≡ a)) → does d ≡ true → k ≡ a
    go (yes p) _ = p
    go (no _) ()

  ind-self : ∀ a → ind a a ≡ true
  ind-self a = go (a FP.≟ a)
    where
    go : (d : Dec (a ≡ a)) → does d ≡ true
    go (yes _) = refl
    go (no ¬p) = ⊥-elim (¬p refl)

  ind-other : ∀ {k a} → ¬ k ≡ a → ind a k ≡ false
  ind-other {k} {a} ¬p = go (k FP.≟ a)
    where
    go : (d : Dec (k ≡ a)) → does d ≡ false
    go (yes p) = ⊥-elim (¬p p)
    go (no _) = refl

  Singleton : Subset n → Set
  Singleton B = Σ (Fin n) λ a → ∀ k → B k ≡ ind a k

  swap-ind : ∀ {B : Subset n} a b → (∀ k → B k ≡ ind a k) → ¬ a ≡ b → ∀ k → swap B a b k ≡ ind b k
  swap-ind {B} a b h a≢b k with swap-cases B a b k
  ... | inj₁ (k≡a , e) = trans e (sym (ind-other (λ k≡b → a≢b (trans (sym k≡a) k≡b))))
  ... | inj₂ (inj₁ ((_ , k≡b) , e)) = trans e (sym (subst (λ x → ind b x ≡ true) (sym k≡b) (ind-self b)))
  ... | inj₂ (inj₂ ((k≢a , k≢b) , e)) = trans e (trans (h k) (trans (ind-other k≢a) (sym (ind-other k≢b))))

  -- Exchange axiom for the zero valuation on singletons.
  uniform : Exchange Singleton (λ _ → ℤ.+ 0)
  uniform = record { ext = λ _ → refl ; exchange = ex }
    where
    ex : ∀ {B₁ B₂} → Singleton B₁ → Singleton B₂ → ∀ i → B₁ i ≡ true → B₂ i ≡ false →
      Σ (Fin n) λ j → B₂ j ≡ true × B₁ j ≡ false × Singleton (swap B₁ i j) × Singleton (swap B₂ j i) ×
        (ℤ.+ 0 ℤ.+ ℤ.+ 0) ℤ.≤ (ℤ.+ 0 ℤ.+ ℤ.+ 0)
    ex {B₁} {B₂} (a , h₁) (b , h₂) i Bi Ci = go (ind-true (trans (sym (h₁ i)) Bi))
      where
      go : i ≡ a → _
      go refl = b , trans (h₂ b) (ind-self b) , trans (h₁ b) (ind-other b≢i) ,
        (b , swap-ind i b h₁ (λ i≡b → b≢i (sym i≡b))) ,
        (i , swap-ind b i h₂ b≢i) , ZP.≤-refl
        where
        b≢i : ¬ b ≡ i
        b≢i b≡i = t≢f (trans (sym (trans (h₂ b) (ind-self b))) (trans (cong B₂ b≡i) Ci))
