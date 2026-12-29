{-# OPTIONS --safe --without-K #-}
-- Decidable existence over the finite function type Fin k → Fin m.
--
-- If P is decidable and invariant under pointwise equality of functions, then
-- ∃ f : Fin k → Fin m. P f is decidable (`fun-any?`). Proof: induction on k; a function on
-- Fin (suc k) is a head value and a tail function, and `Data.Fin.Properties.any?` searches the head.
module Arithmetic.FiniteFunctionSearch where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (any?)
open import Data.Product.Base using (_,_; ∃)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

cons : ∀ {k} {X : Set} → X → (Fin k → X) → Fin (suc k) → X
cons x g fz = x
cons x g (fs i) = g i

fun-any? : ∀ {k m} (P : (Fin k → Fin m) → Set) → (∀ f → Dec (P f)) →
  (∀ f g → (∀ i → f i ≡ g i) → P f → P g) → Dec (∃ P)
fun-any? {zero} P dec ext with dec (λ ())
... | yes p = yes ((λ ()) , p)
... | no ¬p = no (λ { (f , p) → ¬p (ext f (λ ()) (λ ()) p) })
fun-any? {suc k} {m} P dec ext = go (any? (λ x → fun-any? (λ g → P (cons x g)) (λ g → dec (cons x g))
    (λ g h e → ext (cons x g) (cons x h) (pt e))))
  where
    pt : ∀ {x} {g h : Fin k → Fin m} → (∀ i → g i ≡ h i) → ∀ i → cons x g i ≡ cons x h i
    pt e fz = refl
    pt e (fs i) = e i
    go : Dec (∃ λ x → ∃ λ g → P (cons x g)) → Dec (∃ P)
    go (yes (x , g , p)) = yes (cons x g , p)
    go (no ¬e) = no (λ { (f , p) → ¬e (f fz , (λ i → f (fs i)) , ext f _ (λ { fz → refl ; (fs i) → refl }) p) })
