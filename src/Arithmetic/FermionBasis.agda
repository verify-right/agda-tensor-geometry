{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionBasis where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; join; splitAt)
open import Data.Fin.Properties using (splitAt-join; join-splitAt)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Probability.FixedWeight public using (choose; choose≡C)

State : ℕ → Set
State = Vec Bool

-- `degree` is ∣_∣ of the standard library: the number of entries `true`.
open import Data.Fin.Subset public using () renaming (∣_∣ to degree)

Basis : ℕ → ℕ → Set
Basis n k = Fin (choose n k)

-- The occupied block precedes the vacant block in Pascal's recurrence.
decode : ∀ {n k} → Basis n k → State n
decode {zero} {zero} _ = []
decode {suc n} {zero} _ = false ∷ decode {n} {0} Data.Fin.Base.zero
decode {suc n} {suc k} i with splitAt (choose n k) i
... | inj₁ j = true ∷ decode {n} {k} j
... | inj₂ j = false ∷ decode {n} {suc k} j

weight : ∀ {n k} (i : Basis n k) → degree (decode {n} {k} i) ≡ k
weight {zero} {zero} _ = refl
weight {suc n} {zero} _ = weight {n} {0} Data.Fin.Base.zero
weight {suc n} {suc k} i with splitAt (choose n k) i
... | inj₁ j = cong suc (weight {n} {k} j)
... | inj₂ j = weight {n} {suc k} j

complete : ∀ {n k} (x : State n) → degree x ≡ k → Σ (Basis n k) (λ i → decode {n} {k} i ≡ x)
complete [] refl = Data.Fin.Base.zero , refl
complete {suc n} {zero} (false ∷ x) e with complete x e
... | Data.Fin.Base.zero , p = Data.Fin.Base.zero , cong (false ∷_) p
complete {suc n} {suc k} (false ∷ x) e with complete x e
... | i , p = join (choose n k) _ (inj₂ i) , trans step (cong (false ∷_) p)
  where
  step : decode {suc n} {suc k} (join (choose n k) _ (inj₂ i)) ≡ false ∷ decode {n} {suc k} i
  step rewrite splitAt-join (choose n k) (choose n (suc k)) (inj₂ i) = refl
complete {suc n} (true ∷ x) refl with complete x refl
... | i , p = join _ _ (inj₁ i) , trans step (cong (true ∷_) p)
  where
  step : decode {suc n} {suc (degree x)} (join _ _ (inj₁ i)) ≡ true ∷ decode {n} {degree x} i
  step rewrite splitAt-join (choose n (degree x)) (choose n (suc (degree x))) (inj₁ i) = refl

unique : ∀ {n k} (i j : Basis n k) → decode {n} {k} i ≡ decode {n} {k} j → i ≡ j
unique {n} {zero} Data.Fin.Base.zero Data.Fin.Base.zero _ = refl
unique {suc n} {suc k} i j with splitAt (choose n k) i | splitAt (choose n k) j
  | join-splitAt (choose n k) (choose n (suc k)) i | join-splitAt (choose n k) (choose n (suc k)) j
... | inj₁ a | inj₁ b | p | q = λ e → trans (sym p) (trans
  (cong (λ t → join _ _ (inj₁ t)) (unique {n} {k} a b (cong Data.Vec.Base.tail e))) q)
... | inj₂ a | inj₂ b | p | q = λ e → trans (sym p) (trans
  (cong (λ t → join _ _ (inj₂ t)) (unique {n} {suc k} a b (cong Data.Vec.Base.tail e))) q)
... | inj₁ a | inj₂ b | p | q = λ ()
... | inj₂ a | inj₁ b | p | q = λ ()
