{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem 3.5(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
-- Double the capacity only when the current bound is exhausted.
-- Consequently n+1 summands cost at most 1+2n copies of a common bound.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.BalancedTensorSum {c e p r o} (K : CommutativeSemiring c e)
  (V : CommutativeSemiring p r)
  (let open CommutativeSemiring V hiding (zero))
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (anti : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x + u) ≤ (y + v)) where
open import Data.Nat.Base as N using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as D
open import Data.Fin.Base as F using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.List.Base using (length; _∷_)
open import Data.Product.Base using (Σ; _,_) renaming (_×_ to _∧_)
open import Data.Sum.Base using (inj₁; inj₂)
import Relation.Binary.PropositionalEquality as E
open import Algebra.Properties.Semiring.Mult semiring using (_×_; ×-homo-+; ×-homo-1)
open import Tensor.Finite K using (Tensor; _≈ᵗ_)
open import Arithmetic.NormalizedPrice K V _≤_ using (Normalized; module Laws)
open import Arithmetic.NormalizedSum K V _≤_ ref chain anti mono using (module Binary)
private module S = CommutativeSemiring K
open import Algebra.Properties.Semiring.Sum S.semiring using (sum)

module Bounds {arity} (P : Normalized arity) (step : Binary.Step P)
  {d ds} (h : length (d ∷ ds) E.≡ arity) (u : Carrier) (pos : 0# ≤ u) where
  open Normalized P
  open Laws P anti
  private
    T = Tensor (d ∷ ds)
    total : ∀ {m} → (Fin m → T) → T
    total A x = sum (λ i → A i x)

    split : ∀ a b (A : Fin (a N.+ b) → T) →
      total A ≈ᵗ λ x → total (λ i → A (i ↑ˡ b)) x S.+ total (λ j → A (a ↑ʳ j)) x
    split zero b A x = S.sym (S.+-identityˡ _)
    split (suc a) b A x = S.trans (S.+-cong S.refl (split a b (λ i → A (F.suc i)) x))
      (S.sym (S.+-assoc _ _ _))

    grow : ∀ {a b} → a N.≤ b → (a × u) ≤ (b × u)
    grow {zero} {zero} _ = ref refl
    grow {zero} {suc b} _ = chain (ref (sym (+-identityˡ 0#))) (mono pos (grow (z≤n {b})))
    grow (s≤s le) = mono (ref refl) (grow le)

    Covers : ℕ → Set _
    Covers k = ∀ m → m N.≤ k → (A : Fin m → T) → (∀ i → price (A i) ≤ u) →
      price (total A) ≤ (k × u)

    one : Covers 1
    one zero _ A ok = chain (ref (price-zero (total A) h (λ _ → S.refl))) (grow (z≤n {1}))
    one 1 _ A ok = chain (ref (congruent {T = total A} {A F.zero} h (λ _ → S.+-identityʳ _)))
      (chain (ok F.zero) (ref (sym (×-homo-1 u))))

    one (suc (suc m)) (s≤s ())
    twice : ∀ k → Covers k → Covers (k N.+ k)
    twice k old m le A ok with D.≤-total m k
    ... | inj₁ small = chain (old m small A ok) (grow (D.m≤m+n k k))
    ... | inj₂ big with D.m≤n⇒∃[o]m+o≡n big
    ...   | b , E.refl = chain (ref (congruent {T = total A} {λ x → L x S.+ R x} h (split k b A)))
      (chain (step h L R (k × u)
        (old k D.≤-refl _ (λ i → ok (i ↑ˡ b)))
        (old b (D.+-cancelˡ-≤ k b k le) _ (λ i → ok (k ↑ʳ i))))
        (ref (sym (×-homo-+ u k k))))
      where
      L = total (λ i → A (i ↑ˡ b))
      R = total (λ i → A (k ↑ʳ i))

    capacity : ∀ n → Σ ℕ λ k → (suc n N.≤ k) ∧ (k N.≤ suc (n N.* 2)) ∧ Covers k
    capacity zero = 1 , D.≤-refl , D.≤-refl , one
    capacity (suc n) with capacity n
    ... | k , lo , hi , proof with D.≤-<-connex (suc (suc n)) k
    ...   | inj₁ fits = k , fits , D.m≤n⇒m≤1+n (D.m≤n⇒m≤1+n hi) , proof
    ...   | inj₂ full = k N.+ k , D.+-mono-≤ lo′ lo ,
      D.≤-trans (D.+-mono-≤ (D.≤-pred full) (D.≤-pred full)) upper , twice k proof
      where
      lo′ : 1 N.≤ k
      lo′ = D.≤-trans (s≤s z≤n) lo
      upper : suc n N.+ suc n N.≤ suc (suc n N.* 2)
      upper = s≤s (D.≤-trans (D.≤-reflexive (D.+-suc n n))
        (s≤s (D.m≤n⇒m≤1+n (D.≤-reflexive (E.sym (E.trans (D.*-comm n 2) (E.cong (n N.+_) (D.+-identityʳ n))))))))

  balanced : ∀ n (A : Fin (suc n) → T) → (∀ i → price (A i) ≤ u) →
    price (total A) ≤ (suc (n N.* 2) × u)
  balanced n A ok with capacity n
  ... | k , lo , hi , proof = chain (proof _ lo A ok) (grow hi)
