{-# OPTIONS --safe --without-K #-}
-- Graded vanishing for arrangements whose subgroups are given by codes (e.g. constraint matrices).
--
-- `Coded`: a type of codes with interpretation ⟦_⟧ as subgroups, a meet _⊓_ interpreted as intersection,
-- a length, len a = 0 ⇒ ⟦a⟧ = 0, and for all a, b: ⟦a⟧ ⊆ ⟦b⟧ or len (a ⊓ b) < len a.
-- `vanishing`: the arrangement (⟦X⟧; ⟦Aᵢ⟧) has no homology in degrees ≥ max(1, len X).
-- Same induction as `Algebra.GradedVanishing.vanishing`, with intersections computed on codes and transported
-- along membership equivalence (`Acyc≥-resp`). Instance over finite fields: `Algebra.SubspaceVanishing`.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.CodedVanishing {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.DeletionComplex G
open import Algebra.DistributiveAcyclic G using (_∩_)
open import Algebra.ConeTransfer G using (Chain-in)
open import Algebra.GradedVanishing G using (Acyc≥; mono≥; zero≥; top≥; cone≥)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using ([])
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using (Level) renaming (_⊔_ to _⊔ˡ_)
import Relation.Binary.PropositionalEquality as P

module _ {p : Level} where
  -- Acyclicity depends only on membership.
  Acyc≥-resp : ∀ {n} {X X′ : Subgroup p} {As As′ : Fin n → Subgroup p} {L} →
    (∀ {x} → member X x → member X′ x) → (∀ {x} → member X′ x → member X x) →
    (∀ i {x} → member (As i) x → member (As′ i) x) → (∀ i {x} → member (As′ i) x → member (As i) x) →
    Acyc≥ X As L → Acyc≥ X′ As′ L
  Acyc≥-resp X→ X← A→ A← ac f m c s =
    let r = ac f (λ U → X← (proj₁ (m U)) , λ i e → A← i (proj₂ (m U) i e)) c s in
    proj₁ r , (λ U → X→ (proj₁ (proj₁ (proj₂ r) U)) , λ i e → A→ i (proj₂ (proj₁ (proj₂ r) U) i e)) , proj₂ (proj₂ r)

  record Coded : Set (c ⊔ˡ ℓ ⊔ˡ Level.suc p) where
    field
      Code : Set p
      ⟦_⟧ : Code → Subgroup p
      _⊓_ : Code → Code → Code
      ⊓→ : ∀ a b {x} → member ⟦ a ⊓ b ⟧ x → member ⟦ a ⟧ x × member ⟦ b ⟧ x
      ⊓← : ∀ a b {x} → member ⟦ a ⟧ x → member ⟦ b ⟧ x → member ⟦ a ⊓ b ⟧ x
      len : Code → ℕ
      len-zero : ∀ a → len a P.≡ 0 → ∀ {x} → member ⟦ a ⟧ x → x ≈ ε
      split : ∀ a b → (∀ {x} → member ⟦ a ⟧ x → member ⟦ b ⟧ x) ⊎ (suc (len (a ⊓ b)) ≤ len a)

  private
    arith : ∀ k x → suc (suc k) ≤ x → suc k ≤ ℕ.pred (1 ℕ.⊔ x)
    arith k (suc (suc x)) (s≤s (s≤s le)) = s≤s le

    sp : ∀ x → 1 ℕ.⊔ x P.≡ suc (ℕ.pred (1 ℕ.⊔ x))
    sp zero = P.refl
    sp (suc x) = P.refl

  module _ (C : Coded) where
    open Coded C

    bound : Code → ℕ
    bound a = 1 ℕ.⊔ len a

    vanishing : ∀ {n} (X : Code) (As : Fin n → Code) → Acyc≥ ⟦ X ⟧ (λ i → ⟦ As i ⟧) (bound X)
    vanishing {zero} X As f m c s = (λ _ → ε) , (λ U → ε-closed ⟦ X ⟧ , λ ()) , (λ _ _ → refl) ,
      λ { [] → sym (s [] (NP.m≤m⊔n 1 (len X))) }
    vanishing {suc n} X As with split X (As zero)
    ... | inj₁ X⊆A₀ = top≥ ⟦ X ⟧ (λ i → ⟦ As i ⟧) X⊆A₀ (bound X)
    ... | inj₂ lt = P.subst (Acyc≥ ⟦ X ⟧ (λ i → ⟦ As i ⟧)) (P.sym (sp (len X))) (cone≥ ⟦ X ⟧ (λ i → ⟦ As i ⟧) del res)
      where
      L′ = ℕ.pred (bound X)
      del : Acyc≥ ⟦ X ⟧ (λ i → ⟦ As (suc i) ⟧) (suc L′)
      del = P.subst (Acyc≥ ⟦ X ⟧ (λ i → ⟦ As (suc i) ⟧)) (sp (len X)) (vanishing X (λ i → As (suc i)))
      X′ = X ⊓ As zero
      Res : Fin n → Code
      Res i = As zero ⊓ As (suc i)
      transport : ∀ {L} → Acyc≥ ⟦ X′ ⟧ (λ i → ⟦ Res i ⟧) L → Acyc≥ (⟦ X ⟧ ∩ ⟦ As zero ⟧) (λ i → ⟦ As zero ⟧ ∩ ⟦ As (suc i) ⟧) L
      transport = Acyc≥-resp {X = ⟦ X′ ⟧} {X′ = ⟦ X ⟧ ∩ ⟦ As zero ⟧} {As = λ i → ⟦ Res i ⟧} {As′ = λ i → ⟦ As zero ⟧ ∩ ⟦ As (suc i) ⟧} (⊓→ X (As zero)) (λ (a , b) → ⊓← X (As zero) a b)
                             (λ i → ⊓→ (As zero) (As (suc i))) (λ i (a , b) → ⊓← (As zero) (As (suc i)) a b)
      res : Acyc≥ (⟦ X ⟧ ∩ ⟦ As zero ⟧) (λ i → ⟦ As zero ⟧ ∩ ⟦ As (suc i) ⟧) L′
      res with len X′ in eq
      ... | zero = transport (zero≥ ⟦ X′ ⟧ (λ i → ⟦ Res i ⟧) (len-zero X′ eq) L′)
      ... | suc k = transport (mono≥ {X = ⟦ X′ ⟧} {As = λ i → ⟦ Res i ⟧}
                      (P.subst (λ t → 1 ℕ.⊔ t ≤ L′) (P.sym eq) (arith k (len X) lt)) (vanishing X′ Res))
