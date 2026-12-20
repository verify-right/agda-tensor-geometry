{-# OPTIONS --safe --without-K #-}
-- Eto, Lemma A.2(b). Add local weights along each word in a tensor power.
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.LevelPower {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as Nat using (ℕ; zero; suc; _^_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Integer.Base as Z using (ℤ; +_)
import Data.Integer.Properties as IP
open import Algebra.Properties.CommutativeSemigroup IP.+-commutativeSemigroup using (medial)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<; remQuot)
import Data.Fin.Properties as FP
open import Data.List.Base using ([]; _∷_; map)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as E
open import Tensor.Finite commutativeSemiring using (Index; Shape; Tensor; _≈ᵗ_)
open import Tensor.Legwise using (unpair; power-step; module Ops)
open Ops commutativeSemiring using (power)
open import Tensor.Decomposition (CommutativeRing.commutativeSemiring IP.+-*-commutativeRing)
  using ([]; _∷_) renaming (Pure to Weights)
open import Arithmetic.LevelRestriction R using (Bounded; total; keep; level)

private variable ds : Shape

word : ∀ {d} → (Fin d → ℤ) → ∀ k → Fin (d ^ k) → ℤ
word w zero _ = + 0
word {d} w (suc k) i = let x , y = remQuot {d} (d ^ k) i in w x Z.+ word w k y

weights : Weights ds → (k : ℕ) → Weights (map (_^ k) ds)
weights [] k = []
weights (w ∷ W) k = word w k ∷ weights W k

private
  empty : (W : Weights ds) → ∀ x → total (weights W 0) x E.≡ + 0
  empty [] tt = E.refl
  empty (w ∷ W) (_ , x) rewrite empty W x = E.refl

  add : (W : Weights ds) → ∀ k x →
    let a , b = unpair (power-step ds k) x
    in total (weights W (suc k)) x E.≡ total W a Z.+ total (weights W k) b
  add [] k tt = E.refl
  add (_∷_ {d} {ds} w W) k (i , x) rewrite add W k x =
    medial (w (proj₁ ij)) (word w k (proj₂ ij)) (total W (proj₁ p)) (total (weights W k) (proj₂ p))
    where
    ij = remQuot {d} (d ^ k) i
    p = unpair (power-step ds k) x

  positive : ∀ a b t u →
    keep (+ 0) (+ a Z.+ + b) (t * u) ≈ keep (+ 0) (+ a) t * keep (+ 0) (+ b) u
  positive zero zero t u = refl
  positive zero (suc b) t u = sym (zeroʳ t)
  positive (suc a) b t u = sym (zeroˡ _)

  blank : ∀ z t → t ≈ 0# → keep (+ 0) z t ≈ 0#
  blank z t h with (+ 0) IP.≟ z
  ... | yes _ = h
  ... | no _ = refl

bounded-power : ∀ D (W : Weights ds) (T : Tensor ds) → Bounded (suc D) W T →
  ∀ k → Bounded (suc (k Nat.* D)) (weights W k) (power T k)
bounded-power D W T h zero x = inj₂ (Data.Fin.Base.zero , empty W x)
bounded-power {ds} D W T h (suc k) x
  with unpair (power-step ds k) x | add W k x
... | a , b | e with h a | bounded-power D W T h k b
...   | inj₁ p | _ = inj₁ (trans (*-cong p refl) (zeroˡ _))
...   | _ | inj₁ p = inj₁ (trans (*-cong refl p) (zeroʳ _))
...   | inj₂ (i , p) | inj₂ (j , q) = inj₂ (fromℕ< lt , E.trans e
  (E.trans (E.cong₂ Z._+_ p q) (E.sym (E.trans (E.cong +_ (FP.toℕ-fromℕ< lt)) (IP.pos-+ (toℕ i) (toℕ j))))))
  where
  lt = s≤s (N.+-mono-≤ (N.≤-pred (FP.toℕ<n i)) (N.≤-pred (FP.toℕ<n j)))

level-power : ∀ D (W : Weights ds) (T : Tensor ds) → Bounded (suc D) W T →
  ∀ k → level (weights W k) (+ 0) (power T k) ≈ᵗ power (level W (+ 0) T) k
level-power D W T h zero x rewrite empty W x = refl
level-power {ds} D W T h (suc k) x
  with unpair (power-step ds k) x | add W k x
... | a , b | e = trans (reflexive (E.cong (λ z → keep (+ 0) z (T a * power T k b)) e))
  (trans step (*-cong refl (level-power D W T h k b)))
  where
  step : keep (+ 0) (total W a Z.+ total (weights W k) b) (T a * power T k b) ≈
    level W (+ 0) T a * level (weights W k) (+ 0) (power T k) b
  step with h a | bounded-power D W T h k b
  ... | inj₁ p | _ = trans (blank (total W a Z.+ total (weights W k) b) (T a * power T k b) (trans (*-cong p refl) (zeroˡ _)))
    (sym (trans (*-cong (blank (total W a) (T a) p) refl) (zeroˡ _)))
  ... | _ | inj₁ p = trans (blank (total W a Z.+ total (weights W k) b) (T a * power T k b) (trans (*-cong refl p) (zeroʳ _)))
    (sym (trans (*-cong refl (blank (total (weights W k) b) (power T k b) p)) (zeroʳ _)))
  ... | inj₂ (i , p) | inj₂ (j , q) rewrite p | q = positive (toℕ i) (toℕ j) (T a) (power T k b)
