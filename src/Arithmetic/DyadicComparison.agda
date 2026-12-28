{-# OPTIONS --safe --without-K #-}
-- OpenAI, Arithmetic tensor geometry, Definition 5.1.
-- Positive rational copy exponent (p + 1)/(q + 1), accuracy rate c + 1.
module Arithmetic.DyadicComparison where

open import Data.Nat.Base using (ℕ; suc; _≤_; _^_; _*_)
import Data.Nat.Properties as N
open import Data.List.Base using (map; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Rational.Base as ℚ
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; trans; cong)
open import Arithmetic.HeightBoundedRestrictionEntry using (CS)
open import Arithmetic.HeightBoundedRestriction using (HtRestricts)
open import Arithmetic.DyadicRestriction
open import Arithmetic.DyadicEntryHeight using (EntryDyadic)
open import Tensor.Finite CS
open import Tensor.Legwise using (module Ops)
open Ops CS using (power)

private variable
  ds es : Shape

record Level (h p q e : ℕ) (X : Tensor ds) (Y : Tensor es) : Set where
  constructor level
  field
    count : ℕ
    cap : count ^ suc q ≤ 2 ^ p
    image high low : Tensor ds
    maps : HtRestricts h (copies count Y) image
    large : ∀ i → Div2 e (high i)
    small : ∀ i → Small e (low i)
    split : ∀ i → X i ≡ image i ℚ.+ (high i ℚ.+ low i)

Tests : Tensor ds → Tensor es → Set
Tests X Y = ∀ p q c → Σ ℕ λ K → Σ ℕ λ N → ∀ n → N ≤ n →
  Level (K * n) (suc p * n) q (suc c * n) (power X n) (power Y n)

Definition51 : Tensor ds → Tensor es → Set
Definition51 {ds} {es} X Y =
  TwoPoints ds × length ds ≡ length es × EntryDyadic X × EntryDyadic Y × Tests X Y

from-level : ∀ {h q c n} {X Y : Tensor ds} →
  Level h (1 * n) q (c * n) (power X n) (power Y n) → Approx h q c n X Y
from-level {q = q} {n = n} (level m b P G L r g l s) = record
  { m = m ; m-bound = subst (λ u → m ^ suc q ≤ 2 ^ u) (N.*-identityˡ n) b
  ; Pₙ = P ; Gₙ = G ; Lₙ = L ; restr = r ; high = g ; low = l ; split = s }

tests→comparison : ∀ {X Y : Tensor ds} → Tests X Y → X ⪯M Y
tests→comparison {X = X} {Y} t =
  (λ q c n → proj₁ (t 0 q c) * n) ,
  (λ q c → proj₁ (t 0 q c) , λ _ → N.≤-refl) ,
  λ q c → proj₁ (proj₂ (t 0 q c)) , λ n le →
    from-level {X = X} {Y} (proj₂ (proj₂ (t 0 q c)) n le)

comparison→tests : ∀ {X Y : Tensor ds} → X ⪯M Y → Tests X Y
comparison→tests (B , lin , hyp) =
  λ p q c → proj₁ (lin q c) , proj₁ (hyp q c) , λ n le →
    let open Approx (proj₂ (hyp q c) n le)
    in level m (N.≤-trans m-bound (N.^-monoʳ-≤ 2 (N.m≤m+n n (p * n))))
         Pₙ Gₙ Lₙ (HtRestricts-mono (proj₂ (lin q c) n) restr) high low split

paper→comparison : ∀ {X Y : Tensor ds} → Definition51 X Y → X ⪯M Y
paper→comparison (_ , _ , _ , _ , t) = tests→comparison t

comparison→paper : ∀ {X Y : Tensor ds} → TwoPoints ds → EntryDyadic X → EntryDyadic Y →
  X ⪯M Y → Definition51 X Y
comparison→paper pts dx dy r = pts , refl , dx , dy , comparison→tests r
