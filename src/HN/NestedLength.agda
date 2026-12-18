{-# OPTIONS --safe --without-K #-}
-- Nested lattices L ⊆ L′ and the length defect Δ(S) = length((L′∩S)/(L∩S)).
--
-- In a modular lattice with ℕ-valuation val (length), for L ≤ L′ put
--     Δ(S) = val (L′ ∧ S) − val (L ∧ S).
-- (`Δ` is a true difference since L ∧ S ≤ L′ ∧ S.) Results:
--   `Δ-mono`     S ≤ T ⇒ Δ(S) ≤ Δ(T)    (modular law for X = L′∧S, Y = L∧T; X∧Y = L∧S);
--   `Δ-nonneg`   0 ≤ Δ(S);
--   `Δ-bound`    Δ(S) ≤ val L′ − val L = length(L′/L).
--   `Δ-lip`      S ≤ T ⇒ Δ(T) − Δ(S) ≤ val T − val S: Δ has rank budget 1 (hence the weighted defect
--                w·Δ has budget w, `HN.LengthBudget`), and 0 ≤ Δ(T) − Δ(S) by `Δ-mono`;
--   `Δ-bot`      for val L = 0 (L = ⊥), Δ(S) = val(L′∧S): the weighted terms w·val(x∧Q) of `HN.LengthBudget`.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.NestedLength {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_≤_ to _≤ₙ_; _+_ to _+ₙ_; _∸_ to _∸ₙ_)
open import Data.Nat.Properties as ℕP using (≤-antisym)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Base
open import Data.Integer.Properties as ℤP using (≤-trans; ≤-reflexive; +-mono-≤)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation; Strict; val-cong)
open import HN.PerturbationBound L using (module Pairs; mono-left)

module Nested (V : Valuation) (Lo Lp : A) (Lo≤Lp : Lo ≤ Lp) where
  open Valuation V

  Δ : A → ℤ
  Δ S = + val (Lp ∧ S) - + val (Lo ∧ S)

  -- rank form of monotonicity: val(L′∧S) + val(L∧T) ≤ val(L′∧T) + val(L∧S) for S ≤ T
  mono-nat : ∀ {S T} → S ≤ T → val (Lp ∧ S) +ₙ val (Lo ∧ T) ≤ₙ val (Lp ∧ T) +ₙ val (Lo ∧ S)
  mono-nat {S} {T} S≤T = ℕP.≤-trans (ℕP.≤-reflexive eq) (ℕP.+-monoˡ-≤ (val (Lo ∧ S)) (val-mono j≤))
    where
    X Y : A
    X = Lp ∧ S
    Y = Lo ∧ T
    m≈ : val (X ∧ Y) ≡ val (Lo ∧ S)
    m≈ = ≤-antisym
      (val-mono (∧-greatest (trans (x∧y≤y X Y) (x∧y≤x Lo T)) (trans (x∧y≤x X Y) (x∧y≤y Lp S))))
      (val-mono (∧-greatest (∧-greatest (trans (x∧y≤x Lo S) Lo≤Lp) (x∧y≤y Lo S)) (∧-greatest (x∧y≤x Lo S) (trans (x∧y≤y Lo S) S≤T))))
    eq : val X +ₙ val Y ≡ val (X ∨ Y) +ₙ val (Lo ∧ S)
    eq = PE.sym (PE.trans (PE.cong (λ t → val (X ∨ Y) +ₙ t) (PE.sym m≈)) (modular X Y))
    j≤ : (X ∨ Y) ≤ (Lp ∧ T)
    j≤ = ∨-least (∧-greatest (x∧y≤x Lp S) (trans (x∧y≤y Lp S) S≤T)) (∧-greatest (trans (x∧y≤x Lo T) Lo≤Lp) (x∧y≤y Lo T))

  Δ-mono : ∀ {S T} → S ≤ T → Δ S ≤ᶻ Δ T
  Δ-mono {S} {T} S≤T = ℤP.0≤i-j⇒j≤i (PE.subst (0ℤ ≤ᶻ_) (arith (+ val (Lp ∧ S)) (+ val (Lo ∧ T)) (+ val (Lp ∧ T)) (+ val (Lo ∧ S)))
    (ℤP.i≤j⇒0≤j-i (PE.subst₂ _≤ᶻ_ (ℤP.pos-+ (val (Lp ∧ S)) (val (Lo ∧ T))) (ℤP.pos-+ (val (Lp ∧ T)) (val (Lo ∧ S))) (Data.Integer.Base.+≤+ (mono-nat S≤T)))))
    where arith : ∀ a b c d → (c + d) - (a + b) ≡ (c - b) - (a - d)
          arith = solve-∀

  Δ-nonneg : ∀ S → 0ℤ ≤ᶻ Δ S
  Δ-nonneg S = ℤP.i≤j⇒0≤j-i (Data.Integer.Base.+≤+ (val-mono (∧-greatest (trans (x∧y≤x Lo S) Lo≤Lp) (x∧y≤y Lo S))))

  Δ-join : ∀ S → Δ (S ∨ Lp) ≡ + val Lp - + val Lo
  Δ-join S = PE.cong₂ (λ u v → + u - + v)
    (val-cong V (antisym (x∧y≤x Lp (S ∨ Lp)) (∧-greatest refl (y≤x∨y S Lp))))
    (val-cong V (antisym (x∧y≤x Lo (S ∨ Lp)) (∧-greatest refl (trans Lo≤Lp (y≤x∨y S Lp)))))

  Δ-bound : ∀ S → Δ S ≤ᶻ + val Lp - + val Lo
  Δ-bound S = PE.subst (Δ S ≤ᶻ_) (Δ-join S) (Δ-mono (x≤x∨y S Lp))

  -- val(L′∧T) + val S ≤ val(L′∧S) + val T for S ≤ T  (modular law for X = L′∧T, Y = S)
  lip-nat : ∀ {S T} → S ≤ T → val (Lp ∧ T) +ₙ val S ≤ₙ val (Lp ∧ S) +ₙ val T
  lip-nat {S} {T} S≤T = ℕP.≤-trans (ℕP.≤-reflexive eq) (ℕP.≤-trans (ℕP.+-monoˡ-≤ (val (Lp ∧ S)) (val-mono j≤)) (ℕP.≤-reflexive (ℕP.+-comm (val T) (val (Lp ∧ S)))))
    where
    X = Lp ∧ T
    m≈ : val (X ∧ S) ≡ val (Lp ∧ S)
    m≈ = val-cong V (antisym (∧-greatest (trans (x∧y≤x X S) (x∧y≤x Lp T)) (x∧y≤y X S))
                             (∧-greatest (∧-greatest (x∧y≤x Lp S) (trans (x∧y≤y Lp S) S≤T)) (x∧y≤y Lp S)))
    eq : val X +ₙ val S ≡ val (X ∨ S) +ₙ val (Lp ∧ S)
    eq = PE.sym (PE.trans (PE.cong (λ t → val (X ∨ S) +ₙ t) (PE.sym m≈)) (modular X S))
    j≤ : (X ∨ S) ≤ T
    j≤ = ∨-least (x∧y≤y Lp T) S≤T

  Δ-lip : ∀ {S T} → S ≤ T → Δ T - Δ S ≤ᶻ + val T - + val S
  Δ-lip {S} {T} S≤T = ℤP.0≤i-j⇒j≤i (PE.subst (0ℤ ≤ᶻ_) (arith aS vT bT aT vS bS) (ℤP.i≤j⇒0≤j-i sum))
    where
    aS aT bS bT vS vT : ℤ
    aS = + val (Lp ∧ S)
    aT = + val (Lp ∧ T)
    bS = + val (Lo ∧ S)
    bT = + val (Lo ∧ T)
    vS = + val S
    vT = + val T
    arith : ∀ aS vT bT aT vS bS → (aS + vT + bT) - (aT + vS + bS) ≡ (vT - vS) - ((aT - bT) - (aS - bS))
    arith = solve-∀
    h₁ : aT + vS ≤ᶻ aS + vT
    h₁ = PE.subst₂ _≤ᶻ_ (ℤP.pos-+ (val (Lp ∧ T)) (val S)) (ℤP.pos-+ (val (Lp ∧ S)) (val T)) (Data.Integer.Base.+≤+ (lip-nat S≤T))
    h₂ : bS ≤ᶻ bT
    h₂ = Data.Integer.Base.+≤+ (val-mono (∧-greatest (x∧y≤x Lo S) (trans (x∧y≤y Lo S) S≤T)))
    sum : (aT + vS) + bS ≤ᶻ (aS + vT) + bT
    sum = ℤP.+-mono-≤ h₁ h₂

  Δ-bot : val Lo ≡ 0 → ∀ S → Δ S ≡ + val (Lp ∧ S)
  Δ-bot v0 S = PE.trans (PE.cong (λ t → + val (Lp ∧ S) - + t) z) (r (+ val (Lp ∧ S)))
    where
    z : val (Lo ∧ S) ≡ 0
    z = ℕP.n≤0⇒n≡0 (ℕP.≤-trans (val-mono (x∧y≤x Lo S)) (ℕP.≤-reflexive v0))
    r : ∀ x → x - + 0 ≡ x
    r = solve-∀
