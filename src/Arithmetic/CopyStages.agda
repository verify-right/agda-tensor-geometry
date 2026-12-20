{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Lemma A.3, steps 1–3.
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
open import Data.Nat.Base as Nat using (ℕ; suc; zero; s≤s)
module Arithmetic.CopyStages (n l : ℕ) where

open import Arithmetic.CopyWeights n
open import Arithmetic.CopyBounds n
open import Data.Integer.Base using (ℤ; +_; -_; _+_; _-_; +≤+)
import Data.Integer.Properties as Z
open import Data.Fin.Base using (Fin; toℕ; fromℕ<; remQuot)
import Data.Fin.Properties as F
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; subst; trans; sym)
open import Data.Rational.Base using (ℚ; 0ℚ)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
private
  S = CommutativeRing.commutativeSemiring Q.+-*-commutativeRing
open import Tensor.Finite S using (Tensor; Index)
open import Arithmetic.LevelRestriction Q.+-*-commutativeRing using (keep; level; total; Bounded)

private
  in-range : ∀ {d z} → Range d z → Σ (Fin (suc d)) (λ r → z ≡ + toℕ r)
  in-range (_ , +≤+ le) = fromℕ< (s≤s le) , cong +_ (sym (F.toℕ-fromℕ< (s≤s le)))

  survives : ∀ N z (t : ℚ) → keep N z t ≢ 0ℚ → (z ≡ N) × (t ≢ 0ℚ)
  survives N z t ne with N Z.≟ z
  ... | yes e = sym e , ne
  ... | no _ = ⊥-elim (ne refl)

  hit : ∀ {N z} → z ≡ N → ∀ t → keep N z t ≡ t
  hit {N} refl t with N Z.≟ N
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  cancel : ∀ b t → b + t ≡ b → t ≡ + 0
  cancel b t eq = trans (sym (Z.+-identityˡ t))
    (trans (cong (_+ t) (sym (Z.+-inverseˡ b)))
      (trans (Z.+-assoc (- b) b t) (trans (cong (λ u → - b + u) eq) (Z.+-inverseˡ b))))

  diagonal : ∀ m z x → Same m v z x →
    (balance m z x ≡ + 0) × (spread m z x ≡ + 0)
  diagonal zero z tt tt = refl , refl
  diagonal (suc m) z (a , x) (e , es) =
    cong₂ _+_ (Z.i≡j⇒i-j≡0 e) (proj₁ ih) ,
    cong₂ _+_ (cong square (Z.i≡j⇒i-j≡0 e)) (proj₂ ih)
    where ih = diagonal m z x es

module Steps (T : Tensor (active l))
  (common : ∀ g a x → T (g , a , x) ≢ 0ℚ → Same l h (h a) x) where

  T₁ T₂ T₃ : Tensor (active l)
  T₁ = level (first l) (+ centre l) T
  T₂ = level (second l) (+ 0) T₁
  T₃ = level (third l) (+ 0) T₂

  private
    one = λ i → survives (+ centre l) (total (first l) i) (T i)
    two = λ i → survives (+ 0) (total (second l) i) (T₁ i)
    three = λ i → survives (+ 0) (total (third l) i) (T₂ i)

    balanced : ∀ g a x → T₁ (g , a , x) ≢ 0ℚ → letter g - h a ≡ balance l (v a) x
    balanced g a x ne = Z.i-j≡0⇒i≡j (letter g - h a) (balance l (v a) x)
      (cancel (+ centre l) ((letter g - h a) - balance l (v a) x)
        (trans (sym (first-law l g a x)) (proj₁ (one (g , a , x) ne))))

    sq : ∀ g a x → T₁ (g , a , x) ≢ 0ℚ →
      total (second l) (g , a , x) ≡ square (letter g - h a)
    sq g a x ne = second-law l g a x (common g a x (proj₂ (one (g , a , x) ne)))
      (balanced g a x ne)

    diff : ∀ g a x → T₂ (g , a , x) ≢ 0ℚ → letter g - h a ≡ + 0
    diff g a x ne = square-zero (letter g - h a)
      (trans (sym (sq g a x (proj₂ r))) (proj₁ r))
      where r = two (g , a , x) ne

    var : ∀ g a x → T₂ (g , a , x) ≢ 0ℚ →
      total (third l) (g , a , x) ≡ spread l (v a) x
    var g a x ne = third-law l g a x
      (trans (sym (balanced g a x (proj₂ (two (g , a , x) ne)))) (diff g a x ne))

  bound₁ : Bounded (suc (width l)) (first l) T
  bound₁ (g , a , x) = inj₂ (in-range (first-bound l g a x))

  bound₂ : Bounded (suc cap) (second l) T₁
  bound₂ (g , a , x) with T₁ (g , a , x) Q.≟ 0ℚ
  ... | yes e = inj₁ e
  ... | no ne = inj₂ (in-range (subst (Range cap) (sym (sq g a x ne))
    (square-bound g (proj₁ (remQuot {q} q a)))))

  bound₃ : Bounded (suc (l Nat.* cap)) (third l) T₂
  bound₃ (g , a , x) with T₂ (g , a , x) Q.≟ 0ℚ
  ... | yes e = inj₁ e
  ... | no ne = inj₂ (in-range (subst (Range (l Nat.* cap)) (sym (var g a x ne))
    (spread-bound l (proj₂ (remQuot {q} q a)) x)))

  forces : ∀ g a x → T₃ (g , a , x) ≢ 0ℚ →
    (T (g , a , x) ≢ 0ℚ) × (letter g ≡ h a) × Same l v (v a) x
  forces g a x ne = proj₂ (one i (proj₂ (two i nz))) ,
    Z.i-j≡0⇒i≡j (letter g) (h a) (diff g a x nz) ,
    spread-zero l (proj₂ (remQuot {q} q a)) x
      (trans (sym (var g a x nz)) (proj₁ (three i ne)))
    where
    i = g , a , x
    nz = proj₂ (three i ne)

  agrees : ∀ g a x → Same l h (h a) x → letter g ≡ h a → Same l v (v a) x →
    T₃ (g , a , x) ≡ T (g , a , x)
  agrees g a x hs e vs = trans (hit e₃ (T₂ i)) (trans (hit e₂ (T₁ i)) (hit e₁ (T i)))
    where
    i = g , a , x
    d = diagonal l (v a) x vs
    u = Z.i≡j⇒i-j≡0 e
    b = trans u (sym (proj₁ d))
    e₁ = trans (first-law l g a x)
      (trans (cong (λ t → + centre l + t) (Z.i≡j⇒i-j≡0 b)) (Z.+-identityʳ (+ centre l)))
    e₂ = trans (second-law l g a x hs b) (cong square u)
    e₃ = trans (third-law l g a x (proj₁ d)) (proj₂ d)
