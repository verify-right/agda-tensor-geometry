{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem A.11(b,c).
-- https://hexagonmath.org/pdf/2612.04265v1#page=48
-- Use the same translation on a placement and its collapsed comparison.
-- The one-leg costs stay fixed, even along an arbitrarily long ray.
open import Algebra.Bundles using (CommutativeMonoid)
module Arithmetic.PlanarTranslation {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  (cancel : ∀ x y d → (x ∙ d) ≤ (y ∙ d) → x ≤ y) where

open import Arithmetic.ConvexSplit using (Point; add; diff)
open import Arithmetic.PlacementMotion M _≤_ ref chain mono {P = Point}
open import Arithmetic.DiscreteChord M _≤_ ref chain mono cancel using (module Grid)
open import Arithmetic.LinearOverhead M _≤_ ref chain mono using (Archimedean)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; -_; _+_; _-_)
import Data.Rational.Properties as R
open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Fin.Base as F using (Fin)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Functional using (Vector; tail)
open import Relation.Binary.PropositionalEquality as E using (_≡_; cong; cong₂)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)

private
  undo : ∀ a b → (a + b) - b ≡ a
  undo a b = E.trans (R.+-assoc a b (- b))
    (E.trans (cong (a +_) (R.+-inverseʳ b)) (R.+-identityʳ a))

  same : ∀ a b t → (a + t) - (b + t) ≡ a - b
  same a b t = E.trans (cong ((a + t) +_) (E.trans (R.neg-distrib-+ b t) (R.+-comm (- b) (- t))))
    (E.trans (E.sym (R.+-assoc (a + t) (- t) (- b))) (cong (_- b) (undo a t)))

  balanced : ∀ a b → (a + b) + (a + b) ≡ a + ((a + b) + b)
  balanced a b = E.trans (R.+-assoc a b (a + b)) (cong (a +_) (R.+-comm b (a + b)))

move : ∀ {n} → Vector Point n → Vector Point n → Vector Point n
move x v i = add (x i) (v i)

ray : ∀ {n} → Vector Point n → Vector Point n → ℕ → Vector Point n
ray x v zero = x
ray x v (suc k) = move (ray x v k) v

module Convex {n} (f : Vector Point n → Carrier)
  (mid : ∀ x y z → (∀ i → add (y i) (y i) ≡ add (x i) (z i)) →
    (f y ∙ f y) ≤ (f x ∙ f z)) where

  step : ∀ x v → (f (move x v) ∙ f (move x v)) ≤ (f x ∙ f (move (move x v) v))
  step x v = mid x _ _ proof
    where
    proof : ∀ i → add (move x v i) (move x v i) ≡ add (x i) (move (move x v) v i)
    proof i with x i | v i
    ... | a , b | u , w = cong₂ _,_ (balanced a u) (balanced b w)

  chord : ∀ x v k j → let h = j N.+ k in
    (h × f (ray x v k)) ≤ ((j × f x) ∙ (k × f (ray x v h)))
  chord x v k j = Grid.chord (λ i → f (ray x v i)) k j (λ i _ → step (ray x v i) v)

  module Motion (cost : Fin n → Point → Carrier)
    (ext : ∀ x y → (∀ i → x i ≡ y i) → f x ≈ f y)
    (local : Local f (λ i a b → cost i (diff a b)))
    (collapsed : ∀ p → f (λ _ → p) ≤ ε) where

    private
      d : Cost n
      d i a b = cost i (diff a b)

      shift : ∀ {m} (g : Fin m → Point → Carrier) (x : Vector Point m) p t →
        total (λ i a b → g i (diff a b)) (λ i → add (x i) t) (λ _ → add p t) ≈
        total (λ i a b → g i (diff a b)) x (λ _ → p)
      shift {zero} g x p t = refl
      shift {suc m} g x (b , c′) (t , u) = ∙-cong (reflexive (cong (g F.zero)
        (cong₂ _,_ (same (proj₁ (x F.zero)) b t) (same (proj₂ (x F.zero)) c′ u)))) (shift (λ i → g (F.suc i)) (tail x) (b , c′) (t , u))

    bound : ∀ x p t k → f (ray x (λ _ → t) k) ≤ total d x (λ _ → p)
    bound x p t zero = chain (motion f d ext local x (λ _ → p))
      (chain (mono (ref refl) (collapsed p)) (ref (identityʳ _)))
    bound x p t (suc k) = chain (ref (ext _ _ (next x k)))
      (chain (bound (λ i → add (x i) t) (add p t) t k) (ref (shift cost x p t)))
      where
      next : ∀ y j i → ray y (λ _ → t) (suc j) i ≡ ray (λ h → add (y h) t) (λ _ → t) j i
      next y zero i = E.refl
      next y (suc j) i = cong (λ z → add z t) (next y j i)

    decrease : Archimedean → ∀ x → ε ≤ f x → ∀ t → f (λ i → add (x i) t) ≤ f x
    decrease arch x pos t = Grid.bounded-ray (λ k → f (ray x (λ _ → t) k))
      arch pos _ (bound x (0ℚ , 0ℚ) t) (λ _ i _ → step (ray x (λ _ → t) i) (λ _ → t))

    invariant : Archimedean → (∀ x → ε ≤ f x) →
      (∀ {a b} → a ≤ b → b ≤ a → a ≈ b) →
      ∀ x t → f (λ i → add (x i) t) ≈ f x
    invariant arch pos anti x (u , v) = anti (decrease arch x (pos x) (u , v))
      (chain (ref (sym (ext _ x back))) (decrease arch y (pos y) (- u , - v)))
      where
      y : Vector Point n
      y i = add (x i) (u , v)
      back : ∀ i → add (y i) (- u , - v) ≡ x i
      back i = cong₂ _,_ (undo (proj₁ (x i)) u) (undo (proj₂ (x i)) v)
