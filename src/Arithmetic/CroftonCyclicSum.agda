{-# OPTIONS --safe --without-K #-}
-- The cyclic edge sum of a closed walk that rises once and falls once.
--
-- Fix a direction M and an additive weight w on vectors (in the application
-- w = wt · A B, Arithmetic.CroftonWeightAlgebra.wt-add), and let S e be the signed
-- weight of the edge e = x − y: S e = w e if 0 < ⟨M,e⟩, and S e = w (−e) otherwise
-- (Arithmetic.CroftonSum.signedW). Values ⟨M,x⟩ along a closed walk
-- a, x₁, …, xₖ, a are *unimodal* when the walk is a weakly ascending chain from a to a
-- top b followed by a weakly descending chain from b back to a (`Asc`, `Desc`).
-- This is the cyclic pattern "one ascent run, one descent run"
-- (examples/python/crofton_cyclic_sum.py: the sum of |Δ⟨M,·⟩| is twice the span
-- exactly for unimodal values).
--
-- Each ascending step contributes w (y − x) and each descending step w (x − y), and
-- w is additive, so each chain telescopes:
--
--   up-sum     Asc x xs    ⇒  edgeSum (x ∷ xs) ≈ w (last − x)
--   down-sum   Desc x xs   ⇒  edgeSum (x ∷ xs) ≈ w (x − last)
--
-- Theorem `mountain-sum`. For Asc a U and Desc b (D ++ a ∷ []), b = last of a ∷ U,
--
--   edgeSum (a ∷ U ++ D ++ a ∷ []) ≈ w (b − a) ⊞ w (b − a),
--
-- twice the weight of the span. On a tie ⟨M,e⟩ = 0 the hypothesis `Tie` asks
-- w (−e) ≈ w e, true when e = 0.
module Arithmetic.CroftonCyclicSum where

open import Arithmetic.CroftonSectors using (_⊟_) renaming (_⊞_ to _⊞v_)
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonSum as CS
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Arithmetic.ProjectionChain using (Vec; dot; neg)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _+_; _-_; _*_; -_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Nullary.Negation.Core using (¬_)

----------------------------------------------------------------
-- Vector and rational identities

pair≡ : ∀ {a b c d : ℚ} → a ≡ b → c ≡ d → (a , c) ≡ (b , d)
pair≡ refl refl = refl

neg-⊟ : ∀ x y → neg (x ⊟ y) ≡ y ⊟ x
neg-⊟ (x₁ , x₂) (y₁ , y₂) = pair≡ (s x₁ y₁) (s x₂ y₂)
  where
  s : ∀ a b → - (a - b) ≡ b - a
  s = solve-∀

-- (x − y) + (y − z) = x − z
⊟-trans : ∀ x y z → (x ⊟ y) ⊞v (y ⊟ z) ≡ x ⊟ z
⊟-trans (x₁ , x₂) (y₁ , y₂) (z₁ , z₂) = pair≡ (s x₁ y₁ z₁) (s x₂ y₂ z₂)
  where
  s : ∀ a b c → (a - b) + (b - c) ≡ a - c
  s = solve-∀

dot-⊟ : ∀ M x y → dot M (x ⊟ y) ≡ dot M x - dot M y
dot-⊟ (m₁ , m₂) (x₁ , x₂) (y₁ , y₂) = go m₁ m₂ x₁ x₂ y₁ y₂
  where
  go : ∀ m₁ m₂ x₁ x₂ y₁ y₂ → m₁ * (x₁ - y₁) + m₂ * (x₂ - y₂) ≡ (m₁ * x₁ + m₂ * x₂) - (m₁ * y₁ + m₂ * y₂)
  go = solve-∀

a≤b⇒a-b≤0 : ∀ {a b} → a ≤ b → a - b ≤ 0ℚ
a≤b⇒a-b≤0 {a} {b} h = Q.≤-trans (Q.+-monoˡ-≤ (- b) h) (Q.≤-reflexive (Q.+-inverseʳ b))

a≤b⇒0≤b-a : ∀ {a b} → a ≤ b → 0ℚ ≤ b - a
a≤b⇒0≤b-a {a} {b} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ a))) (Q.+-monoˡ-≤ (- a) h)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (0#)
  private
    Frac = CP.Frac K E
    fr = CP.fr K E
    infix 4 _≈_
    infixl 6 _⊞_
    _≈_ : Frac → Frac → Set
    _≈_ = CP._≈_ K E
    _⊞_ : Frac → Frac → Frac
    _⊞_ = CP._⊞_ K E
    ≈-refl : ∀ {x} → x ≈ x
    ≈-refl {x} = CP.≈-refl K E {x}
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
    ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}
    ≈-sym : ∀ {x y} → x ≈ y → y ≈ x
    ≈-sym {x} {y} = CP.≈-sym K E {x} {y}
    ⊞-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x ⊞ y ≈ x′ ⊞ y′
    ⊞-cong {x} {x′} {y} {y′} = CS.⊞F-cong K E {x} {x′} {y} {y′}
    ⊞-congʳ : ∀ {c a b} → a ≈ b → c ⊞ a ≈ c ⊞ b
    ⊞-congʳ {c} {a} {b} = CP.⊞-congʳ K E {c} {a} {b}

  module _ (M : Vec) (w S : Vec → Frac)
    (w-add : ∀ d e → w (d ⊞v e) ≈ w d ⊞ w e)
    (w-zero : ∀ x → w (x ⊟ x) ≈ fr 0#)
    (S⁺ : ∀ e → 0ℚ < dot M e → S e ≈ w e)
    (S⁻ : ∀ e → ¬ (0ℚ < dot M e) → S e ≈ w (neg e))
    (Tie : ∀ e → dot M e ≡ 0ℚ → w (neg e) ≈ w e) where

    -- sum of S over the edges x₀−x₁, x₁−x₂, … of a walk
    edgeSum : Vec → List Vec → Frac
    edgeSum x []       = fr 0#
    edgeSum x (y ∷ ys) = S (x ⊟ y) ⊞ edgeSum y ys

    last : Vec → List Vec → Vec
    last x []       = x
    last x (y ∷ ys) = last y ys

    -- weakly ascending / descending chains of values ⟨M,·⟩
    Asc Desc : Vec → List Vec → Set
    Asc  x []       = ⊤
    Asc  x (y ∷ ys) = dot M x ≤ dot M y × Asc y ys
    Desc x []       = ⊤
    Desc x (y ∷ ys) = dot M y ≤ dot M x × Desc y ys

    up-step : ∀ x y → dot M x ≤ dot M y → S (x ⊟ y) ≈ w (y ⊟ x)
    up-step x y h = subst (λ v → S (x ⊟ y) ≈ w v) (neg-⊟ x y) (S⁻ (x ⊟ y) n)
      where
      n : ¬ (0ℚ < dot M (x ⊟ y))
      n p = Q.≤⇒≯ (subst (_≤ 0ℚ) (sym (dot-⊟ M x y)) (a≤b⇒a-b≤0 h)) p

    down-step : ∀ x y → dot M y ≤ dot M x → S (x ⊟ y) ≈ w (x ⊟ y)
    down-step x y h = go (Q.<-cmp 0ℚ (dot M (x ⊟ y)))
      where
      go : _ → S (x ⊟ y) ≈ w (x ⊟ y)
      go (tri< p _ _) = S⁺ (x ⊟ y) p
      go (tri≈ _ q _) = ≈-trans {S (x ⊟ y)} {w (neg (x ⊟ y))} {w (x ⊟ y)}
        (S⁻ (x ⊟ y) (λ p → Q.<-irrefl q p)) (Tie (x ⊟ y) (sym q))
      go (tri> _ _ n) = ⊥-elim (Q.≤⇒≯ (subst (0ℚ ≤_) (sym (dot-⊟ M x y)) (a≤b⇒0≤b-a h)) n)

    -- w (z − y) ⊞ w (y − x) ≈ w (z − x)
    w-trans : ∀ x y z → w (x ⊟ y) ⊞ w (y ⊟ z) ≈ w (x ⊟ z)
    w-trans x y z = ≈-trans {w (x ⊟ y) ⊞ w (y ⊟ z)} {w ((x ⊟ y) ⊞v (y ⊟ z))} {w (x ⊟ z)}
      (≈-sym {w ((x ⊟ y) ⊞v (y ⊟ z))} {w (x ⊟ y) ⊞ w (y ⊟ z)} (w-add (x ⊟ y) (y ⊟ z)))
      (subst (λ v → w ((x ⊟ y) ⊞v (y ⊟ z)) ≈ w v) (⊟-trans x y z) (≈-refl {w ((x ⊟ y) ⊞v (y ⊟ z))}))

    up-sum : ∀ x xs → Asc x xs → edgeSum x xs ≈ w (last x xs ⊟ x)
    up-sum x []       _        = ≈-sym {w (x ⊟ x)} {fr 0#} (w-zero x)
    up-sum x (y ∷ ys) (h , t) =
      ≈-trans {S (x ⊟ y) ⊞ edgeSum y ys} {w (y ⊟ x) ⊞ w (last y ys ⊟ y)} {w (last y ys ⊟ x)}
        (⊞-cong {S (x ⊟ y)} {w (y ⊟ x)} {edgeSum y ys} {w (last y ys ⊟ y)} (up-step x y h) (up-sum y ys t))
        (≈-trans {w (y ⊟ x) ⊞ w (last y ys ⊟ y)} {w (last y ys ⊟ y) ⊞ w (y ⊟ x)} {w (last y ys ⊟ x)}
          (CS.⊞F-comm K E (w (y ⊟ x)) (w (last y ys ⊟ y))) (w-trans (last y ys) y x))

    down-sum : ∀ x xs → Desc x xs → edgeSum x xs ≈ w (x ⊟ last x xs)
    down-sum x []       _        = ≈-sym {w (x ⊟ x)} {fr 0#} (w-zero x)
    down-sum x (y ∷ ys) (h , t) =
      ≈-trans {S (x ⊟ y) ⊞ edgeSum y ys} {w (x ⊟ y) ⊞ w (y ⊟ last y ys)} {w (x ⊟ last y ys)}
        (⊞-cong {S (x ⊟ y)} {w (x ⊟ y)} {edgeSum y ys} {w (y ⊟ last y ys)} (down-step x y h) (down-sum y ys t))
        (w-trans x y (last y ys))

    edgeSum-++ : ∀ x xs ys → edgeSum x (xs ++ ys) ≈ edgeSum x xs ⊞ edgeSum (last x xs) ys
    edgeSum-++ x []       ys = ≈-trans {edgeSum x ys} {edgeSum x ys ⊞ fr 0#} {fr 0# ⊞ edgeSum x ys}
      (≈-sym {edgeSum x ys ⊞ fr 0#} {edgeSum x ys} (CS.⊞F-zeroʳ K E (edgeSum x ys)))
      (CS.⊞F-comm K E (edgeSum x ys) (fr 0#))
    edgeSum-++ x (y ∷ xs) ys =
      ≈-trans {S (x ⊟ y) ⊞ edgeSum y (xs ++ ys)} {S (x ⊟ y) ⊞ (edgeSum y xs ⊞ edgeSum (last y xs) ys)}
        {(S (x ⊟ y) ⊞ edgeSum y xs) ⊞ edgeSum (last y xs) ys}
        (⊞-congʳ {S (x ⊟ y)} {edgeSum y (xs ++ ys)} {edgeSum y xs ⊞ edgeSum (last y xs) ys} (edgeSum-++ y xs ys))
        (≈-sym {(S (x ⊟ y) ⊞ edgeSum y xs) ⊞ edgeSum (last y xs) ys} {S (x ⊟ y) ⊞ (edgeSum y xs ⊞ edgeSum (last y xs) ys)}
          (CS.⊞F-assoc K E (S (x ⊟ y)) (edgeSum y xs) (edgeSum (last y xs) ys)))

    -- Theorem. A closed walk a → U → b → D′ → a, ascending then descending, has edge
    -- sum equal to twice the weight of the span b − a.
    mountain-sum : ∀ a U D → Asc a U → Desc (last a U) D → last (last a U) D ≡ a →
      edgeSum a (U ++ D) ≈ w (last a U ⊟ a) ⊞ w (last a U ⊟ a)
    mountain-sum a U D au db eq =
      ≈-trans {edgeSum a (U ++ D)} {edgeSum a U ⊞ edgeSum (last a U) D} {w (last a U ⊟ a) ⊞ w (last a U ⊟ a)}
        (edgeSum-++ a U D)
        (⊞-cong {edgeSum a U} {w (last a U ⊟ a)} {edgeSum (last a U) D} {w (last a U ⊟ a)}
          (up-sum a U au)
          (subst (λ v → edgeSum (last a U) D ≈ w (last a U ⊟ v)) eq (down-sum (last a U) D db)))
