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
-- twice the weight of the span. On a tie ⟨M,x−y⟩ = 0 between two points satisfying P
-- the hypothesis `Tie` asks w (y − x) ≈ w (x − y), true when x = y.
module Arithmetic.CroftonCyclicSum where

import Arithmetic.CroftonChains as Chains
open import Arithmetic.CroftonChains using (last; last-snoc)
open import Arithmetic.CroftonSectors using (_⊟_) renaming (_⊞_ to _⊞v_)
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonSum as CS
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Arithmetic.ProjectionChain using (Vec; dot; neg)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_; _+_; _-_; _*_; -_)
import Data.Rational.Properties as Q
import Data.List.Properties as LP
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

  ----------------------------------------------------------------
  -- Sum of an edge weight over a walk, and its splitting

  -- sum of S over the edges x₀−x₁, x₁−x₂, … of a walk
  edgeSum : (Vec → Frac) → Vec → List Vec → Frac
  edgeSum S x []       = fr 0#
  edgeSum S x (y ∷ ys) = S (x ⊟ y) ⊞ edgeSum S y ys

  edgeSum-++ : ∀ S x xs ys → edgeSum S x (xs ++ ys) ≈ edgeSum S x xs ⊞ edgeSum S (last x xs) ys
  edgeSum-++ S x []       ys = ≈-trans {edgeSum S x ys} {edgeSum S x ys ⊞ fr 0#} {fr 0# ⊞ edgeSum S x ys}
    (≈-sym {edgeSum S x ys ⊞ fr 0#} {edgeSum S x ys} (CS.⊞F-zeroʳ K E (edgeSum S x ys)))
    (CS.⊞F-comm K E (edgeSum S x ys) (fr 0#))
  edgeSum-++ S x (y ∷ xs) ys =
    ≈-trans {S (x ⊟ y) ⊞ edgeSum S y (xs ++ ys)} {S (x ⊟ y) ⊞ (edgeSum S y xs ⊞ edgeSum S (last y xs) ys)}
      {(S (x ⊟ y) ⊞ edgeSum S y xs) ⊞ edgeSum S (last y xs) ys}
      (⊞-congʳ {S (x ⊟ y)} {edgeSum S y (xs ++ ys)} {edgeSum S y xs ⊞ edgeSum S (last y xs) ys} (edgeSum-++ S y xs ys))
      (≈-sym {(S (x ⊟ y) ⊞ edgeSum S y xs) ⊞ edgeSum S (last y xs) ys} {S (x ⊟ y) ⊞ (edgeSum S y xs ⊞ edgeSum S (last y xs) ys)}
        (CS.⊞F-assoc K E (S (x ⊟ y)) (edgeSum S y xs) (edgeSum S (last y xs) ys)))

  ----------------------------------------------------------------
  -- Closed walks: the sum is invariant under rotation

  -- sum of S over the edges of the closed walk x₀ x₁ … xₖ x₀
  closed : (Vec → Frac) → List Vec → Frac
  closed S []       = fr 0#
  closed S (x ∷ xs) = edgeSum S x (xs ++ x ∷ [])

  closed-cong : ∀ S {xs ys} → xs ≡ ys → closed S xs ≈ closed S ys
  closed-cong S {xs} refl = ≈-refl {closed S xs}

  -- moving the first vertex to the end
  rot₁ : ∀ S x T → closed S (x ∷ T) ≈ closed S (T ++ x ∷ [])
  rot₁ S x []       = ≈-refl {closed S (x ∷ [])}
  rot₁ S x (y ∷ ys) =
    ≈-trans {S (x ⊟ y) ⊞ R} {R ⊞ S (x ⊟ y)} {edgeSum S y ((ys ++ x ∷ []) ++ y ∷ [])}
      (CS.⊞F-comm K E (S (x ⊟ y)) R)
      (≈-trans {R ⊞ S (x ⊟ y)} {R ⊞ (S (x ⊟ y) ⊞ fr 0#)} {edgeSum S y ((ys ++ x ∷ []) ++ y ∷ [])}
        (≈-sym {R ⊞ (S (x ⊟ y) ⊞ fr 0#)} {R ⊞ S (x ⊟ y)}
          (⊞-congʳ {R} {S (x ⊟ y) ⊞ fr 0#} {S (x ⊟ y)} (CS.⊞F-zeroʳ K E (S (x ⊟ y)))))
        (≈-sym {edgeSum S y ((ys ++ x ∷ []) ++ y ∷ [])} {R ⊞ (S (x ⊟ y) ⊞ fr 0#)}
          (subst (λ v → edgeSum S y ((ys ++ x ∷ []) ++ y ∷ []) ≈ R ⊞ edgeSum S v (y ∷ []))
            (last-snoc y ys x) (edgeSum-++ S y (ys ++ x ∷ []) (y ∷ [])))))
    where R = edgeSum S y (ys ++ x ∷ [])

  -- Rotation: the closed sum does not depend on the starting vertex.
  closed-rot : ∀ S X z Z → closed S (X ++ z ∷ Z) ≈ closed S (z ∷ Z ++ X)
  closed-rot S []       z Z = closed-cong S (sym (LP.++-identityʳ (z ∷ Z)))
  closed-rot S (x ∷ X) z Z =
    ≈-trans {closed S (x ∷ X ++ z ∷ Z)} {closed S ((X ++ z ∷ Z) ++ x ∷ [])} {closed S (z ∷ Z ++ x ∷ X)}
      (rot₁ S x (X ++ z ∷ Z))
      (≈-trans {closed S ((X ++ z ∷ Z) ++ x ∷ [])} {closed S (X ++ z ∷ (Z ++ x ∷ []))} {closed S (z ∷ Z ++ x ∷ X)}
        (closed-cong S (LP.++-assoc X (z ∷ Z) (x ∷ [])))
        (≈-trans {closed S (X ++ z ∷ (Z ++ x ∷ []))} {closed S (z ∷ (Z ++ x ∷ []) ++ X)} {closed S (z ∷ Z ++ x ∷ X)}
          (closed-rot S X z (Z ++ x ∷ []))
          (closed-cong S (cong (z ∷_) (LP.++-assoc Z (x ∷ []) X)))))

  module _ (M : Vec) (w S : Vec → Frac) (P : Vec → Set)
    (w-add : ∀ d e → w (d ⊞v e) ≈ w d ⊞ w e)
    (w-zero : ∀ x → w (x ⊟ x) ≈ fr 0#)
    (S⁺ : ∀ e → 0ℚ < dot M e → S e ≈ w e)
    (S⁻ : ∀ e → ¬ (0ℚ < dot M e) → S e ≈ w (neg e))
    (Tie : ∀ x y → P x → P y → dot M (x ⊟ y) ≡ 0ℚ → w (neg (x ⊟ y)) ≈ w (x ⊟ y)) where

    -- weakly ascending / descending chains of values ⟨M,·⟩: Arithmetic.CroftonChains
    Asc Desc : Vec → List Vec → Set
    Asc  = Chains.Asc M
    Desc = Chains.Desc M

    up-step : ∀ x y → dot M x ≤ dot M y → S (x ⊟ y) ≈ w (y ⊟ x)
    up-step x y h = subst (λ v → S (x ⊟ y) ≈ w v) (neg-⊟ x y) (S⁻ (x ⊟ y) n)
      where
      n : ¬ (0ℚ < dot M (x ⊟ y))
      n p = Q.≤⇒≯ (subst (_≤ 0ℚ) (sym (dot-⊟ M x y)) (a≤b⇒a-b≤0 h)) p

    down-step : ∀ x y → P x → P y → dot M y ≤ dot M x → S (x ⊟ y) ≈ w (x ⊟ y)
    down-step x y px py h = go (Q.<-cmp 0ℚ (dot M (x ⊟ y)))
      where
      go : _ → S (x ⊟ y) ≈ w (x ⊟ y)
      go (tri< p _ _) = S⁺ (x ⊟ y) p
      go (tri≈ _ q _) = ≈-trans {S (x ⊟ y)} {w (neg (x ⊟ y))} {w (x ⊟ y)}
        (S⁻ (x ⊟ y) (λ p → Q.<-irrefl q p)) (Tie x y px py (sym q))
      go (tri> _ _ n) = ⊥-elim (Q.≤⇒≯ (subst (0ℚ ≤_) (sym (dot-⊟ M x y)) (a≤b⇒0≤b-a h)) n)

    -- w (z − y) ⊞ w (y − x) ≈ w (z − x)
    w-trans : ∀ x y z → w (x ⊟ y) ⊞ w (y ⊟ z) ≈ w (x ⊟ z)
    w-trans x y z = ≈-trans {w (x ⊟ y) ⊞ w (y ⊟ z)} {w ((x ⊟ y) ⊞v (y ⊟ z))} {w (x ⊟ z)}
      (≈-sym {w ((x ⊟ y) ⊞v (y ⊟ z))} {w (x ⊟ y) ⊞ w (y ⊟ z)} (w-add (x ⊟ y) (y ⊟ z)))
      (subst (λ v → w ((x ⊟ y) ⊞v (y ⊟ z)) ≈ w v) (⊟-trans x y z) (≈-refl {w ((x ⊟ y) ⊞v (y ⊟ z))}))

    up-sum : ∀ x xs → Asc x xs → edgeSum S x xs ≈ w (last x xs ⊟ x)
    up-sum x []       _        = ≈-sym {w (x ⊟ x)} {fr 0#} (w-zero x)
    up-sum x (y ∷ ys) (h , t) =
      ≈-trans {S (x ⊟ y) ⊞ edgeSum S y ys} {w (y ⊟ x) ⊞ w (last y ys ⊟ y)} {w (last y ys ⊟ x)}
        (⊞-cong {S (x ⊟ y)} {w (y ⊟ x)} {edgeSum S y ys} {w (last y ys ⊟ y)} (up-step x y h) (up-sum y ys t))
        (≈-trans {w (y ⊟ x) ⊞ w (last y ys ⊟ y)} {w (last y ys ⊟ y) ⊞ w (y ⊟ x)} {w (last y ys ⊟ x)}
          (CS.⊞F-comm K E (w (y ⊟ x)) (w (last y ys ⊟ y))) (w-trans (last y ys) y x))

    down-sum : ∀ x xs → P x → All P xs → Desc x xs → edgeSum S x xs ≈ w (x ⊟ last x xs)
    down-sum x []       _  _          _        = ≈-sym {w (x ⊟ x)} {fr 0#} (w-zero x)
    down-sum x (y ∷ ys) px (py ∷ pys) (h , t) =
      ≈-trans {S (x ⊟ y) ⊞ edgeSum S y ys} {w (x ⊟ y) ⊞ w (y ⊟ last y ys)} {w (x ⊟ last y ys)}
        (⊞-cong {S (x ⊟ y)} {w (x ⊟ y)} {edgeSum S y ys} {w (y ⊟ last y ys)} (down-step x y px py h) (down-sum y ys py pys t))
        (w-trans x y (last y ys))

    last-P : ∀ x xs → P x → All P xs → P (last x xs)
    last-P x []       px _          = px
    last-P x (y ∷ ys) px (py ∷ pys) = last-P y ys py pys

    -- Theorem. A closed walk a → U → b → D′ → a, ascending then descending, has edge
    -- sum equal to twice the weight of the span b − a.
    mountain-sum : ∀ a U D → P a → All P U → All P D → Asc a U → Desc (last a U) D → last (last a U) D ≡ a →
      edgeSum S a (U ++ D) ≈ w (last a U ⊟ a) ⊞ w (last a U ⊟ a)
    mountain-sum a U D pa pU pD au db eq =
      ≈-trans {edgeSum S a (U ++ D)} {edgeSum S a U ⊞ edgeSum S (last a U) D} {w (last a U ⊟ a) ⊞ w (last a U ⊟ a)}
        (edgeSum-++ S a U D)
        (⊞-cong {edgeSum S a U} {w (last a U ⊟ a)} {edgeSum S (last a U) D} {w (last a U ⊟ a)}
          (up-sum a U au)
          (subst (λ v → edgeSum S (last a U) D ≈ w (last a U ⊟ v)) eq
            (down-sum (last a U) D (last-P a U pa pU) pD db)))
