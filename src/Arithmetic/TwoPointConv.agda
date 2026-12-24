{-# OPTIONS --safe --without-K #-}
-- A convex combination of two points a, b of the rational plane is
-- a + t (b - a) with 0 ≤ t ≤ 1 (Rockafellar, Convex Analysis, Thm 2.3, two points).
-- Proof: induction on the weighted list, accumulating the weights at a and at b.
module Arithmetic.TwoPointConv where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; scale; diff)
open import Arithmetic.WalkTelescope using (QPlane)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)

open import Arithmetic.ConvexClipTransport using (QModule)
open QModule QPlane using (_⊕_)
open Calc QPlane

private
  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ {a} {b} x y = Q.≤-trans x (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ a))) (Q.+-monoʳ-≤ a y))

module _ (ax ay bx by : ℚ) where
  private
    A = (ax , ay) ∷ (bx , by) ∷ []

  -- weights s at a and u at b, adding up to the mass of ws, with the combination as value
  Two : List (Item (_∈ A)) → Set
  Two ws = ∃ λ s → ∃ λ u → 0ℚ ≤ s × 0ℚ ≤ u × s + u ≡ mass ws
             × ⟦ ws ⟧ ≡ (s * ax + u * bx , s * ay + u * by)

  two : ∀ ws → Two ws
  two [] = 0ℚ , 0ℚ , Q.≤-refl , Q.≤-refl , refl , cong₂ _,_ (sym (lem0 ax bx)) (sym (lem0 ay by))
    where lem0 : ∀ x y → 0ℚ * x + 0ℚ * y ≡ 0ℚ
          lem0 = solve-∀
  two (item w nn pt mem ∷ r) with two r | mem
  ... | s , u , s≥ , u≥ , m , e | here refl =
        w + s , u , nn+ nn s≥ , u≥ , trans (assoc w s u) (cong (w +_) m)
        , trans (cong ((w * ax , w * ay) ⊕_) e) (cong₂ _,_ (lemA w s u ax bx) (lemA w s u ay by))
    where assoc : ∀ w s u → w + s + u ≡ w + (s + u)
          assoc = solve-∀
          lemA : ∀ w s u x y → w * x + (s * x + u * y) ≡ (w + s) * x + u * y
          lemA = solve-∀
  ... | _ | there (there ())
  ... | s , u , s≥ , u≥ , m , e | there (here refl) =
        s , w + u , s≥ , nn+ nn u≥ , trans (assoc′ s w u) (trans (assoc w s u) (cong (w +_) m))
        , trans (cong ((w * bx , w * by) ⊕_) e) (cong₂ _,_ (lemB w s u ax bx) (lemB w s u ay by))
    where assoc′ : ∀ s w u → s + (w + u) ≡ w + s + u
          assoc′ s w u = sym (trans (cong (_+ u) (Q.+-comm w s)) (assoc″ s w u))
            where assoc″ : ∀ s w u → s + w + u ≡ s + (w + u)
                  assoc″ = solve-∀
          assoc : ∀ w s u → w + s + u ≡ w + (s + u)
          assoc = solve-∀
          lemB : ∀ w s u x y → w * y + (s * x + u * y) ≡ s * x + (w + u) * y
          lemB = solve-∀

-- Corollary: z = a + t (b - a) and b - z = (1 - t)(b - a) for some 0 ≤ t ≤ 1.
module _ (ax ay bx by : ℚ) where
  private
    a = ax , ay
    b = bx , by
    Res : Point → Set
    Res z = ∃ λ t → 0ℚ ≤ t × t ≤ 1ℚ × diff z a ≡ scale t (diff b a) × diff b z ≡ scale (1ℚ - t) (diff b a)

    sEq : ∀ s u → s + u ≡ 1ℚ → s ≡ 1ℚ - u
    sEq s u h = trans (lemS s u) (cong (_- u) h)
      where lemS : ∀ s u → s ≡ s + u - u
            lemS = solve-∀

    lemD : ∀ u x y → (1ℚ - u) * x + u * y - x ≡ u * (y - x)
    lemD = solve-∀
    lemE : ∀ u x y → y - ((1ℚ - u) * x + u * y) ≡ (1ℚ - u) * (y - x)
    lemE = solve-∀

    fin : ∀ s u z → 0ℚ ≤ s → 0ℚ ≤ u → s + u ≡ 1ℚ →
      z ≡ (s * ax + u * bx , s * ay + u * by) → Res z
    fin s u z s≥ u≥ h refl = u , u≥ , u≤1 ,
      cong₂ _,_ (trans (cong (λ v → v * ax + u * bx - ax) (sEq s u h)) (lemD u ax bx))
                (trans (cong (λ v → v * ay + u * by - ay) (sEq s u h)) (lemD u ay by)) ,
      cong₂ _,_ (trans (cong (λ v → bx - (v * ax + u * bx)) (sEq s u h)) (lemE u ax bx))
                (trans (cong (λ v → by - (v * ay + u * by)) (sEq s u h)) (lemE u ay by))
      where u≤1 : u ≤ 1ℚ
            u≤1 = Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ u))) (Q.+-monoˡ-≤ u s≥)) (Q.≤-reflexive h)

  twoPoint : ∀ {z} → Conv (_∈ (a ∷ b ∷ [])) z → Res z
  twoPoint (ws , m1 , e) with two ax ay bx by ws
  ... | s , u , s≥ , u≥ , m , eq = fin s u _ s≥ u≥ (trans m m1) (trans (sym e) eq)
