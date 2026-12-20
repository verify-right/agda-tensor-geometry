{-# OPTIONS --safe --without-K #-}
-- Leading ε-coefficient of the filtered double sum in the proof of Eto, Theorem 7.8 ("The values of T_C"), in
-- T. Eto, *The Integers We Thought We Knew*, v1, §7.3, pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- Fix output labels h, v₁, v₂, k, u₁, u₂ ≤ n.  The centre leg contributes, for each pair g, g′ ≤ n, the product
-- `paired` of the two Vandermonde filters (`Arithmetic.SquareFilterPair`) times the centre weight
-- c_{hk} · c⁻¹_{gg′} (`Arithmetic.SquareWeights.Weight`, inverse supplied) at ε-degree E(g, g′) = `square-exponent`.
-- `coefficient e` is the coefficient of εᵉ in Σ_{g, g′ ≤ n} of these terms.  We prove
--   `below-vanishes` : e < 6n² → coefficient e ≈ 0,
--   `leading`        : coefficient 6n² ≈ δ(v₁, v₂) · δ(u₁, u₂).
-- Reason: a term with a failing filter equation is 0 (`Pair.Both.paired-vanishes-left/right`); a term with both
-- equations sits at degree ≥ 6n² (`cutoff-bound`), and at degree exactly 6n² only g = h, g′ = k survive
-- (`cutoff-attained`).  For that single pair, both filter equations reduce to v₁ = v₂ and u₁ = u₂, the degree is
-- 6n² (`Arithmetic.SquareCutoffReverse.cutoff-attained⇐`) and c_{hk} · c⁻¹_{hk} = 1 (`cancel`).
module Arithmetic.SquareLeadingTerm where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; length)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; does)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; cong; subst)
open import Algebra.Bundles using (CommutativeRing)

open import Arithmetic.SquareFilterExponent using (square-exponent; cutoff-bound; cutoff-attained; a′-exponent-natural)
open import Arithmetic.SquareCutoffReverse using (cutoff-attained⇐)
open import Arithmetic.SquareFilterPair using (module Pair)

module Leading {c ℓ} (R : CommutativeRing c ℓ) where

  open CommutativeRing R using (Carrier; _≈_; 0#; 1#; zeroˡ; zeroʳ; +-cong; +-identityˡ; +-identityʳ; *-cong; reflexive)
    renaming (_+_ to _⊕_; _*_ to _·_; refl to ≈-refl; sym to ≈-sym; trans to ≈-trans)
  open import Polynomial.UnitNodeVanishing R using (Sep)
  open import Arithmetic.SquareWeights R using (Weight; entry; inverse; cancel)

  ----------------------------------------------------------------------
  -- Finite sums Σ_{i<m} f i and the single-support collapse.

  sum< : ℕ → (ℕ → Carrier) → Carrier
  sum< zero    f = 0#
  sum< (suc m) f = sum< m f ⊕ f m

  sum<-zero : ∀ m f → (∀ i → i < m → f i ≈ 0#) → sum< m f ≈ 0#
  sum<-zero zero    f z = ≈-refl
  sum<-zero (suc m) f z =
    ≈-trans (+-cong (sum<-zero m f (λ i i<m → z i (NP.m≤n⇒m≤1+n i<m))) (z m NP.≤-refl)) (+-identityˡ 0#)

  -- A sum whose terms vanish away from j < m equals its j-th term.
  sum<-single : ∀ m f j → j < m → (∀ i → i < m → i ≢ j → f i ≈ 0#) → sum< m f ≈ f j
  sum<-single (suc m) f j j<1+m z with j ≟ m
  ... | yes refl = ≈-trans (+-cong (sum<-zero m f (λ i i<m → z i (NP.m≤n⇒m≤1+n i<m) (NP.<⇒≢ i<m))) ≈-refl)
                           (+-identityˡ (f j))
  ... | no j≢m   = ≈-trans (+-cong (sum<-single m f j (NP.≤∧≢⇒< (NP.≤-pred j<1+m) j≢m)
                                                  (λ i i<m → z i (NP.m≤n⇒m≤1+n i<m)))
                                   (z m NP.≤-refl (λ m≡j → j≢m (sym m≡j))))
                           (+-identityʳ (f j))

  ----------------------------------------------------------------------
  -- Selecting a value on a decided equation: pick d x = x if d says yes, 0# otherwise.

  pick : ∀ {a b : ℕ} → Dec (a ≡ b) → Carrier → Carrier
  pick d x = if does d then x else 0#

  pick-hit : ∀ {a b : ℕ} {x} → a ≡ b → (d : Dec (a ≡ b)) → pick d x ≡ x
  pick-hit p (yes _) = refl
  pick-hit p (no ¬p) = contradiction p ¬p

  pick-miss : ∀ {a b : ℕ} {x} → a ≢ b → (d : Dec (a ≡ b)) → pick d x ≡ 0#
  pick-miss ¬p (yes p) = contradiction p ¬p
  pick-miss ¬p (no _)  = refl

  pick-zero : ∀ {a b : ℕ} {x} (d : Dec (a ≡ b)) → x ≈ 0# → pick d x ≈ 0#
  pick-zero (yes _) x≈0 = x≈0
  pick-zero (no _)  _   = ≈-refl

  -- The Kronecker delta on ℕ.
  δ : ℕ → ℕ → Carrier
  δ x y = pick (x ≟ y) 1#

  private
    ·-zeroˡ : ∀ {x} y → x ≈ 0# → x · y ≈ 0#
    ·-zeroˡ y x≈0 = ≈-trans (*-cong x≈0 ≈-refl) (zeroˡ y)

  ----------------------------------------------------------------------
  -- The filtered double sum at fixed output labels.

  module Coefficients (as : List Carrier) (sep : Sep as) (n : ℕ) (centre : Fin (length as))
                      (centre≡ : toℕ centre ≡ 2 * n) (nodes : 4 * n < length as) (w : Weight (ℕ × ℕ))
                      (h v₁ v₂ k u₁ u₂ : ℕ)
                      (h≤n : h ≤ n) (v₁≤n : v₁ ≤ n) (v₂≤n : v₂ ≤ n) (k≤n : k ≤ n) (u₁≤n : u₁ ≤ n) (u₂≤n : u₂ ≤ n)
    where
    private
      open module B = Pair.Both R as sep n centre centre≡ nodes
        using (paired; paired-survives; paired-vanishes-left; paired-vanishes-right)

    -- ε-degree of the (g, g′) term.
    E : ℕ → ℕ → ℕ
    E g g′ = square-exponent n h v₁ v₂ g k u₁ u₂ g′

    -- The (g, g′) contribution to the coefficient of εᵉ.
    term : ℕ → ℕ → ℕ → Carrier
    term e g g′ = pick (E g g′ ≟ e) (paired h v₁ v₂ g k u₁ u₂ g′ · (entry w (h , k) · inverse w (g , g′)))

    coefficient : ℕ → Carrier
    coefficient e = sum< (suc n) (λ g → sum< (suc n) (λ g′ → term e g g′))

    private
      le : h * h + 2 * h * v₂ ≤ 3 * n * n
      le = a′-exponent-natural n h v₂ h≤n v₂≤n
      le′ : k * k + 2 * k * u₂ ≤ 3 * n * n
      le′ = a′-exponent-natural n k u₂ k≤n u₂≤n

      -- A term is 0 unless both filter equations hold and the degree matches.
      term-zero : ∀ e g g′ → g ≤ n → g′ ≤ n →
        (g + v₁ ≡ h + v₂ → g′ + u₁ ≡ k + u₂ → E g g′ ≢ e) → term e g g′ ≈ 0#
      term-zero e g g′ g≤n g′≤n miss with g + v₁ ≟ h + v₂ | g′ + u₁ ≟ k + u₂
      ... | no ne   | _       = pick-zero (E g g′ ≟ e) (·-zeroˡ _
                                  (paired-vanishes-left h≤n v₁≤n v₂≤n g≤n ne k≤n u₁≤n u₂≤n g′≤n))
      ... | yes _   | no ne′  = pick-zero (E g g′ ≟ e) (·-zeroˡ _
                                  (paired-vanishes-right h≤n v₁≤n v₂≤n g≤n k≤n u₁≤n u₂≤n g′≤n ne′))
      ... | yes eq  | yes eq′ = reflexive (pick-miss (miss eq eq′) (E g g′ ≟ e))

    -- Every coefficient below ε^(6n²) vanishes.
    below-vanishes : ∀ e → e < 6 * n * n → coefficient e ≈ 0#
    below-vanishes e e< =
      sum<-zero (suc n) _ λ g g< → sum<-zero (suc n) _ λ g′ g′< →
        term-zero e g g′ (NP.≤-pred g<) (NP.≤-pred g′<)
          (λ eq eq′ E≡e → NP.<⇒≱ e< (subst (6 * n * n ≤_) E≡e (cutoff-bound {n} {h} {v₁} {v₂} {g} {k} {u₁} {u₂} {g′} le le′ eq eq′)))

    private
      N = 6 * n * n

      outer-off : ∀ g → g < suc n → g ≢ h → sum< (suc n) (λ g′ → term N g g′) ≈ 0#
      outer-off g g< g≢h = sum<-zero (suc n) _ λ g′ g′< →
        term-zero N g g′ (NP.≤-pred g<) (NP.≤-pred g′<)
          (λ eq eq′ E≡ → g≢h (proj₁ (proj₁ (cutoff-attained {n} {h} {v₁} {v₂} {g} {k} {u₁} {u₂} {g′} le le′ eq eq′ E≡))))

      inner-off : ∀ g′ → g′ < suc n → g′ ≢ k → term N h g′ ≈ 0#
      inner-off g′ g′< g′≢k = term-zero N h g′ h≤n (NP.≤-pred g′<)
        (λ eq eq′ E≡ → g′≢k (proj₂ (proj₁ (cutoff-attained {n} {h} {v₁} {v₂} {h} {k} {u₁} {u₂} {g′} le le′ eq eq′ E≡))))

      -- The surviving pair (h, k).
      diagonal : (d : Dec (v₁ ≡ v₂)) (d′ : Dec (u₁ ≡ u₂)) → term N h k ≈ pick d 1# · pick d′ 1#
      diagonal (yes p) (yes p′) =
        ≈-trans (reflexive (pick-hit (cutoff-attained⇐ h≤n v₂≤n k≤n u₂≤n eq eq′ ((refl , refl) , (p , p′))) (E h k ≟ N)))
                (*-cong (paired-survives h≤n v₁≤n v₂≤n h≤n eq k≤n u₁≤n u₂≤n k≤n eq′) (cancel w refl))
        where
        eq  = cong (h +_) p
        eq′ = cong (k +_) p′
      diagonal (no ¬p) d′ =
        ≈-trans (term-zero N h k h≤n k≤n (λ eq _ _ → ¬p (NP.+-cancelˡ-≡ h _ _ eq))) (≈-sym (zeroˡ (pick d′ 1#)))
      diagonal (yes _) (no ¬p′) =
        ≈-trans (term-zero N h k h≤n k≤n (λ _ eq′ _ → ¬p′ (NP.+-cancelˡ-≡ k _ _ eq′))) (≈-sym (zeroʳ 1#))

    -- The coefficient of ε^(6n²) is the product of the two output deltas.
    leading : coefficient (6 * n * n) ≈ δ v₁ v₂ · δ u₁ u₂
    leading =
      ≈-trans (sum<-single (suc n) _ h (s≤s h≤n) outer-off)
              (≈-trans (sum<-single (suc n) _ k (s≤s k≤n) inner-off)
                       (diagonal (v₁ ≟ v₂) (u₁ ≟ u₂)))
