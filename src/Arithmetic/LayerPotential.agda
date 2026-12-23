{-# OPTIONS --safe --without-K #-}
-- Integer potential of a layer count vector and the derandomised choice
-- between two windows (LAY-5).
--
-- Level counts (c₁, c₂, …) have potential Π = Σ_{j≥1} 2ʲ·c_j.  Moving one
-- element from level j to level j−1 (or deleting it from level 1) lowers
-- Π by 2^{j−1} (resp. 2); `Move p cs cs′ δ` records such a step starting at
-- weight p of the first listed level.  Since every step lowers Π, a run of
-- moves has length ≤ Π (instance of Arithmetic.BudgetedDescent).  If two
-- options lower the potential by D_L and D_R with D ≤ D_L + D_R, one of
-- them lowers it by at least D/2.
module Arithmetic.LayerPotential where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.BudgetedDescent using (module Descent)

potAux : ℕ → List ℕ → ℕ
potAux p []       = 0
potAux p (c ∷ cs) = p * c + potAux (p + p) cs

-- Π(c₁, c₂, …) = Σ_{j≥1} 2ʲ c_j
pot : List ℕ → ℕ
pot = potAux 2

data Move : ℕ → List ℕ → List ℕ → ℕ → Set where
  -- one element from the second level to the first
  down : ∀ {p a b cs} → Move p (a ∷ suc b ∷ cs) (suc a ∷ b ∷ cs) p
  -- one element deleted from the first level
  drop : ∀ {p a cs} → Move p (suc a ∷ cs) (a ∷ cs) p
  there : ∀ {p c cs cs′ δ} → Move (p + p) cs cs′ δ → Move p (c ∷ cs) (c ∷ cs′) δ

move-potential : ∀ {p cs cs′ δ} → Move p cs cs′ δ → potAux p cs ≡ potAux p cs′ + δ
move-potential (down {p} {a} {b} {cs}) = lemma p a b (potAux (p + p + (p + p)) cs)
  where lemma : ∀ p a b R → p * a + ((p + p) * suc b + R) ≡ (p * suc a + ((p + p) * b + R)) + p
        lemma = solve-∀
move-potential (drop {p} {a} {cs}) = lemma p a (potAux (p + p) cs)
  where lemma : ∀ p a R → p * suc a + R ≡ (p * a + R) + p
        lemma = solve-∀
move-potential (there {p} {c} {cs} {cs′} {δ} m) = trans (cong (p * c +_) (move-potential m)) (lemma (p * c) (potAux (p + p) cs′) δ)
  where lemma : ∀ a b d → a + (b + d) ≡ (a + b) + d
        lemma = solve-∀

-- Every step has positive decrease when p > 0.
move-positive : ∀ {p cs cs′ δ} → 0 < p → Move p cs cs′ δ → 0 < δ
move-positive 0<p down  = 0<p
move-positive 0<p drop  = 0<p
move-positive 0<p (there m) = move-positive (ℕP.<-≤-trans 0<p (ℕP.m≤m+n _ _)) m

-- Positive potential decrease: Π cs′ < Π cs.
move-decreases : ∀ {cs cs′ δ} → Move 2 cs cs′ δ → pot cs′ < pot cs
move-decreases {cs} {cs′} m =
  subst (pot cs′ <_) (sym (move-potential m)) (ℕP.m<m+n (pot cs′) (move-positive (s≤s z≤n) m))
  where open import Relation.Binary.PropositionalEquality using (subst)

-- A sequence of moves cannot be longer than the initial potential.
Step : List ℕ → List ℕ → Set
Step cs cs′ = ∃ λ δ → Move 2 cs cs′ δ

open Descent {List ℕ} Step (λ _ → 1) pot 1 (λ { (δ , m) → move-decreases m }) (λ _ → ℕP.≤-refl) public
  using (Run; stop; _▷_; budget; wf)

-- Derandomised window choice: if D ≤ D_L + D_R, one window lowers Π by ≥ D/2.
choose-window : ∀ {D D_L D_R} → D ≤ D_L + D_R → (D ≤ D_L + D_L) ⊎ (D ≤ D_R + D_R)
choose-window {D} {D_L} {D_R} le with ℕP.≤-total D_R D_L
... | inj₁ r≤l = inj₁ (ℕP.≤-trans le (ℕP.+-monoʳ-≤ D_L r≤l))
... | inj₂ l≤r = inj₂ (ℕP.≤-trans le (ℕP.+-monoˡ-≤ D_R l≤r))
