{-# OPTIONS --safe --without-K #-}
-- Gram–Schmidt residuals shrink when the family grows.
--
-- For vectors b₀,…,b_{k-1} in ℚⁿ with the dot product, d(b, x) = ⟨y, y⟩ with y = reduce (b*) x is the squared
-- distance from x to the span of b. If every vector orthogonal to all of b′ is orthogonal to all of b
-- (for example, if each bⱼ is a combination of the b′ᵢ), then
--     d(b′, x) ≤ d(b, x)                                                   (`shrink`).
-- Proof. Write y = reduce b* x and y′ = reduce b′* x. Then y′ ⟂ b′, hence y′ ⟂ b and y′ ⟂ b* (`gs-orthogonal`).
-- By `reduce-preserves`, ⟨y, y′⟩ = ⟨x, y′⟩ = ⟨y′, y′⟩. Hence ⟨y − y′, y − y′⟩ = ⟨y, y⟩ − ⟨y′, y′⟩ ≥ 0.
-- No square roots or principal angles are used.
-- Reference: A. K. Lenstra, H. W. Lenstra, L. Lovász, Math. Ann. 261 (1982), §1 (Gram–Schmidt as projection onto the
-- orthogonal complement of the span of the earlier vectors).
module Stuhler.Shrink {n} where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; inject₁; fromℕ; toℕ)
import Data.Fin.Properties as FP
import Data.Nat.Properties as ℕP
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_) renaming (_+_ to _+ℚ_; _-_ to _-ℚ_)
import Data.Rational.Properties as QP
open QP using (+-*-commutativeRing)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; subst)
open import Lattice.GramSchmidt +-*-commutativeRing
open import Stuhler.Rational using (division; anisotropic; self-nonneg)

V : Set
V = Fin n → ℚ

open Form (dot n)
open Orthogonalize division (dot n)

-- Gram–Schmidt vectors of a family orthogonal to w are orthogonal to w.
gs-orthogonal : ∀ {k} (b : Fin k → V) w → (∀ j → ⟨ b j , w ⟩ ≡ 0ℚ) → ∀ l → ⟨ gram-schmidt b l , w ⟩ ≡ 0ℚ
gs-orthogonal {zero} b w h ()
gs-orthogonal {suc k} b w h l with view l
... | old j = trans (cong (λ t → ⟨ t , w ⟩) (snoc-old star _ j)) (gs-orthogonal (λ i → b (inject₁ i)) w (λ i → h (inject₁ i)) j)
  where star = gram-schmidt (λ i → b (inject₁ i))
... | new = trans (cong (λ t → ⟨ t , w ⟩) (snoc-new star _))
    (trans (reduce-preserves star (b (fromℕ k)) w (gs-orthogonal (λ i → b (inject₁ i)) w (λ i → h (inject₁ i)))) (h (fromℕ k)))
  where star = gram-schmidt (λ i → b (inject₁ i))

private
  sub-self : ∀ (a b c d : ℚ) → b ≡ d → c ≡ d → (a -ℚ b) -ℚ (c -ℚ d) ≡ a -ℚ d
  sub-self a b c d refl refl = ring a b
    where ring : ∀ a b → (a -ℚ b) -ℚ (b -ℚ b) ≡ a -ℚ b
          ring = solve-∀

  from-diff : ∀ (a b : ℚ) → 0ℚ ≤ a -ℚ b → b ≤ a
  from-diff a b h = subst₂≤ (QP.+-identityˡ b) (ring a b) (QP.+-monoˡ-≤ b h)
    where ring : ∀ a b → (a -ℚ b) +ℚ b ≡ a
          ring = solve-∀
          subst₂≤ : ∀ {p q r s : ℚ} → p ≡ r → q ≡ s → p ≤ q → r ≤ s
          subst₂≤ refl refl x = x

shrink : ∀ {k k′} (b : Fin k → V) (b′ : Fin k′ → V) x →
  (∀ t → (∀ j → ⟨ b′ j , t ⟩ ≡ 0ℚ) → ∀ j → ⟨ b j , t ⟩ ≡ 0ℚ) →
  ⟨ reduce (gram-schmidt b′) x , reduce (gram-schmidt b′) x ⟩ ≤ ⟨ reduce (gram-schmidt b) x , reduce (gram-schmidt b) x ⟩
shrink {k} {k′} b b′ x cover = from-diff _ _ (subst (0ℚ ≤_) (sym dd) (self-nonneg d))
  where
  y = reduce (gram-schmidt b) x
  y′ = reduce (gram-schmidt b′) x
  d : V
  d = y ⊖ y′
  o′ : ∀ l → ⟨ gram-schmidt b′ l , y′ ⟩ ≡ 0ℚ
  o′ l = trans (symmetric (gram-schmidt b′ l) y′) (reduce-orthogonal (anisotropic n) (gram-schmidt b′) (orthogonal (anisotropic n) b′) x l)
  yb′ : ∀ j → ⟨ b′ j , y′ ⟩ ≡ 0ℚ
  yb′ j = input-orthogonal b′ j y′ (λ l _ → o′ l)
  yb : ∀ j → ⟨ b j , y′ ⟩ ≡ 0ℚ
  yb = cover y′ yb′
  ob : ∀ l → ⟨ gram-schmidt b l , y′ ⟩ ≡ 0ℚ
  ob = gs-orthogonal b y′ yb
  e1 : ⟨ y , y′ ⟩ ≡ ⟨ x , y′ ⟩
  e1 = reduce-preserves (gram-schmidt b) x y′ ob
  e2 : ⟨ y′ , y′ ⟩ ≡ ⟨ x , y′ ⟩
  e2 = reduce-preserves (gram-schmidt b′) x y′ o′
  e3 : ⟨ y′ , y ⟩ ≡ ⟨ y′ , y′ ⟩
  e3 = trans (symmetric y′ y) (trans e1 (sym e2))
  dd : ⟨ y , y ⟩ -ℚ ⟨ y′ , y′ ⟩ ≡ ⟨ d , d ⟩
  dd = sym (trans (subtract y y′ d)
       (trans (cong₂- (trans (symmetric y d) (trans (subtract y y′ y) refl)) (trans (symmetric y′ d) (subtract y y′ y′)))
              (sub-self ⟨ y , y ⟩ ⟨ y′ , y ⟩ ⟨ y , y′ ⟩ ⟨ y′ , y′ ⟩ e3 (trans (symmetric y y′) e3))))
    where cong₂- : ∀ {a a′ b b′ : ℚ} → a ≡ a′ → b ≡ b′ → a -ℚ b ≡ a′ -ℚ b′
          cong₂- refl refl = refl
