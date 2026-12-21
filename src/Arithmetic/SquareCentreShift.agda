{-# OPTIONS --safe --without-K #-}
-- The centre polynomial after the two diagonal monomials.
--
-- Write L = ω · ε^a and R = ω′ · ε^b. At degree t the coefficient of
-- L · O · R is the sum over labels g, g′ of ω · ω′ · amplitude(g, g′)
-- when deg(g, g′) + a + b = t, and zero for every other pair. The two
-- monomial shifts of SquareMonomialShift supply the residual degree, and
-- Centre.coefficient supplies the double sum. One total-degree test
-- replaces the two separate comparisons. The sums over nodes that build
-- the diagonal weights are not opened.
--
-- The list product is the commutative ring of Polynomial.ListRing.
-- Eto, Theorem 7.8, the centre after the two diagonal factors.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareCentreShift {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero; _+_; +-assoc; +-comm)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; _+_; _∸_; _<_; _≤_)
open import Data.Nat.Properties using
  ( ≤-trans; ≤-reflexive; <⇒≱; ≰⇒>; +-assoc; +-comm; _≟_; _≤?_
  ; m≤m+n; m≤n+m; m+n≤o⇒m≤o∸n; m+n∸n≡m; m+n∸m≡n; m∸n+n≡m
  ; ∸-+-assoc; ∸-monoˡ-< )
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (sum; sum-cong-≋; sum-zero; *-distribˡ-sum)
open import Polynomial.ListRing R using
  (Poly; coeff; _*ₚ_; _≈ₚ_; ≈-trans)
  renaming (*-assoc to *-assocₚ; *-comm to *-commₚ; *-congʳ to *-congʳₚ)
open import Arithmetic.SquareWeights R using (Weight)
open import Arithmetic.SquareCentrePolynomial R using (monomial; module Centre)
open import Arithmetic.SquareMonomialShift R using (below; carry)

module Shift {q : ℕ} (w : Weight (Fin q × Fin q)) (ℓ m leftW rightW : Carrier)
  (a b : ℕ) where

  open Centre w ℓ m renaming (coefficient to centre-at)

  leftPoly rightPoly : Poly
  leftPoly = monomial leftW a
  rightPoly = monomial rightW b

  -- (ω · ε^a) · O · (ω′ · ε^b).
  shifted : Poly
  shifted = (leftPoly *ₚ centrePoly) *ₚ rightPoly

  n : ℕ
  n = a + b

  total : Fin q → Fin q → ℕ
  total g g′ = deg g g′ + a + b

  -- One test: the pair contributes exactly when its degree meets t.
  piece : Fin q → Fin q → ℕ → Carrier
  piece g g′ t with total g g′ ≟ t
  ... | yes _ = leftW * rightW * amplitude g g′
  ... | no _  = 0#

  private
    mid : Poly
    mid = rightPoly *ₚ centrePoly

    arranged : shifted ≈ₚ (leftPoly *ₚ mid)
    arranged = ≈-trans (*-assocₚ leftPoly centrePoly rightPoly)
      (*-congʳₚ leftPoly (*-commₚ centrePoly rightPoly))

    piece-zero : ∀ g g′ {t} → t < n → piece g g′ t ≈ 0#
    piece-zero g g′ {t} t<n with total g g′ ≟ t
    ... | yes eq = ⊥-elim (clash eq)
      where
      clash : total g g′ ≡ t → ⊥
      clash eq′ = <⇒≱ t<n (≤-trans (m≤n+m n (deg g g′))
        (≤-reflexive (PE.trans (PE.sym (+-assoc (deg g g′) a b)) eq′)))
    ... | no _ = refl

    sums-zero : ∀ {t} → t < n → sum {q} (λ g → sum {q} (λ g′ → piece g g′ t)) ≈ 0#
    sums-zero {t} t<n =
      trans (sum-cong-≋ {q} (λ g →
        trans (sum-cong-≋ {q} (λ g′ → piece-zero g g′ t<n)) (sum-zero q)))
            (sum-zero q)

    under-coeff : ∀ {t} → t < n → coeff shifted t ≈ 0#
    under-coeff {t} t<n = split (a ≤? t)
      where
      at-mid : coeff shifted t ≈ coeff (leftPoly *ₚ mid) t
      at-mid = _≈ₚ_.at arranged t
      split : Dec (a ≤ t) → coeff shifted t ≈ 0#
      split (no a≰t) =
        trans at-mid (below leftW a mid t (≰⇒> a≰t))
      split (yes a≤t) =
        trans at-mid (trans (carry leftW a mid t a≤t) (trans (*-cong refl gone) (zeroʳ leftW)))
        where
        gap : t ∸ a < b
        gap = PE.subst (λ k → t ∸ a < k) (m+n∸m≡n a b) (∸-monoˡ-< t<n a≤t)
        gone : coeff mid (t ∸ a) ≈ 0#
        gone = below rightW b centrePoly (t ∸ a) gap

    scale : ∀ {t} → n ≤ t → ∀ g g′ →
      leftW * rightW * term g g′ (t ∸ n) ≈ piece g g′ t
    scale {t} n≤t g g′ with deg g g′ ≟ (t ∸ n) | total g g′ ≟ t
    ... | yes deq | yes _ = refl
    ... | yes deq | no ne = ⊥-elim (ne joined)
      where
      joined : total g g′ ≡ t
      joined = PE.trans (+-assoc (deg g g′) a b)
        (PE.trans (PE.cong (_+ n) deq) (m∸n+n≡m n≤t))
    ... | no dne | yes teq = ⊥-elim (dne split)
      where
      split : deg g g′ ≡ t ∸ n
      split = PE.trans (PE.sym (m+n∸n≡m (deg g g′) n))
        (PE.cong (_∸ n) (PE.trans (PE.sym (+-assoc (deg g g′) a b)) teq))
    ... | no _ | no _ = zeroʳ (leftW * rightW)

    above : ∀ {t} → n ≤ t →
      coeff shifted t ≈ sum {q} (λ g → sum {q} (λ g′ → piece g g′ t))
    above {t} n≤t = begin
      coeff shifted t
        ≈⟨ _≈ₚ_.at arranged t ⟩
      coeff (leftPoly *ₚ mid) t
        ≈⟨ carry leftW a mid t (≤-trans (m≤m+n a b) n≤t) ⟩
      leftW * coeff mid (t ∸ a)
        ≈⟨ *-cong refl (carry rightW b centrePoly (t ∸ a) b≤) ⟩
      leftW * (rightW * coeff centrePoly ((t ∸ a) ∸ b))
        ≈⟨ pushed ⟩
      leftW * (rightW * coeff centrePoly (t ∸ n))
        ≈⟨ sym (*-assoc leftW rightW (coeff centrePoly (t ∸ n))) ⟩
      (leftW * rightW) * coeff centrePoly (t ∸ n)
        ≈⟨ *-cong refl (centre-at (t ∸ n)) ⟩
      (leftW * rightW) * sum {q} (λ g → sum {q} (λ g′ → term g g′ (t ∸ n)))
        ≈⟨ *-distribˡ-sum {q} (leftW * rightW) _ ⟩
      sum {q} (λ g → (leftW * rightW) * sum {q} (λ g′ → term g g′ (t ∸ n)))
        ≈⟨ sum-cong-≋ {q} (λ g → *-distribˡ-sum {q} (leftW * rightW) _) ⟩
      sum {q} (λ g → sum {q} (λ g′ → leftW * rightW * term g g′ (t ∸ n)))
        ≈⟨ sum-cong-≋ {q} (λ g → sum-cong-≋ {q} (λ g′ → scale n≤t g g′)) ⟩
      sum {q} (λ g → sum {q} (λ g′ → piece g g′ t)) ∎
      where
      b≤ : b ≤ t ∸ a
      b≤ = m+n≤o⇒m≤o∸n b (≤-trans (≤-reflexive (PE.sym (+-comm a b))) n≤t)
      pushed : leftW * (rightW * coeff centrePoly ((t ∸ a) ∸ b)) ≈
               leftW * (rightW * coeff centrePoly (t ∸ n))
      pushed rewrite ∸-+-assoc t a b = refl

  -- The double sum uses one total-degree test.
  coefficient : ∀ t →
    coeff shifted t ≈ sum {q} (λ g → sum {q} (λ g′ → piece g g′ t))
  coefficient t with n ≤? t
  ... | yes le = above le
  ... | no nle = trans (under-coeff (≰⇒> nle)) (sym (sums-zero (≰⇒> nle)))
