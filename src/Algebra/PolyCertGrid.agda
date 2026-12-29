{-# OPTIONS --safe --without-K #-}
-- One cut of a certificate subdivision, and the dimension-1 grid with two intervals.
--
-- The cut f = xᵢ − nat a splits Γ into Γ ∪ {f} and Γ ∪ {−f}.  The right child
-- carries the row nat a − xᵢ, because −(xᵢ − nat a) ≈ nat a − xᵢ.  Two refuting
-- leaves reduce by `PolyCertCone.cut-elim`.  The merge is not re-proved.
-- A tree with those two children is the b = 2 subdivision in one variable.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, "P3 extension" (grid; eliminate one cut).
module Algebra.PolyCertGrid where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.PolyCertCone using (Cone; Ref; cut-elim; _+row_; new)
open import Algebra.PolyCertTree using (Tree; leaf; cut; run; leaves)
open import Algebra.StrassenPreorder using (natCast)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Sum.Base using (_⊎_; inj₂)
open import Relation.Binary.PropositionalEquality.Core as P using (_≡_)

module _ {c ℓ p} (K : CommutativeRing c ℓ) {I : Set}
         (xv : I → CommutativeRing.Carrier K) (Pt : Set p) where
  open CommutativeRing K
  open import Algebra.Properties.Ring ring using (-‿anti-homo-+; -‿involutive)
  open import Relation.Binary.Reasoning.Setoid setoid
  private
    nat = natCast commutativeSemiring

  -- −(x − nat a) ≈ nat a − x, so the right child of the cut x − nat a has that row.
  cut-neg : ∀ x a → - (x - nat a) ≈ nat a - x
  cut-neg x a = begin
    - (x - nat a)      ≈⟨ -‿anti-homo-+ x (- nat a) ⟩
    - (- nat a) + - x  ≈⟨ +-congʳ (-‿involutive (nat a)) ⟩
    nat a - x          ∎

  left-row : ∀ {Γ i a} → (_+row_ K xv Γ (xv i - nat a)) (xv i - nat a)
  left-row = new refl

  right-row : ∀ {Γ i a} → (_+row_ K xv Γ (- (xv i - nat a))) (nat a - xv i)
  right-row {i = i} {a = a} = new (sym (cut-neg (xv i) a))

  -- One cut.  The children are the two sides; elimination is `cut-elim`.
  one-cut : ∀ {Γ} f →
            Tree K xv Pt (_+row_ K xv Γ f) →
            Tree K xv Pt (_+row_ K xv Γ (- f)) →
            Tree K xv Pt Γ
  one-cut f t₁ t₂ = cut f t₁ t₂

  one-elim : ∀ {Γ} (low : ∀ i → Cone K xv Γ (xv i - 1#)) {f} →
             Ref K xv (_+row_ K xv Γ f) →
             Ref K xv (_+row_ K xv Γ (- f)) →
             Ref K xv Γ
  one-elim low r₁ r₂ = cut-elim K xv low r₁ r₂

  -- Running two refuting leaves is the one-step elimination.
  two-run : ∀ {Γ} (low : ∀ i → Cone K xv Γ (xv i - 1#)) {f}
              (r₁ : Ref K xv (_+row_ K xv Γ f))
              (r₂ : Ref K xv (_+row_ K xv Γ (- f))) →
            run K xv Pt low (cut f (leaf (inj₂ r₁)) (leaf (inj₂ r₂)))
              ≡ inj₂ (cut-elim K xv low r₁ r₂)
  two-run low r₁ r₂ = P.refl

  -- Dimension 1, b = 2: one threshold nat a on the variable xᵢ.
  dim1-b2 : ∀ {Γ} i a →
            Tree K xv Pt (_+row_ K xv Γ (xv i - nat a)) →
            Tree K xv Pt (_+row_ K xv Γ (- (xv i - nat a))) →
            Tree K xv Pt Γ
  dim1-b2 i a t₁ t₂ = one-cut (xv i - nat a) t₁ t₂

  dim1-b2-elim : ∀ {Γ} (low : ∀ i → Cone K xv Γ (xv i - 1#)) i a
                   (r₁ : Ref K xv (_+row_ K xv Γ (xv i - nat a)))
                   (r₂ : Ref K xv (_+row_ K xv Γ (- (xv i - nat a)))) →
                 run K xv Pt low (dim1-b2 i a (leaf (inj₂ r₁)) (leaf (inj₂ r₂)))
                   ≡ inj₂ (one-elim low r₁ r₂)
  dim1-b2-elim low i a r₁ r₂ = P.refl

  -- Two leaves.  `1 + 1` is 2.
  dim1-b2-leaves : ∀ {Γ} i a
                     (t₁ : Tree K xv Pt (_+row_ K xv Γ (xv i - nat a)))
                     (t₂ : Tree K xv Pt (_+row_ K xv Γ (- (xv i - nat a)))) →
                   leaves K xv Pt (dim1-b2 i a t₁ t₂) ≡
                   leaves K xv Pt t₁ ℕ.+ leaves K xv Pt t₂
  dim1-b2-leaves i a t₁ t₂ = P.refl
