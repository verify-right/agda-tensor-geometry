{-# OPTIONS --safe --without-K #-}
-- Sorting a finite family of natural numbers by an index bijection.
--
-- For w : Fin R → ℕ, `sorting w` gives a nondecreasing e : ℕ → ℕ and mutually inverse bijections
-- pos, rank : Fin R → Fin R with w a = e (rank a) (hence e x = w (pos x)): e lists the values of w in order.
-- The construction is selection sort: put an index of a minimum first and sort the remaining indices
-- (`punchIn`) recursively. `e` is made nondecreasing on all of ℕ by taking the maximum with the minimum value.
-- Used to compare sums of values over injective selections with the sum of the smallest values, see
-- `Algebra.MonomialMinors`.
module Fin.SelectionSort where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _⊔_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as Fin using (Fin; toℕ; punchIn; punchOut)
import Data.Fin.Properties as FP
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl)

record Sorting {R : ℕ} (w : Fin R → ℕ) : Set where
  field
    e : ℕ → ℕ
    mono : ∀ {a b} → a ≤ b → e a ≤ e b
    pos rank : Fin R → Fin R
    pos-rank : ∀ a → pos (rank a) ≡ a
    rank-pos : ∀ x → rank (pos x) ≡ x
    w-rank : ∀ a → w a ≡ e (toℕ (rank a))
open Sorting public

-- Pointwise equal weights have the same sorting.
sorting-cong : ∀ {R} {w w′ : Fin R → ℕ} → (∀ a → w a ≡ w′ a) → Sorting w → Sorting w′
sorting-cong eq S = record
  { e = e S ; mono = mono S ; pos = pos S ; rank = rank S ; pos-rank = pos-rank S ; rank-pos = rank-pos S
  ; w-rank = λ a → P.trans (P.sym (eq a)) (w-rank S a) }

-- An index of a minimum value.
argmin : ∀ {R} (w : Fin (suc R) → ℕ) → Σ (Fin (suc R)) (λ a → ∀ b → w a ≤ w b)
argmin {zero} w = Fin.zero , λ { Fin.zero → ℕP.≤-refl }
argmin {suc R} w = pick (argmin (λ b → w (Fin.suc b)))
  where
  pick : Σ (Fin (suc R)) (λ b → ∀ c → w (Fin.suc b) ≤ w (Fin.suc c)) → Σ (Fin (suc (suc R))) (λ a → ∀ b → w a ≤ w b)
  pick (b , hb) with ℕP.≤-total (w Fin.zero) (w (Fin.suc b))
  ... | inj₁ le = Fin.zero , λ { Fin.zero → ℕP.≤-refl ; (Fin.suc c) → ℕP.≤-trans le (hb c) }
  ... | inj₂ ge = Fin.suc b , λ { Fin.zero → ge ; (Fin.suc c) → hb c }

-- Sorting the indices other than a₀ and putting a₀ first.
module _ {R} (w : Fin (suc R) → ℕ) (a₀ : Fin (suc R)) (min : ∀ b → w a₀ ≤ w b) (S : Sorting (λ x → w (punchIn a₀ x))) where
  private
    module S = Sorting S

  ext : ℕ → ℕ
  ext zero = w a₀
  ext (suc i) = S.e i ⊔ w a₀

  rank′ : (y : Fin (suc R)) → Dec (a₀ ≡ y) → Fin (suc R)
  rank′ y (yes _) = Fin.zero
  rank′ y (no ne) = Fin.suc (S.rank (punchOut ne))

  rk : Fin (suc R) → Fin (suc R)
  rk y = rank′ y (a₀ FP.≟ y)

  ps : Fin (suc R) → Fin (suc R)
  ps Fin.zero = a₀
  ps (Fin.suc x) = punchIn a₀ (S.pos x)

  rk-a₀ : rk a₀ ≡ Fin.zero
  rk-a₀ with a₀ FP.≟ a₀
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  rk-punchIn : ∀ q → rk (punchIn a₀ q) ≡ Fin.suc (S.rank q)
  rk-punchIn q with a₀ FP.≟ punchIn a₀ q
  ... | yes eq = ⊥-elim (FP.punchInᵢ≢i a₀ q (P.sym eq))
  ... | no ne = P.cong (λ z → Fin.suc (S.rank z))
    (P.trans (FP.punchOut-cong a₀ {i≢j = ne} {i≢k = λ eq → FP.punchInᵢ≢i a₀ q (P.sym eq)} refl) (FP.punchOut-punchIn a₀))

  ext-mono : ∀ {a b} → a ≤ b → ext a ≤ ext b
  ext-mono {zero} {zero} le = ℕP.≤-refl
  ext-mono {zero} {suc b} le = ℕP.m≤n⊔m (S.e b) (w a₀)
  ext-mono {suc a} {suc b} (s≤s le) = ℕP.⊔-mono-≤ (S.mono le) ℕP.≤-refl

  ps-rank′ : ∀ y d → ps (rank′ y d) ≡ y
  ps-rank′ y (yes eq) = eq
  ps-rank′ y (no ne) = P.trans (P.cong (punchIn a₀) (S.pos-rank (punchOut ne))) (FP.punchIn-punchOut ne)

  rk-ps : ∀ x → rk (ps x) ≡ x
  rk-ps Fin.zero = rk-a₀
  rk-ps (Fin.suc z) = P.trans (rk-punchIn (S.pos z)) (P.cong Fin.suc (S.rank-pos z))

  w-rank′ : ∀ y d → w y ≡ ext (toℕ (rank′ y d))
  w-rank′ y (yes eq) = P.cong w (P.sym eq)
  w-rank′ y (no ne) = P.trans E (P.sym (ℕP.m≥n⇒m⊔n≡m (P.subst (w a₀ ≤_) E (min y))))
    where
    E : w y ≡ S.e (toℕ (S.rank (punchOut ne)))
    E = P.trans (P.cong w (P.sym (FP.punchIn-punchOut ne))) (S.w-rank (punchOut ne))

  sorting-step : Sorting w
  sorting-step = record
    { e = ext ; mono = ext-mono ; pos = ps ; rank = rk
    ; pos-rank = λ y → ps-rank′ y (a₀ FP.≟ y)
    ; rank-pos = rk-ps
    ; w-rank = λ y → w-rank′ y (a₀ FP.≟ y) }

sorting : ∀ {R} (w : Fin R → ℕ) → Sorting w
sorting {zero} w = record { e = λ _ → 0 ; mono = λ _ → ℕP.≤-refl ; pos = λ () ; rank = λ () ; pos-rank = λ () ; rank-pos = λ () ; w-rank = λ () }
sorting {suc R} w = sorting-step w (proj₁ m) (proj₂ m) (sorting (λ x → w (punchIn (proj₁ m) x)))
  where m = argmin w
