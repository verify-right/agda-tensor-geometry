{-# OPTIONS --safe --without-K #-}
-- The cumulative table of a nonnegative joint-grade table satisfies the Fréchet constraints.
--
-- Let r : ℕ → ℕ → ℤ vanish for i ≥ p and for j ≥ q, and let w r i j = rᵢⱼ − rᵢ₊₁ⱼ − rᵢⱼ₊₁ + rᵢ₊₁ⱼ₊₁ ≥ 0
-- (`Lattice.PairingMonotone.w`).  Then `frechet` gives `Lattice.Rearrangement.Frechet p q r`.
-- Proof. The column difference dᵢⱼ = rᵢⱼ − rᵢⱼ₊₁ satisfies dᵢⱼ = wᵢⱼ + dᵢ₊₁ⱼ, so dᵢⱼ ≥ 0 by downward induction on i;
-- hence r decreases along rows and columns and, being 0 at the far boundary, is ≥ 0.  The rectangle mass
-- Qᵢⱼ = r₀₀ − rᵢ₀ − r₀ⱼ + rᵢⱼ satisfies Qᵢ,ⱼ₊₁ − Qᵢⱼ = d₀ⱼ − dᵢⱼ = Σ_{i′<i} wᵢ′ⱼ ≥ 0 and Qᵢ₀ = 0, so Q ≥ 0.
module Lattice.RearrangementTable where

open import Data.Nat.Base using (ℕ; zero; suc) renaming (_≤_ to _≤ₙ_; _+_ to _+ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; _+_; _-_; _≤_; 0ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Lattice.PairingMonotone using (w)
open import Lattice.Rearrangement using (Frechet)

private
  ≤refl : ∀ {a b : ℤ} → a ≡ b → a ≤ b
  ≤refl = ZP.≤-reflexive

  dstep : ∀ a b c e → a - b ≡ (a - c - b + e) + (c - e)
  dstep = solve-∀

  ≤⇒nn : ∀ {a b : ℤ} → a ≤ b → 0ℤ ≤ b - a
  ≤⇒nn = ZP.i≤j⇒0≤j-i

  nn⇒≤ : ∀ {a b : ℤ} → 0ℤ ≤ b - a → a ≤ b
  nn⇒≤ = ZP.0≤i-j⇒j≤i

  split : ∀ (p i : ℕ) → p ≤ₙ i ⊎ suc i ≤ₙ p
  split p i with NP.<-cmp i p
  ... | tri< lt _ _ = inj₂ lt
  ... | tri≈ _ e _ = inj₁ (NP.≤-reflexive (sym e))
  ... | tri> _ _ gt = inj₁ (NP.<⇒≤ gt)

  zero-sub : ∀ {a b : ℤ} → a ≡ 0ℤ → b ≡ 0ℤ → 0ℤ ≤ a - b
  zero-sub e f = ≤refl (sym (trans (cong₂ _-_ e f) (ZP.+-inverseʳ 0ℤ)))

-- Column differences are nonnegative (downward induction on i from the far boundary).
module Col (p : ℕ) (r : ℕ → ℕ → ℤ) (zr : ∀ i j → p ≤ₙ i → r i j ≡ 0ℤ) (wnn : ∀ i j → 0ℤ ≤ w r i j) where

  d-nonneg : ∀ i j → 0ℤ ≤ r i j - r i (suc j)
  d-nonneg i j = go p i (NP.m≤n+m p i)
    where
    go : ∀ n i → p ≤ₙ i +ₙ n → 0ℤ ≤ r i j - r i (suc j)
    go n i h with split p i
    ... | inj₁ pi = zero-sub (zr i j pi) (zr i (suc j) pi)
    go zero i h | inj₂ lt = ⊥-elim (NP.1+n≰n (NP.≤-trans lt (NP.≤-trans h (NP.≤-reflexive (NP.+-identityʳ i)))))
    go (suc n) i h | inj₂ lt =
      subst (0ℤ ≤_) (sym (dstep (r i j) (r i (suc j)) (r (suc i) j) (r (suc i) (suc j))))
        (ZP.≤-trans (≤refl (sym (ZP.+-identityˡ 0ℤ))) (ZP.+-mono-≤ (wnn i j) (go n (suc i) (NP.≤-trans h (NP.≤-reflexive (NP.+-suc i n))))))

  -- r decreases along each row.
  row-mono : ∀ i j → r i (suc j) ≤ r i j
  row-mono i j = nn⇒≤ (d-nonneg i j)

  ≤row : ∀ i j → r i j ≤ r i 0
  ≤row i zero = ZP.≤-refl
  ≤row i (suc j) = ZP.≤-trans (row-mono i j) (≤row i j)

module Full (p q : ℕ) (r : ℕ → ℕ → ℤ)
  (zr : ∀ i j → p ≤ₙ i → r i j ≡ 0ℤ) (zc : ∀ i j → q ≤ₙ j → r i j ≡ 0ℤ)
  (wnn : ∀ i j → 0ℤ ≤ w r i j) where

  open Col p r zr wnn using (d-nonneg; row-mono; ≤row)

  private
    rT : ℕ → ℕ → ℤ
    rT i j = r j i
    wT : ∀ i j → 0ℤ ≤ w rT i j
    wT i j = subst (0ℤ ≤_) (sym (flip (r j i) (r (suc j) i) (r j (suc i)) (r (suc j) (suc i)))) (wnn j i)
      where flip : ∀ a b c e → (a - c - b + e) ≡ (a - b - c + e)
            flip = solve-∀
  open Col q rT (λ i j h → zc j i h) wT using () renaming (≤row to ≤col′)

  nonneg : ∀ i j → 0ℤ ≤ r i j
  nonneg i j = go q j (NP.m≤n+m q j)
    where
    go : ∀ n j → q ≤ₙ j +ₙ n → 0ℤ ≤ r i j
    go n j h with split q j
    ... | inj₁ qj = ≤refl (sym (zc i j qj))
    go zero j h | inj₂ lt = ⊥-elim (NP.1+n≰n (NP.≤-trans lt (NP.≤-trans h (NP.≤-reflexive (NP.+-identityʳ j)))))
    go (suc n) j h | inj₂ lt =
      ZP.≤-trans (go n (suc j) (NP.≤-trans h (NP.≤-reflexive (NP.+-suc j n)))) (row-mono i j)

  ≤col : ∀ i j → r i j ≤ r 0 j
  ≤col i j = ≤col′ j i

  -- dᵢⱼ ≤ d₀ⱼ
  d-anti : ∀ i j → r i j - r i (suc j) ≤ r 0 j - r 0 (suc j)
  d-anti zero j = ZP.≤-refl
  d-anti (suc i) j = ZP.≤-trans (nn⇒≤ (subst (0ℤ ≤_) (sym (diff (r i j) (r i (suc j)) (r (suc i) j) (r (suc i) (suc j)))) (wnn i j))) (d-anti i j)
    where diff : ∀ a b c e → (a - b) - (c - e) ≡ a - c - b + e
          diff = solve-∀

  lowerB : ∀ i j → r i 0 + r 0 j - r 0 0 ≤ r i j
  lowerB i zero = ≤refl (cancel (r i 0) (r 0 0))
    where cancel : ∀ x a → x + a - a ≡ x
          cancel = solve-∀
  lowerB i (suc j) = nn⇒≤ (subst (0ℤ ≤_)
      (sym (comb (r i j) (r i (suc j)) (r 0 j) (r 0 (suc j)) (r i 0) (r 0 0)))
      (ZP.≤-trans (≤refl (sym (ZP.+-identityˡ 0ℤ))) (ZP.+-mono-≤ (≤⇒nn (lowerB i j)) (≤⇒nn (d-anti i j)))))
    where
    comb : ∀ a b c e x y → b - (x + e - y) ≡ (a - (x + c - y)) + ((c - e) - (a - b))
    comb = solve-∀

  frechet : Frechet p q r
  frechet = record
    { nonneg = nonneg ; ≤row = ≤row ; ≤col = ≤col ; lowerB = lowerB
    ; farRow = λ j → zr p j NP.≤-refl ; farCol = λ i → zc i q NP.≤-refl }
