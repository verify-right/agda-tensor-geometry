{-# OPTIONS --safe --without-K #-}
-- Pascal regrouping, part 2: the sum of a Pascal row is the next word-tree stage.
--   Gₙ₊₁ = ⊕ⱼ Gₙ₊₁,ⱼ  ≈  X ⊗ Gₙ ⊕ X′ ⊗ Gₙ.
-- The interleaving X′t₀ ⊕ (Xt₀ ⊕ X′t₁) ⊕ … is not permuted n-arily.  Induction on the row uses
-- only associativity, commutativity and ⊗-distributivity of one pair of stages per step.
module Arithmetic.DyadicRestrictionPascal2 where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestrictionCoc
open import Arithmetic.DyadicRestrictionAssoc using (SelRestricts-assoc)
open import Arithmetic.DyadicRestrictionDirectLemmas
  using (SelRestricts-direct-comm; SelRestricts-assoc-rev; SelRestricts-kron-direct-right; SelRestricts-direct-kron-right)
open import Arithmetic.DyadicRestrictionPowerDirect using (Dist; end; leg; shG; shH; zG; zH; zS; shK′)
open import Arithmetic.DyadicRestrictionPowerDirect2 using (Stage; stage; stepStage; tower; SelRestricts-kron-right; power-to-tower; tower-to-power)
open Stage
open import Arithmetic.DyadicRestrictionPascal
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (kron; direct; power)

------------------------------------------------------------------------
-- Stages up to two-way selection restriction.

infix 4 _≈ₛ_
record _≈ₛ_ {ds es} (A B : Stage ds es) : Set where
  constructor _,,_
  field
    fwd : SelRestricts (tens A) (tens B)
    bwd : SelRestricts (tens B) (tens A)
open _≈ₛ_

-- A record, not a product: its parameters are then recovered from its type.

≈ₛ-refl : ∀ {ds es} (A : Stage ds es) → A ≈ₛ A
≈ₛ-refl A = SelRestricts-refl _ ,, SelRestricts-refl _

≈ₛ-sym : ∀ {ds es} {A B : Stage ds es} → A ≈ₛ B → B ≈ₛ A
≈ₛ-sym (f ,, g) = g ,, f

≈ₛ-trans : ∀ {ds es} {A B C : Stage ds es} → A ≈ₛ B → B ≈ₛ C → A ≈ₛ C
≈ₛ-trans (f ,, g) (f′ ,, g′) = SelRestricts-trans f f′ ,, SelRestricts-trans g′ g

⊕ₛ-cong : ∀ {ds es} {A A′ B B′ : Stage ds es} → A ≈ₛ A′ → B ≈ₛ B′ → A ⊕ₛ B ≈ₛ A′ ⊕ₛ B′
⊕ₛ-cong {A = stage _ D _} {stage _ D′ _} {stage _ E _} {stage _ E′ _} (f ,, g) (f′ ,, g′) =
  SelRestricts-direct (zSum D E) (zSum D′ E′) f f′ ,, SelRestricts-direct (zSum D′ E′) (zSum D E) g g′

⊕ₛ-comm : ∀ {ds es} (A B : Stage ds es) → A ⊕ₛ B ≈ₛ B ⊕ₛ A
⊕ₛ-comm (stage _ D S) (stage _ E T) =
  SelRestricts-direct-comm (zSum D E) (zSum E D) S T ,, SelRestricts-direct-comm (zSum E D) (zSum D E) T S

⊕ₛ-assoc : ∀ {ds es} (A B C : Stage ds es) → (A ⊕ₛ B) ⊕ₛ C ≈ₛ A ⊕ₛ (B ⊕ₛ C)
⊕ₛ-assoc (stage _ D S) (stage _ E T) (stage _ F U) =
  SelRestricts-assoc-rev (zSum D E) (zSum (sD D E) F) (zSum E F) (zSum D (sD E F)) S T U ,,
  SelRestricts-assoc (zSum D E) (zSum (sD D E) F) (zSum E F) (zSum D (sD E F)) S T U

-- a ⊕ (b ⊕ (c ⊕ d)) ≈ (a ⊕ c) ⊕ (b ⊕ d)
shuffle : ∀ {ds es} (a b c d : Stage ds es) → a ⊕ₛ (b ⊕ₛ (c ⊕ₛ d)) ≈ₛ (a ⊕ₛ c) ⊕ₛ (b ⊕ₛ d)
shuffle a b c d = ≈ₛ-trans {B = a ⊕ₛ (c ⊕ₛ (b ⊕ₛ d))} inner (≈ₛ-sym (⊕ₛ-assoc a c (b ⊕ₛ d)))
  where
  mid : b ⊕ₛ (c ⊕ₛ d) ≈ₛ c ⊕ₛ (b ⊕ₛ d)
  mid = ≈ₛ-trans {B = (b ⊕ₛ c) ⊕ₛ d} (≈ₛ-sym (⊕ₛ-assoc b c d))
        (≈ₛ-trans {B = (c ⊕ₛ b) ⊕ₛ d} (⊕ₛ-cong (⊕ₛ-comm b c) (≈ₛ-refl d)) (⊕ₛ-assoc c b d))
  inner : a ⊕ₛ (b ⊕ₛ (c ⊕ₛ d)) ≈ₛ a ⊕ₛ (c ⊕ₛ (b ⊕ₛ d))
  inner = ⊕ₛ-cong (≈ₛ-refl a) mid

------------------------------------------------------------------------
-- ⊗ distributes over ⊕ on stages.  Both stages have independent leg sizes of equal rank,
-- so they carry a `Dist` over the leg sizes of X.

dist3 : ∀ {ds es p q} → Dist ds es p → Dist ds es q → Dist p q ds
dist3 end end = end
dist3 (leg D) (leg E) = leg (dist3 D E)

dist3′ : ∀ {ds es p q} → Dist ds es p → Dist ds es q → Dist p q es
dist3′ end end = end
dist3′ (leg D) (leg E) = leg (dist3′ D E)

kronL-⊕ : ∀ {ds es} (X : Tensor ds) (X′ : Tensor es) (A B : Stage ds es) →
  kronL X X′ (A ⊕ₛ B) ≈ₛ kronL X X′ A ⊕ₛ kronL X X′ B
kronL-⊕ X X′ (stage _ D S) (stage _ E T) =
  SelRestricts-kron-direct-right (dist3 D E) (zSum D E) (zG (sD D E)) (zG D) (zG E) (zSum (gD D) (gD E)) X S T ,,
  SelRestricts-direct-kron-right (dist3 D E) (zSum D E) (zG (sD D E)) (zG D) (zG E) (zSum (gD D) (gD E)) X S T

kronR-⊕ : ∀ {ds es} (X : Tensor ds) (X′ : Tensor es) (A B : Stage ds es) →
  kronR X X′ (A ⊕ₛ B) ≈ₛ kronR X X′ A ⊕ₛ kronR X X′ B
kronR-⊕ X X′ (stage _ D S) (stage _ E T) =
  SelRestricts-kron-direct-right (dist3′ D E) (zSum D E) (zH (sD D E)) (zH D) (zH E) (zSum (hD D) (hD E)) X′ S T ,,
  SelRestricts-direct-kron-right (dist3′ D E) (zSum D E) (zH (sD D E)) (zH D) (zH E) (zSum (hD D) (hD E)) X′ S T

------------------------------------------------------------------------
-- The Pascal step.

sumC-⊕ : ∀ {ds es n} (a h : Stage ds es) (rest : Vec (Stage ds es) n) → sumC (a ⊕ₛ h) rest ≈ₛ a ⊕ₛ sumC h rest
sumC-⊕ a h []       = ≈ₛ-refl _
sumC-⊕ a h (u ∷ us) = ⊕ₛ-assoc a h (sumC u us)

ins-sum : ∀ {ds es n} (X : Tensor ds) (X′ : Tensor es) (t : Stage ds es) (v : Vec (Stage ds es) (suc n)) →
  sumV (ins X X′ t v) ≈ₛ kronR X X′ t ⊕ₛ (kronL X X′ t ⊕ₛ sumV v)
ins-sum X X′ t (h ∷ rest) = ⊕ₛ-cong (≈ₛ-refl _) (sumC-⊕ (kronL X X′ t) h rest)

pascal-sum : ∀ {ds es n} (X : Tensor ds) (X′ : Tensor es) (r : Vec (Stage ds es) (suc n)) →
  sumV (pascal X X′ r) ≈ₛ kronR X X′ (sumV r) ⊕ₛ kronL X X′ (sumV r)
pascal-sum X X′ (t ∷ []) = ≈ₛ-refl _
pascal-sum X X′ (t ∷ r@(u ∷ us)) =
  ≈ₛ-trans (ins-sum X X′ t (pascal X X′ r))
  (≈ₛ-trans (⊕ₛ-cong (≈ₛ-refl _) (⊕ₛ-cong (≈ₛ-refl _) (pascal-sum X X′ r)))
  (≈ₛ-trans (shuffle (kronR X X′ t) (kronL X X′ t) (kronR X X′ (sumV r)) (kronL X X′ (sumV r)))
            (⊕ₛ-cong (≈ₛ-sym (kronR-⊕ X X′ t (sumV r))) (≈ₛ-sym (kronL-⊕ X X′ t (sumV r))))))

------------------------------------------------------------------------
-- Gₙ ≈ Tₙ.

kronL-cong : ∀ {ds es} (X : Tensor ds) (X′ : Tensor es) {A B : Stage ds es} → A ≈ₛ B → kronL X X′ A ≈ₛ kronL X X′ B
kronL-cong X X′ {stage _ D _} {stage _ E _} (f ,, g) =
  SelRestricts-kron-right (zG D) (zG E) X f ,, SelRestricts-kron-right (zG E) (zG D) X g

kronR-cong : ∀ {ds es} (X : Tensor ds) (X′ : Tensor es) {A B : Stage ds es} → A ≈ₛ B → kronR X X′ A ≈ₛ kronR X X′ B
kronR-cong X X′ {stage _ D _} {stage _ E _} (f ,, g) =
  SelRestricts-kron-right (zH D) (zH E) X′ f ,, SelRestricts-kron-right (zH E) (zH D) X′ g

-- the word-tree step is  X ⊗ – ⊕ X′ ⊗ –
step≈ : ∀ {ds es} (X : Tensor ds) (X′ : Tensor es) (A : Stage ds es) → stepStage X X′ A ≈ₛ kronL X X′ A ⊕ₛ kronR X X′ A
step≈ X X′ (stage _ D S) =
  SelRestricts-direct (zS D) (zSum (gD D) (hD D)) (SelRestricts-refl _) (SelRestricts-refl _) ,,
  SelRestricts-direct (zSum (gD D) (hD D)) (zS D) (SelRestricts-refl _) (SelRestricts-refl _)

G≈tower : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) (n : ℕ) →
  G z X X′ n ≈ₛ tower z X X′ n
G≈tower z X X′ zero    = ≈ₛ-refl _
G≈tower z X X′ (suc n) =
  ≈ₛ-trans (pascal-sum X X′ (row z X X′ n))
  (≈ₛ-trans (⊕ₛ-comm (kronR X X′ (G z X X′ n)) (kronL X X′ (G z X X′ n)))
  (≈ₛ-trans (⊕ₛ-cong (kronL-cong X X′ (G≈tower z X X′ n)) (kronR-cong X X′ (G≈tower z X X′ n)))
            (≈ₛ-sym (step≈ X X′ (tower z X X′ n)))))

-- (X ⊕ X′)ⁿ ⪰ Gₙ ⪰ (X ⊕ X′)ⁿ
power-to-G : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) (n : ℕ) →
  SelRestricts (power (direct z X X′) n) (tens (G z X X′ n))
power-to-G z X X′ n = SelRestricts-trans (power-to-tower z X X′ n) (bwd (G≈tower z X X′ n))

G-to-power : ∀ {ds es fs} (z : Zip _+ₙ_ ds es fs) (X : Tensor ds) (X′ : Tensor es) (n : ℕ) →
  SelRestricts (tens (G z X X′ n)) (power (direct z X X′) n)
G-to-power z X X′ n = SelRestricts-trans (fwd (G≈tower z X X′ n)) (tower-to-power z X X′ n)
