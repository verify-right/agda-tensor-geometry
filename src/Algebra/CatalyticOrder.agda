{-# OPTIONS --safe --without-K #-}
-- Catalytic order from a power inequality, in a commutative semiring with a monotone preorder.
--
-- Let ≳ be a preorder on a commutative semiring that contains ≈ and is monotone for + and *
-- (a restriction order on tensors up to equivalence is the intended model; `x ≳ y` reads
-- "x restricts to y").  Indices are shifted so that the exponent is positive: `catalyst x y n` is
--     C = Σ_{i ≤ n} x^i · y^(n-i)    (n+1 summands, C₀ = 1, C_{n+1} = x^(n+1) + y · C_n).
-- If x^(n+1) ≳ y^(n+1) then  x · C ≳ y · C                (`power-catalyst`).
-- No cancellation is used: x·C ≈ M + x^(n+1) and y·C ≈ M + y^(n+1) for one common M (`split-catalyst`),
-- so replacing the block x^(n+1) by y^(n+1) gives the inequality.  C has n+1 summands, and it is nonzero
-- as soon as x is, in the sense of an abstract `NZ` predicate closed under + on the right and *
-- (`catalyst-nz`); a zero catalyst is excluded because x·0 ≈ 0 ≈ y·0 would make every pair convertible.
-- The shape of C differs from the shapes of x and y, so the catalyst is returned existentially.
-- Exponent 1 gives C = 1 and exponent 2 gives C = x + y (`catalyst-one`, `catalyst-two`).
-- `Cat x y` (some nonzero c with x·c ≳ y·c) is reflexive and transitive (products of catalysts).
-- Related: catalytic order in ordered semirings, Fritz, "Resource convertibility and ordered commutative
-- monoids", Math. Struct. Comp. Sci. 27 (2017), https://arxiv.org/abs/1504.03661 (theorem number not checked).
-- The derivation here is elementary and needs no cancellation or Archimedean hypothesis.
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)
open import Level using (Level; _⊔_)

module Algebra.CatalyticOrder {c ℓ p} (R : CommutativeSemiring c ℓ) (_≳_ : Rel (CommutativeSemiring.Carrier R) p) where

open CommutativeSemiring R
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.Reasoning.Setoid setoid

-- Hypotheses on the order.
record Monotone : Set (c ⊔ ℓ ⊔ p) where
  field
    incl    : ∀ {x y} → x ≈ y → x ≳ y
    chain   : ∀ {x y z} → x ≳ y → y ≳ z → x ≳ z
    +-monoʳ : ∀ a {x y} → x ≳ y → (a + x) ≳ (a + y)
    *-monoʳ : ∀ a {x y} → x ≳ y → (a * x) ≳ (a * y)

module _ (M : Monotone) where
  open Monotone M

  *-monoˡ : ∀ a {x y} → x ≳ y → (x * a) ≳ (y * a)
  *-monoˡ a h = chain (incl (*-comm _ a)) (chain (*-monoʳ a h) (incl (*-comm a _)))

pow : Carrier → ℕ → Carrier
pow x zero    = 1#
pow x (suc n) = x * pow x n

-- C_{n+1} = Σ_{i≤n} x^i y^(n-i).
catalyst : Carrier → Carrier → ℕ → Carrier
catalyst x y zero    = 1#
catalyst x y (suc n) = pow x (suc n) + y * catalyst x y n

private
  swap* : ∀ a b z → a * (b * z) ≈ b * (a * z)
  swap* a b z = trans (sym (*-assoc a b z)) (trans (*-cong (*-comm a b) refl) (*-assoc b a z))

-- x·C_n and y·C_n differ only in the block of the n-th powers.
split-catalyst : ∀ x y n → ∃ λ m → (x * catalyst x y n ≈ m + pow x (suc n)) × (y * catalyst x y n ≈ m + pow y (suc n))
split-catalyst x y zero = 0# , trans (*-identityʳ x) (trans (sym (+-identityˡ x)) (+-cong refl (sym (*-identityʳ x))))
                             , trans (*-identityʳ y) (trans (sym (+-identityˡ y)) (+-cong refl (sym (*-identityʳ y))))
split-catalyst x y (suc n) with split-catalyst x y n
... | m , hx , hy = (y * m + y * pow x (suc n)) , ex , ey
  where
  ex : x * (pow x (suc n) + y * catalyst x y n) ≈ (y * m + y * pow x (suc n)) + pow x (suc (suc n))
  ex = begin
    x * (pow x (suc n) + y * catalyst x y n)
      ≈⟨ distribˡ _ _ _ ⟩
    x * pow x (suc n) + x * (y * catalyst x y n)
      ≈⟨ +-comm _ _ ⟩
    x * (y * catalyst x y n) + x * pow x (suc n)
      ≈⟨ +-cong (trans (swap* x y _) (*-cong refl hx)) refl ⟩
    y * (m + pow x (suc n)) + pow x (suc (suc n))
      ≈⟨ +-cong (distribˡ _ _ _) refl ⟩
    (y * m + y * pow x (suc n)) + pow x (suc (suc n)) ∎
  ey : y * (pow x (suc n) + y * catalyst x y n) ≈ (y * m + y * pow x (suc n)) + pow y (suc (suc n))
  ey = begin
    y * (pow x (suc n) + y * catalyst x y n)
      ≈⟨ distribˡ _ _ _ ⟩
    y * pow x (suc n) + y * (y * catalyst x y n)
      ≈⟨ +-cong refl (*-cong refl hy) ⟩
    y * pow x (suc n) + y * (m + pow y (suc n))
      ≈⟨ +-cong refl (distribˡ _ _ _) ⟩
    y * pow x (suc n) + (y * m + y * pow y (suc n))
      ≈⟨ +-comm _ _ ⟩
    (y * m + y * pow y (suc n)) + y * pow x (suc n)
      ≈⟨ +-assoc _ _ _ ⟩
    y * m + (y * pow y (suc n) + y * pow x (suc n))
      ≈⟨ +-cong refl (+-comm _ _) ⟩
    y * m + (y * pow x (suc n) + y * pow y (suc n))
      ≈⟨ sym (+-assoc _ _ _) ⟩
    (y * m + y * pow x (suc n)) + y * pow y (suc n) ∎

module _ (M : Monotone) where
  open Monotone M

  -- Power catalysis: x^(n+1) ≳ y^(n+1) gives x·C ≳ y·C, with C having n+1 summands.
  power-catalyst : ∀ x y n → pow x (suc n) ≳ pow y (suc n) → (x * catalyst x y n) ≳ (y * catalyst x y n)
  power-catalyst x y n h with split-catalyst x y n
  ... | m , hx , hy = chain (incl hx) (chain (+-monoʳ m h) (incl (sym hy)))

  -- Catalytic order: some nonzero catalyst c, given as a predicate NZ, with x·c ≳ y·c.
  module Nonzero (NZ : Carrier → Set (c ⊔ ℓ ⊔ p)) (NZ-1 : NZ 1#) (NZ-* : ∀ {a b} → NZ a → NZ b → NZ (a * b))
                 (NZ-+ˡ : ∀ {a b} → NZ a → NZ (a + b)) where

    Cat : Carrier → Carrier → Set (c ⊔ ℓ ⊔ p)
    Cat x y = ∃ λ k → NZ k × ((x * k) ≳ (y * k))

    cat-refl : ∀ {x} → Cat x x
    cat-refl {x} = 1# , NZ-1 , incl refl

    cat-of-≳ : ∀ {x y} → x ≳ y → Cat x y
    cat-of-≳ {x} {y} h = 1# , NZ-1 , chain (incl (*-identityʳ x)) (chain h (incl (sym (*-identityʳ y))))

    cat-trans : ∀ {x y z} → Cat x y → Cat y z → Cat x z
    cat-trans {x} {y} {z} (k , nk , h₁) (l , nl , h₂) = (k * l) , NZ-* nk nl , chain (incl (sym (*-assoc x k l)))
      (chain (*-monoˡ M l h₁) (chain (incl (trans (*-assoc y k l) (trans (*-cong refl (*-comm k l)) (sym (*-assoc y l k)))))
        (chain (*-monoˡ M k h₂) (incl (trans (*-assoc z l k) (*-cong refl (*-comm l k)))))))

    -- The catalyst is nonzero when x is.
    pow-nz : ∀ {x} → NZ x → ∀ k → NZ (pow x k)
    pow-nz nx zero    = NZ-1
    pow-nz nx (suc k) = NZ-* nx (pow-nz nx k)

    catalyst-nz : ∀ {x} → NZ x → ∀ y n → NZ (catalyst x y n)
    catalyst-nz nx y zero    = NZ-1
    catalyst-nz nx y (suc n) = NZ-+ˡ (pow-nz nx (suc n))

    -- x^(n+1) ≳ y^(n+1) makes x convertible to y with the nonzero catalyst C.
    cat-of-power : ∀ {x y} n → NZ x → pow x (suc n) ≳ pow y (suc n) → Cat x y
    cat-of-power {x} {y} n nx h = catalyst x y n , catalyst-nz nx y n , power-catalyst x y n h

-- n = 1 and n = 2.
catalyst-one : ∀ x y → catalyst x y 0 ≈ 1#
catalyst-one x y = refl

catalyst-two : ∀ x y → catalyst x y 1 ≈ x + y
catalyst-two x y = +-cong (*-identityʳ x) (*-identityʳ y)
