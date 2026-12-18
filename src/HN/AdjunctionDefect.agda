{-# OPTIONS --safe --without-K #-}
-- Unit and counit defects of a Galois connection, and transport of budgets along maps.
--
-- For a Galois connection F ⊣ G on a valued lattice the round trip c = F ∘ G is monotone and lies below
-- the identity (`c-below`), and the counit defect is the rank it loses:
--     δ y = val y − val (c y)  ≥ 0                                   (`δ-nonneg`).
-- If the round trip is rank-contracting (`c-contract`: it never increases rank differences on comparable
-- pairs), the defect has comparable-pair rank budget 1 (`δ-Lip`), so w·δ has budget w (`weighted-Lip`)
-- and a degree perturbed by it satisfies the hypothesis of `HN.NestedPerturbation`/`HN.StabilityFlags`
-- with Bd = w. The budget is 1 whatever the size of the defect: the two are independent statements, as
-- for nested lattices (`HN.NestedBudget`).
-- Where the counit is an isomorphism the defect vanishes (`δ-zero`): on the reflective part of the
-- connection — the elements c y ≈ y — the perturbation is identically zero, which is the precise sense in
-- which exactness eliminates the defect. The dual statement for a closure operator (the unit defect
-- η y = val (c y) − val y with y ≤ c y) is `Unit.η-Lip`.
-- `transport` moves a budget along a monotone map: if Δ has budget B on the target and f multiplies rank
-- differences by at most k, then Δ ∘ f has budget B·k. Composition of budgets is already available as
-- `HN.PerturbationBudget.lip-add` and `lip-sub`, so budgets compose in all three ways: along sums, along
-- differences, and along maps.
-- Adjunctions are used only through the two properties `c-below` and `c-contract`; no Galois connection
-- is constructed here.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.AdjunctionDefect {c′ ℓ₁ ℓ₂} (L : Lattice c′ ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ; z≤n)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ; +≤+; nonNegative) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation; val-cong)
open import HN.PerturbationBudget L using (module Budget)

module Counit (V : Valuation) (c : A → A)
              (c-mono : ∀ {x y} → x ≤ y → c x ≤ c y)
              (c-below : ∀ y → c y ≤ y)
              (c-contract : ∀ {x y} → x ≤ y → + Valuation.val V (c y) - + Valuation.val V (c x)
                                            ≤ᶻ + Valuation.val V y - + Valuation.val V x) where
  open Valuation V
  open Budget V using (Lip; lip-scale; lip-budget)

  δ : A → ℤ
  δ y = + val y - + val (c y)

  δ-nonneg : ∀ y → 0ℤ ≤ᶻ δ y
  δ-nonneg y = ZP.i≤j⇒0≤j-i (+≤+ (val-mono (c-below y)))

  δ-Lip : Lip δ (+ 1)
  δ-Lip {x} {y} x≤y = up , down
    where
    rank≥ : 0ℤ ≤ᶻ + val y - + val x
    rank≥ = ZP.i≤j⇒0≤j-i (+≤+ (val-mono x≤y))
    cmono : 0ℤ ≤ᶻ + val (c y) - + val (c x)
    cmono = ZP.i≤j⇒0≤j-i (+≤+ (val-mono (c-mono x≤y)))
    one : ∀ z → z ≡ (+ 1) * z
    one z = PE.sym (ZP.*-identityˡ z)
    up : δ y - δ x ≤ᶻ (+ 1) * (+ val y - + val x)
    up = ZP.≤-trans (ZP.≤-reflexive (split (+ val y) (+ val (c y)) (+ val x) (+ val (c x))))
           (ZP.≤-trans (ZP.≤-trans (ZP.+-monoʳ-≤ (+ val y - + val x) (ZP.neg-mono-≤ cmono))
             (ZP.≤-trans (ZP.≤-reflexive (ZP.+-identityʳ (+ val y - + val x))) ZP.≤-refl))
             (ZP.≤-reflexive (one (+ val y - + val x))))
      where
      open import Data.Integer.Base using (-_)
      split : ∀ p q r s → (p - q) - (r - s) ≡ (p - r) + (- (q - s))
      split = solve-∀
    down : δ x - δ y ≤ᶻ (+ 1) * (+ val y - + val x)
    down = ZP.≤-trans (ZP.≤-reflexive (split (+ val x) (+ val (c x)) (+ val y) (+ val (c y))))
             (ZP.≤-trans (ZP.+-monoʳ-≤ (+ val x - + val y) (c-contract x≤y))
               (ZP.≤-trans (ZP.≤-reflexive (cancel (+ val x) (+ val y))) (ZP.≤-trans rank≥ (ZP.≤-reflexive (one (+ val y - + val x))))))
      where
      split : ∀ p q r s → (p - q) - (r - s) ≡ (p - r) + (s - q)
      split = solve-∀
      cancel : ∀ u v → (u - v) + (v - u) ≡ 0ℤ
      cancel = solve-∀

  weighted-Lip : ∀ w → Lip (λ x → + w * δ x) (+ w)
  weighted-Lip w = lip-budget {Δ = λ x → + w * δ x} {B = + w * + 1} {B′ = + w} (ZP.*-identityʳ (+ w)) (lip-scale w δ-Lip)

  -- On the reflective part the defect vanishes.
  δ-zero : ∀ y → c y ≈ y → δ y ≡ 0ℤ
  δ-zero y e = PE.trans (PE.cong (λ u → + val y - + u) (val-cong V e)) (ZP.+-inverseʳ (+ val y))

-- The dual: a closure operator above the identity.
module Unit (V : Valuation) (c : A → A)
            (c-mono : ∀ {x y} → x ≤ y → c x ≤ c y)
            (c-above : ∀ y → y ≤ c y)
            (c-contract : ∀ {x y} → x ≤ y → + Valuation.val V (c y) - + Valuation.val V (c x)
                                          ≤ᶻ + Valuation.val V y - + Valuation.val V x) where
  open Valuation V
  open Budget V using (Lip)

  η : A → ℤ
  η y = + val (c y) - + val y

  η-nonneg : ∀ y → 0ℤ ≤ᶻ η y
  η-nonneg y = ZP.i≤j⇒0≤j-i (+≤+ (val-mono (c-above y)))

  η-Lip : Lip η (+ 1)
  η-Lip {x} {y} x≤y = up , down
    where
    open import Data.Integer.Base using (-_)
    T = + val y - + val x
    C = + val (c y) - + val (c x)
    rank≥ : 0ℤ ≤ᶻ T
    rank≥ = ZP.i≤j⇒0≤j-i (+≤+ (val-mono x≤y))
    cmono : 0ℤ ≤ᶻ C
    cmono = ZP.i≤j⇒0≤j-i (+≤+ (val-mono (c-mono x≤y)))
    one : ∀ z → z ≡ (+ 1) * z
    one z = PE.sym (ZP.*-identityˡ z)
    up : η y - η x ≤ᶻ (+ 1) * T
    up = ZP.≤-trans (ZP.≤-reflexive (splitU (+ val (c y)) (+ val y) (+ val (c x)) (+ val x)))
           (ZP.≤-trans (ZP.+-monoˡ-≤ (- T) (c-contract x≤y))
             (ZP.≤-trans (ZP.≤-reflexive (ZP.+-inverseʳ T)) (ZP.≤-trans rank≥ (ZP.≤-reflexive (one T)))))
      where splitU : ∀ p q r s → (p - q) - (r - s) ≡ (p - r) - (q - s)
            splitU = solve-∀
    down : η x - η y ≤ᶻ (+ 1) * T
    down = ZP.≤-trans (ZP.≤-reflexive (splitD (+ val (c x)) (+ val x) (+ val (c y)) (+ val y)))
             (ZP.≤-trans (ZP.+-monoʳ-≤ T (ZP.neg-mono-≤ cmono))
               (ZP.≤-trans (ZP.≤-reflexive (ZP.+-identityʳ T)) (ZP.≤-reflexive (one T))))
      where splitD : ∀ p q r s → (p - q) - (r - s) ≡ (s - q) + (- (r - p))
            splitD = solve-∀

------------------------------------------------------------------------
-- Transport of a budget along a monotone map

module Transport (V : Valuation) where
  open Valuation V
  open Budget V using (Lip)

  transport : ∀ (f : A → A) k B → 0ℤ ≤ᶻ B →
              (∀ {x y} → x ≤ y → f x ≤ f y) →
              (∀ {x y} → x ≤ y → + val (f y) - + val (f x) ≤ᶻ k * (+ val y - + val x)) →
              ∀ {Δ} → Lip Δ B → Lip (λ x → Δ (f x)) (B * k)
  transport f k B 0≤B f-mono f-rank {Δ} l {x} {y} x≤y with l (f-mono x≤y)
  ... | up , down = step up , step down
    where
    instance _ = nonNegative 0≤B
    step : ∀ {u} → u ≤ᶻ B * (+ val (f y) - + val (f x)) → u ≤ᶻ (B * k) * (+ val y - + val x)
    step h = ZP.≤-trans h (ZP.≤-trans (ZP.*-monoˡ-≤-nonNeg B (f-rank x≤y))
               (ZP.≤-reflexive (PE.sym (ZP.*-assoc B k (+ val y - + val x)))))
