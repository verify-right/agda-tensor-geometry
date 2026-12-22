{-# OPTIONS --safe --without-K #-}
-- Pricing the radial star by its four unit wires.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, paragraph "The source", pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- `Arithmetic.StarRestriction.star` on four L-legs, centre first, has entries
--
--     star (j , ℓ₁ , ℓ₂ , ℓ₃ , ℓ₄) = δ(ℓ₁,o) · δ(ℓ₂,o′) · δ(ℓ₃,p) · δ(ℓ₄,p′),
--
-- where (o, o′, p, p′) = decode legs j.  Each factor is a wire tensor `wire₁ … wire₄`
-- on shape  L ∷ L ∷ 1 ∷ 1 ∷ 1  with the active vertex leg in position 1, 2, 3
-- or 4 and all other vertex legs of dimension 1.  The right-nested legwise product
--
--     product = wire₁ ⊗ (wire₂ ⊗ (wire₃ ⊗ wire₄))
--
-- has shape  L·(L·(L·L)) ∷ L·(1·(1·1)) ∷ …, and `radial-entry` shows that `star` is
-- the restriction of `product` along coordinate maps (`radial-restricts`), by
-- `Arithmetic.SquareRadialStar.At.encode-delta`.  The restriction keeps the
-- placement of the legs: the centre stays at O, the vertex legs at a, a′, b, b′.
--
-- Prices.  Module `Prices` takes a placed price on five legs and two hypotheses
-- at that arity only:
--
--   `kept`   restriction does not increase the price when the target is nonzero;
--   `merge`  the price of a legwise product of two tensors with a nonzero entry
--            each is at most the sum of their prices at the same placement.
--
-- `merge` is the `≤` reading of `Arithmetic.SquarePriceTransport.Placed.Merge` at
-- `zip5`, with `siteˡ zip5` and `siteʳ zip5` the identity on `Fin 5`.  It is asked
-- only at nonzero factors, which is weaker than `Merge`.  `radial-price` bounds
-- the price of `star` by the sum of the four wire prices; `radial-budget` is the
-- bound against any charge dominating that sum.  Both nonzero requirements are
-- discharged here: `star` and every factor have an entry equal to `1#`.
--
-- Elementary bookkeeping; not a port of a formal source.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareRadialPrice {c ℓ} (R : CommutativeSemiring c ℓ)
  (let open CommutativeSemiring R using (1#; 0#; _≈_; _≉_))
  (one≉zero : 1# ≉ 0#) where

open CommutativeSemiring R using (Carrier; _*_; sym; trans; refl; reflexive; *-cong; *-congˡ; *-identityˡ; semiring)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _·_)
open import Algebra.Bundles using (CommutativeMonoid)
open import Level using (_⊔_)
open import Data.List.Base using (List; _∷_; []; length)
open import Data.Fin.Base using (Fin; zero; combine)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as E
open import Tensor.Finite R using (Tensor; I)
open import Tensor.Index using (Shape; Index)
open import Tensor.Restriction R using (Restricts)
open import Tensor.Zero R using (IsZero)
open import Tensor.Legwise using (Zip; leg; end; module Ops)
open Ops R using (kron)
open import Arithmetic.SquareStar semiring using (I-diag)
open import Arithmetic.StarRestriction R using (size; encode; decode; star)
open import Arithmetic.SquareProductRestriction R using (IndexMap; _∷_; []; apply; restricts-by; pairIx; kron-pairIx)
import Arithmetic.SquareRadialStar R as Radial
import Arithmetic.SquareStarOrder R as Order

------------------------------------------------------------------------
-- Five-leg shapes and the legwise product on them

shape5 : ℕ → ℕ → ℕ → ℕ → ℕ → Shape
shape5 d₀ d₁ d₂ d₃ d₄ = d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ d₄ ∷ []

zip5 : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄} →
  Zip _·_ (shape5 d₀ d₁ d₂ d₃ d₄) (shape5 e₀ e₁ e₂ e₃ e₄)
          (shape5 (d₀ · e₀) (d₁ · e₁) (d₂ · e₂) (d₃ · e₃) (d₄ · e₄))
zip5 = leg (leg (leg (leg (leg end))))

-- The sole coordinate of a leg of dimension 1.
z₁ : Fin 1
z₁ = zero

module At (L : ℕ) where

  open Radial.At L using (legs; encode-delta)

  -- The wire to leg 1, 2, 3, 4 of the star: an identity on the centre label and one vertex label.
  wire₁ : Tensor (shape5 L L 1 1 1)
  wire₁ (j , x , _ , _ , _ , tt) = I x j

  wire₂ : Tensor (shape5 L 1 L 1 1)
  wire₂ (j , _ , x , _ , _ , tt) = I x j

  wire₃ : Tensor (shape5 L 1 1 L 1)
  wire₃ (j , _ , _ , x , _ , tt) = I x j

  wire₄ : Tensor (shape5 L 1 1 1 L)
  wire₄ (j , _ , _ , _ , x , tt) = I x j

  -- The right-nested product of the four wires.
  product : Tensor (shape5 (L · (L · (L · L))) (L · (1 · (1 · 1))) (1 · (L · (1 · 1)))
                           (1 · (1 · (L · 1))) (1 · (1 · (1 · L))))
  product = kron zip5 wire₁ (kron zip5 wire₂ (kron zip5 wire₃ wire₄))

  ------------------------------------------------------------------------
  -- The restriction of the product to the star

  -- Coordinates of the centre of the star: the four labels (o, o′, p, p′) of `decode legs`.
  centre-product : Fin (size legs) → Fin (L · (L · (L · L)))
  centre-product j =
    let d = decode legs j in
    combine (proj₁ d) (combine (proj₁ (proj₂ d)) (combine (proj₁ (proj₂ (proj₂ d))) (proj₁ (proj₂ (proj₂ (proj₂ d))))))

  coordinates : IndexMap (shape5 (size legs) L L L L)
    (shape5 (L · (L · (L · L))) (L · (1 · (1 · 1))) (1 · (L · (1 · 1))) (1 · (1 · (L · 1))) (1 · (1 · (1 · L))))
  coordinates =
    centre-product
    ∷ (λ x → combine x (combine z₁ (combine z₁ z₁)))
    ∷ (λ x → combine z₁ (combine x (combine z₁ z₁)))
    ∷ (λ x → combine z₁ (combine z₁ (combine x z₁)))
    ∷ (λ x → combine z₁ (combine z₁ (combine z₁ x)))
    ∷ []

  -- The product at a paired index is the product of the four wire entries.
  product-entry : ∀ (o o′ p p′ ℓ₁ ℓ₂ ℓ₃ ℓ₄ : Fin L) →
    product (combine o (combine o′ (combine p p′)) , combine ℓ₁ (combine z₁ (combine z₁ z₁)) ,
             combine z₁ (combine ℓ₂ (combine z₁ z₁)) , combine z₁ (combine z₁ (combine ℓ₃ z₁)) ,
             combine z₁ (combine z₁ (combine z₁ ℓ₄)) , tt)
      ≈ I ℓ₁ o * (I ℓ₂ o′ * (I ℓ₃ p * I ℓ₄ p′))
  product-entry o o′ p p′ ℓ₁ ℓ₂ ℓ₃ ℓ₄ =
    trans (kron-pairIx zip5 wire₁ (kron zip5 wire₂ (kron zip5 wire₃ wire₄))
             (o , ℓ₁ , z₁ , z₁ , z₁ , tt) (combine o′ (combine p p′) , combine z₁ (combine z₁ z₁) ,
               combine ℓ₂ (combine z₁ z₁) , combine z₁ (combine ℓ₃ z₁) , combine z₁ (combine z₁ ℓ₄) , tt))
      (*-congˡ (trans
        (kron-pairIx zip5 wire₂ (kron zip5 wire₃ wire₄)
           (o′ , z₁ , ℓ₂ , z₁ , z₁ , tt) (combine p p′ , combine z₁ z₁ , combine z₁ z₁ , combine ℓ₃ z₁ , combine z₁ ℓ₄ , tt))
        (*-congˡ (kron-pairIx zip5 wire₃ wire₄ (p , z₁ , z₁ , ℓ₃ , z₁ , tt) (p′ , z₁ , z₁ , z₁ , ℓ₄ , tt)))))

  -- Entry equality: the star is the product read through `coordinates`.
  radial-entry : ∀ j (ℓ₁ ℓ₂ ℓ₃ ℓ₄ : Fin L) →
    star legs (j , ℓ₁ , ℓ₂ , ℓ₃ , ℓ₄ , tt) ≈ product (apply coordinates (j , ℓ₁ , ℓ₂ , ℓ₃ , ℓ₄ , tt))
  radial-entry j ℓ₁ ℓ₂ ℓ₃ ℓ₄ =
    trans (reflexive (E.cong (I (encode legs (ℓ₁ , ℓ₂ , ℓ₃ , ℓ₄ , tt))) (E.sym (Radial.reassemble legs j))))
      (trans (encode-delta ℓ₁ ℓ₂ ℓ₃ ℓ₄ (proj₁ d) (proj₁ (proj₂ d)) (proj₁ (proj₂ (proj₂ d)))
                                         (proj₁ (proj₂ (proj₂ (proj₂ d)))))
        (sym (product-entry (proj₁ d) (proj₁ (proj₂ d)) (proj₁ (proj₂ (proj₂ d)))
                            (proj₁ (proj₂ (proj₂ (proj₂ d)))) ℓ₁ ℓ₂ ℓ₃ ℓ₄)))
    where d = decode legs j

  radial-restricts : Restricts product (star legs)
  radial-restricts = restricts-by coordinates (λ { (j , ℓ₁ , ℓ₂ , ℓ₃ , ℓ₄ , tt) → radial-entry j ℓ₁ ℓ₂ ℓ₃ ℓ₄ })

  ------------------------------------------------------------------------
  -- Nonzero entries: every factor and the star have an entry equal to 1#

  one-nonzero : ∀ {x} → x ≈ 1# → ¬ (x ≈ 0#)
  one-nonzero e z = one≉zero (trans (sym e) z)

  product-one : ∀ {ds es fs} (z : Zip _·_ ds es fs) (S : Tensor ds) (T : Tensor es) is js →
    S is ≈ 1# → T js ≈ 1# → kron z S T (pairIx z is js) ≈ 1#
  product-one z S T is js si tj =
    trans (kron-pairIx z S T is js) (trans (*-cong si tj) (*-identityˡ 1#))

  module Nonzero (m : Fin L) where

    i₁ : Index (shape5 L L 1 1 1)
    i₁ = m , m , z₁ , z₁ , z₁ , tt
    i₂ : Index (shape5 L 1 L 1 1)
    i₂ = m , z₁ , m , z₁ , z₁ , tt
    i₃ : Index (shape5 L 1 1 L 1)
    i₃ = m , z₁ , z₁ , m , z₁ , tt
    i₄ : Index (shape5 L 1 1 1 L)
    i₄ = m , z₁ , z₁ , z₁ , m , tt

    wire₃₄ = kron zip5 wire₃ wire₄
    wire₂₃₄ = kron zip5 wire₂ wire₃₄

    one₁ : wire₁ i₁ ≈ 1#
    one₁ = I-diag m
    one₂ : wire₂ i₂ ≈ 1#
    one₂ = I-diag m
    one₃ : wire₃ i₃ ≈ 1#
    one₃ = I-diag m
    one₄ : wire₄ i₄ ≈ 1#
    one₄ = I-diag m

    one₃₄ : wire₃₄ (pairIx zip5 i₃ i₄) ≈ 1#
    one₃₄ = product-one zip5 wire₃ wire₄ i₃ i₄ one₃ one₄

    one₂₃₄ : wire₂₃₄ (pairIx zip5 i₂ (pairIx zip5 i₃ i₄)) ≈ 1#
    one₂₃₄ = product-one zip5 wire₂ wire₃₄ i₂ (pairIx zip5 i₃ i₄) one₂ one₃₄

    -- The star at the diagonal entry of label m.
    star-one : star legs (encode legs (m , m , m , m , tt) , m , m , m , m , tt) ≈ 1#
    star-one = I-diag (encode legs (m , m , m , m , tt))

    star-nonzero : ¬ IsZero (star legs)
    star-nonzero z = one-nonzero star-one (z _)

  ------------------------------------------------------------------------
  -- Prices at the placement (O, a, a′, b, b′)

  open Order.At L using (sitesFirst)

  module Prices {m e o} (M : CommutativeMonoid m e)
    (let open CommutativeMonoid M using () renaming (Carrier to V; _∙_ to _∙_))
    (_≤_ : V → V → Set o)
    (≤-refl : ∀ {x} → x ≤ x)
    (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
    (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
    (price : ∀ {ds} → (Fin (length ds) → Order.Site) → Tensor ds → V)
    -- Restriction does not increase the price of a nonzero target, at five legs.
    (kept : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      {S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)} {T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)} →
      Restricts S T → ¬ IsZero T → ∀ y → price y T ≤ price y S)
    -- The price of a product of two tensors, each with a nonzero entry, is at most the
    -- sum of their prices at the same placement.
    (merge : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)) is js →
      ¬ (S is ≈ 0#) → ¬ (T js ≈ 0#) → ∀ y → price y (kron zip5 S T) ≤ (price y S ∙ price y T))
    where

    -- The price of the star is at most the sum of the prices of its four unit wires,
    -- at any placement of the five legs.
    radial-price-at : (y : Fin 5 → Order.Site) (m : Fin L) →
      price y (star legs) ≤
        (price y wire₁ ∙ (price y wire₂ ∙ (price y wire₃ ∙ price y wire₄)))
    radial-price-at y m = ≤-trans
      (kept radial-restricts star-nonzero y)
      (≤-trans
        (merge wire₁ wire₂₃₄ i₁ (pairIx zip5 i₂ (pairIx zip5 i₃ i₄))
               (one-nonzero one₁) (one-nonzero one₂₃₄) y)
        (∙-mono ≤-refl
          (≤-trans
            (merge wire₂ wire₃₄ i₂ (pairIx zip5 i₃ i₄) (one-nonzero one₂) (one-nonzero one₃₄) y)
            (∙-mono ≤-refl
              (merge wire₃ wire₄ i₃ i₄ (one-nonzero one₃) (one-nonzero one₄) y)))))
      where open Nonzero m

    -- The same at the centre-first placement (O, a, a′, b, b′).
    radial-price : (m : Fin L) →
      price sitesFirst (star legs) ≤
        (price sitesFirst wire₁ ∙ (price sitesFirst wire₂ ∙ (price sitesFirst wire₃ ∙ price sitesFirst wire₄)))
    radial-price = radial-price-at sitesFirst

    radial-budget-at : ∀ (y : Fin 5 → Order.Site) (m : Fin L) {W} →
      (price y wire₁ ∙ (price y wire₂ ∙ (price y wire₃ ∙ price y wire₄))) ≤ W →
      price y (star legs) ≤ W
    radial-budget-at y m bound = ≤-trans (radial-price-at y m) bound

    -- Against any charge dominating the sum of the four wire prices.
    radial-budget : ∀ (m : Fin L) {W} →
      (price sitesFirst wire₁ ∙ (price sitesFirst wire₂ ∙ (price sitesFirst wire₃ ∙ price sitesFirst wire₄))) ≤ W →
      price sitesFirst (star legs) ≤ W
    radial-budget m bound = ≤-trans (radial-price m) bound
