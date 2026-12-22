{-# OPTIONS --safe --without-K #-}
-- The five-leg price of the wire-label source, by product and restriction.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, paragraph "The source", pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- The source tensor of `Arithmetic.SquareSupplyRestriction.At` has legs
-- a, a′, b, b′, O (centre last).  Its entry is T_C times four wire deltas.
-- This module writes it directly in that order as a restriction of the legwise
-- product
--
--     `product`  =  X ⊗ (w₁ ⊗ (w₂ ⊗ (w₃ ⊗ w₄))),
--
-- where X is `square C` with a singleton leg adjoined at O
-- (`Arithmetic.SquarePriceTransport.splice`), and wᵢ is the unit wire
-- `I x j` with the active vertex leg x of dimension L at position i, the
-- other vertex legs of dimension 1, and the centre leg j of dimension L.  No
-- permutation of the star of `Arithmetic.StarRestriction` is used.  The
-- restriction is by coordinate maps (`Arithmetic.SquareProductRestriction`):
-- vertex leg x ↦ (primary x, node x, 1, 1, 1) and centre w ↦ (1, o, o′, p, p′).
--
-- Prices.  `Prices` takes a placed price on five legs and, at that arity only,
--
--   `kept`   restriction does not increase the price of a nonzero target;
--   `merge`  the price of a legwise product of two tensors with a nonzero
--            entry each is at most the sum of their prices at one placement;
--   `adj`    adjoining a singleton leg after four legs, the instance
--            `Arithmetic.SquarePriceTransport.Placed.End4` (the end instance of `Adjoin`).
--
-- `source-price` is  price (source C) ≤ price (square C) ∙ W  at the placement
-- (a, a′, b, b′, O), for any W dominating the sum of the four wire prices.  The
-- placement of the four-leg `square C` is that of the first four legs.  No
-- bound on the assembled source is assumed.  The side conditions are one entry
-- of C apart from zero and one label m of the wires; every factor then has an
-- entry equal to 1#, and the source has an entry equal to that of C.
--
-- Elementary bookkeeping; not a port of a formal source.
open import Algebra.Bundles using (CommutativeSemiring; CommutativeMonoid)
module Arithmetic.SquareSourcePrice {c ℓ} (R : CommutativeSemiring c ℓ)
  (let open CommutativeSemiring R using (1#; 0#; _≈_; _≉_))
  (one≉zero : 1# ≉ 0#) where

open CommutativeSemiring R using (_*_; sym; trans; refl; reflexive; *-cong; *-congˡ; *-assoc; *-identityˡ; semiring)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _·_)
open import Level using (_⊔_)
open import Data.List.Base using (_∷_; []; length)
open import Data.Fin.Base using (Fin; combine)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Nullary using (¬_)
open import Matrix.Base semiring using (Matrix; I)
open import Tensor.Finite R using (Tensor)
open import Tensor.Index using (Shape; Index)
open import Tensor.Restriction R using (Restricts)
open import Tensor.Zero R using (IsZero)
open import Tensor.Legwise using (module Ops)
open Ops R using (kron)
open import Arithmetic.SquareStar semiring using (I-diag)
open import Arithmetic.SquareAlphabet R using (square)
open import Arithmetic.SquareProductRestriction R using (IndexMap; _∷_; []; apply; restricts-by; pairIx; kron-pairIx)
open import Arithmetic.SquarePriceTransport R using (splice; skip; module Placed)
open import Arithmetic.SquareRadialPrice R one≉zero using (shape5; zip5; z₁)
import Arithmetic.SquareStarOrder R as Order
import Arithmetic.SquareSupplyRestriction R as Restriction
import Arithmetic.SquareSupplyTensor R as SupplyTensor
import Arithmetic.SquareSourceAlive R as Alive

module At (q L : ℕ) where

  open Restriction.At q L using (source; vertex; wires; o-part; o′-part; p-part; p′-part)
  open SupplyTensor.At q L using (primary; node)
  open Order.At L using (sitesLast)

  ------------------------------------------------------------------------
  -- Unit wires with the centre last

  wire₁ : Tensor (shape5 L 1 1 1 L)
  wire₁ (x , _ , _ , _ , j , tt) = I x j

  wire₂ : Tensor (shape5 1 L 1 1 L)
  wire₂ (_ , x , _ , _ , j , tt) = I x j

  wire₃ : Tensor (shape5 1 1 L 1 L)
  wire₃ (_ , _ , x , _ , j , tt) = I x j

  wire₄ : Tensor (shape5 1 1 1 L L)
  wire₄ (_ , _ , _ , x , j , tt) = I x j

  wire₃₄ = kron zip5 wire₃ wire₄
  wire₂₃₄ = kron zip5 wire₂ wire₃₄
  wires′ = kron zip5 wire₁ wire₂₃₄

  -- `square C` with a singleton leg adjoined at O.
  base : Matrix q q → Tensor (shape5 q q q q 1)
  base C = splice (q ∷ q ∷ q ∷ q ∷ []) [] (square C)

  product : Matrix q q → Tensor (shape5 (q · (L · (1 · (1 · 1)))) (q · (1 · (L · (1 · 1))))
                                       (q · (1 · (1 · (L · 1)))) (q · (1 · (1 · (1 · L))))
                                       (1 · (L · (L · (L · L)))))
  product C = kron zip5 (base C) wires′

  ------------------------------------------------------------------------
  -- The source as a restriction of the product

  coordinates : IndexMap (vertex ∷ vertex ∷ vertex ∷ vertex ∷ wires ∷ [])
    (shape5 (q · (L · (1 · (1 · 1)))) (q · (1 · (L · (1 · 1))))
            (q · (1 · (1 · (L · 1)))) (q · (1 · (1 · (1 · L))))
            (1 · (L · (L · (L · L)))))
  coordinates =
    (λ x → combine (primary x) (combine (node x) (combine z₁ (combine z₁ z₁))))
    ∷ (λ x → combine (primary x) (combine z₁ (combine (node x) (combine z₁ z₁))))
    ∷ (λ x → combine (primary x) (combine z₁ (combine z₁ (combine (node x) z₁))))
    ∷ (λ x → combine (primary x) (combine z₁ (combine z₁ (combine z₁ (node x)))))
    ∷ (λ w → combine z₁ (combine (o-part w) (combine (o′-part w) (combine (p-part w) (p′-part w)))))
    ∷ []

  product-entry : ∀ (C : Matrix q q) (a a′ b b′ : Fin vertex) (w : Fin wires) →
    product C (apply coordinates (a , a′ , b , b′ , w , tt))
      ≈ base C (primary a , primary a′ , primary b , primary b′ , z₁ , tt)
        * (I (node a) (o-part w) * (I (node a′) (o′-part w) * (I (node b) (p-part w) * I (node b′) (p′-part w))))
  product-entry C a a′ b b′ w =
    trans (kron-pairIx zip5 (base C) wires′ ix i₁₂₃₄)
      (*-congˡ (trans (kron-pairIx zip5 wire₁ wire₂₃₄ i₁ i₂₃₄)
        (*-congˡ (trans (kron-pairIx zip5 wire₂ wire₃₄ i₂ i₃₄)
          (*-congˡ (kron-pairIx zip5 wire₃ wire₄ i₃ i₄))))))
    where
    ix  = primary a , primary a′ , primary b , primary b′ , z₁ , tt
    i₁  = node a , z₁ , z₁ , z₁ , o-part w , tt
    i₂  = z₁ , node a′ , z₁ , z₁ , o′-part w , tt
    i₃  = z₁ , z₁ , node b , z₁ , p-part w , tt
    i₄  = z₁ , z₁ , z₁ , node b′ , p′-part w , tt
    i₃₄ = pairIx zip5 i₃ i₄
    i₂₃₄ = pairIx zip5 i₂ i₃₄
    i₁₂₃₄ = pairIx zip5 i₁ i₂₃₄

  source-restricts : (C : Matrix q q) → Restricts (product C) (source C)
  source-restricts C = restricts-by coordinates λ { (a , a′ , b , b′ , w , tt) →
    trans (*-congˡ ((*-assoc (I (node a) (o-part w)) (I (node a′) (o′-part w))
                                 (I (node b) (p-part w) * I (node b′) (p′-part w)))))
          (sym (product-entry C a a′ b b′ w)) }

  ------------------------------------------------------------------------
  -- Nonzero entries

  one-nonzero : ∀ {x} → x ≈ 1# → ¬ (x ≈ 0#)
  one-nonzero e z = one≉zero (trans (sym e) z)

  -- At a diagonal entry of C and a label m.
  module Nonzero (C : Matrix q q) (h k : Fin q) (m : Fin L) where

    i₁ : Index (shape5 L 1 1 1 L)
    i₁ = m , z₁ , z₁ , z₁ , m , tt
    i₂ : Index (shape5 1 L 1 1 L)
    i₂ = z₁ , m , z₁ , z₁ , m , tt
    i₃ : Index (shape5 1 1 L 1 L)
    i₃ = z₁ , z₁ , m , z₁ , m , tt
    i₄ : Index (shape5 1 1 1 L L)
    i₄ = z₁ , z₁ , z₁ , m , m , tt

    ix : Index (shape5 q q q q 1)
    ix = h , h , k , k , z₁ , tt

    one₁ : wire₁ i₁ ≈ 1#
    one₁ = I-diag m
    one₂ : wire₂ i₂ ≈ 1#
    one₂ = I-diag m
    one₃ : wire₃ i₃ ≈ 1#
    one₃ = I-diag m
    one₄ : wire₄ i₄ ≈ 1#
    one₄ = I-diag m

    one₃₄ : wire₃₄ (pairIx zip5 i₃ i₄) ≈ 1#
    one₃₄ = trans (kron-pairIx zip5 wire₃ wire₄ i₃ i₄)
      (trans (*-cong (I-diag m) (I-diag m)) (*-identityˡ 1#))

    one₂₃₄ : wire₂₃₄ (pairIx zip5 i₂ (pairIx zip5 i₃ i₄)) ≈ 1#
    one₂₃₄ = trans (kron-pairIx zip5 wire₂ wire₃₄ i₂ (pairIx zip5 i₃ i₄))
      (trans (*-cong (I-diag m) one₃₄) (*-identityˡ 1#))

    one₁₂₃₄ : wires′ (pairIx zip5 i₁ (pairIx zip5 i₂ (pairIx zip5 i₃ i₄))) ≈ 1#
    one₁₂₃₄ = trans (kron-pairIx zip5 wire₁ wire₂₃₄ i₁ (pairIx zip5 i₂ (pairIx zip5 i₃ i₄)))
      (trans (*-cong (I-diag m) one₂₃₄) (*-identityˡ 1#))

    -- The adjoined entry of square C at the matched labels is C h k.
    base-entry : base C ix ≈ C h k
    base-entry = trans (*-cong (I-diag h) (trans (*-cong (I-diag k) refl) (*-identityˡ _))) (*-identityˡ _)

  ------------------------------------------------------------------------
  -- Prices at the placement (a, a′, b, b′, O)

  module Prices {m e o} (M : CommutativeMonoid m e)
    (let open CommutativeMonoid M using () renaming (Carrier to V; _∙_ to _∙_))
    (_≤_ : V → V → Set o)
    (≤-refl : ∀ {x} → x ≤ x)
    (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
    (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
    (price : ∀ {ds} → (Fin (length ds) → Order.Site) → Tensor ds → V)
    (kept : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      {S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)} {T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)} →
      Restricts S T → ¬ IsZero T → ∀ y → price y T ≤ price y S)
    (merge : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)) is js →
      ¬ (S is ≈ 0#) → ¬ (T js ≈ 0#) → ∀ y → price y (kron zip5 S T) ≤ (price y S ∙ price y T))
    (adj : Placed.End4 _≤_ ≤-refl ≤-trans price)
    where

    -- Source price ≤ price of square C at the first four sites, plus any charge W
    -- dominating the four wire prices.  `h k` is an entry of C apart from zero.
    source-price : (C : Matrix q q) (h k : Fin q) → ¬ (C h k ≈ 0#) → (m : Fin L) → ∀ {W} →
      (price sitesLast wire₁ ∙ (price sitesLast wire₂ ∙ (price sitesLast wire₃ ∙ price sitesLast wire₄))) ≤ W →
      price sitesLast (source C) ≤ (price (sitesLast ∘ skip (q ∷ q ∷ q ∷ q ∷ []) []) (square C) ∙ W)
    source-price C h k nz m {W} bound = ≤-trans
      (kept (source-restricts C) source-nonzero sitesLast)
      (≤-trans
        (merge (base C) wires′ ix (pairIx zip5 i₁ (pairIx zip5 i₂ (pairIx zip5 i₃ i₄)))
          (λ z → nz (trans (sym base-entry) z)) (one-nonzero one₁₂₃₄) sitesLast)
        (∙-mono
          (Placed.End4.at-end-4 adj (square C) (h , h , k , k , tt)
            (λ z → nz (trans (sym base-entry) z)) sitesLast)
          (≤-trans
            (merge wire₁ wire₂₃₄ i₁ (pairIx zip5 i₂ (pairIx zip5 i₃ i₄))
              (one-nonzero one₁) (one-nonzero one₂₃₄) sitesLast)
            (≤-trans
              (∙-mono ≤-refl
                (≤-trans
                  (merge wire₂ wire₃₄ i₂ (pairIx zip5 i₃ i₄)
                    (one-nonzero one₂) (one-nonzero one₃₄) sitesLast)
                  (∙-mono ≤-refl
                    (merge wire₃ wire₄ i₃ i₄
                      (one-nonzero one₃) (one-nonzero one₄)
                      sitesLast))))
              bound))))
      where
      open Nonzero C h k m
      source-nonzero : ¬ IsZero (source C)
      source-nonzero z = nz (trans (sym (Alive.At.entry q L C h k m m m m)) (z _))
