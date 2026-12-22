{-# OPTIONS --safe --without-K #-}
-- Placed prices: moving a tensor between shapes while keeping its legs at
-- named sites.
--
-- Eto, The Integers We Thought We Knew, Definition 3.2 (push) and
-- Appendix A.1(a) (auxiliary points).
-- https://hexagonmath.org/pdf/2612.04265v1#page=9
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
--
-- A placed price takes a shape `ds`, an assignment `Fin (length ds) → P` of
-- each leg to a site, and a tensor of that shape.  The unplaced prices used by
-- Arithmetic.SquareValue and Arithmetic.SquarePreflatBound have type
-- `∀ {ds} → Tensor ds → Carrier`; they are recovered here from a placed price
-- together with one placement per shape (module `Shapewise`).  An unplaced
-- price cannot tell a radial leg at distance 1 from a diagonal leg at
-- distance 2, so the placement has to be supplied, not inferred from the shape.
--
-- Three transports are needed by the five-leg square argument:
--
--   1. adjoining a leg of dimension 1 at a chosen position (record `Adjoin`),
--   2. a simultaneous permutation of legs and of their sites (record `Relabel`),
--   3. multiplying two tensors whose legs sit at the same sites (record `Merge`).
--
-- Only (1) is proved here, and only in the form actually needed: the splice law
-- is the primitive, and the singleton-at-front law of
-- Arithmetic.TensorPrefixPush as well as the singleton-at-end law used by the
-- five-leg square (legs a, a′, b, b′ followed by the centre O) are its two
-- boundary instances.  (2) and (3) are published as types only.
--
-- There is deliberately no law equating prices under a permutation of tensor
-- legs that fixes the sites: that statement is false as soon as two legs sit at
-- different sites.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquarePriceTransport {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_*_ to _*ₙ_)
open import Data.List.Base using (List; []; _∷_; _++_; length; lookup)
open import Data.Fin.Base as F using (Fin; zero; suc; cast)
open import Data.Product.Base using (Σ; _,_; _×_; ∃)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; cong)
open import Tensor.Finite R using (Tensor; Shape; Index)
open import Tensor.Legwise using (Zip; leg; end; module Ops)
open Ops R using (kron)

------------------------------------------------------------------------
-- Splicing one leg of dimension 1 into a shape at a chosen position

-- The position is given by the prefix `ds`; the legs of `es` follow the new
-- leg.  `ds = []` is the front, `es = []` the end.

-- Forget the spliced coordinate.  A leg of dimension 1 carries no information.
drop-mid : ∀ ds es → Index (ds ++ 1 ∷ es) → Index (ds ++ es)
drop-mid []       es (_ , js) = js
drop-mid (d ∷ ds) es (i , js) = i , drop-mid ds es js

-- Insert the unique coordinate of the fresh leg.
insert-mid : ∀ ds es → Index (ds ++ es) → Index (ds ++ 1 ∷ es)
insert-mid []       es js       = zero , js
insert-mid (d ∷ ds) es (i , js) = i , insert-mid ds es js

-- Computation rule: inserting then forgetting is the identity.
drop-insert-mid : ∀ ds es (j : Index (ds ++ es)) →
  drop-mid ds es (insert-mid ds es j) ≡ j
drop-insert-mid []       es js       = E.refl
drop-insert-mid (d ∷ ds) es (i , js) = cong (i ,_) (drop-insert-mid ds es js)

-- Uniqueness (η) rule: the fresh coordinate is forced, since `Fin 1` has one
-- element, so forgetting then inserting is also the identity.
insert-drop-mid : ∀ ds es (j : Index (ds ++ 1 ∷ es)) →
  insert-mid ds es (drop-mid ds es j) ≡ j
insert-drop-mid []       es (zero   , js) = E.refl
insert-drop-mid []       es (suc () , js)
insert-drop-mid (d ∷ ds) es (i , js)      = cong (i ,_) (insert-drop-mid ds es js)

-- The spliced tensor: the same coefficients, read through `drop-mid`.
splice : ∀ ds es → Tensor (ds ++ es) → Tensor (ds ++ 1 ∷ es)
splice ds es T j = T (drop-mid ds es j)

-- Entry equation.
splice-insert : ∀ ds es (T : Tensor (ds ++ es)) (i : Index (ds ++ es)) →
  splice ds es T (insert-mid ds es i) ≡ T i
splice-insert ds es T i = cong T (drop-insert-mid ds es i)

-- A nonzero entry of T is a nonzero entry of the splice.
splice-nonzero : ∀ ds es (T : Tensor (ds ++ es)) (i : Index (ds ++ es)) →
  ¬ (T i ≈ 0#) → ¬ (splice ds es T (insert-mid ds es i) ≈ 0#)
splice-nonzero ds es T i nz q =
  nz (E.subst (λ z → z ≈ 0#) (splice-insert ds es T i) q)

-- The spliced tensor is determined by its entries at inserted indices.
splice-unique : ∀ ds es (T : Tensor (ds ++ es)) (U : Tensor (ds ++ 1 ∷ es)) →
  (∀ i → U (insert-mid ds es i) ≈ T i) → ∀ j → U j ≈ splice ds es T j
splice-unique ds es T U eq j =
  trans (reflexive (cong U (E.sym (insert-drop-mid ds es j))))
        (eq (drop-mid ds es j))

------------------------------------------------------------------------
-- The matching map on leg positions

-- The old legs keep their positions, shifted past the fresh one.
skip : ∀ ds es → Fin (length (ds ++ es)) → Fin (length (ds ++ 1 ∷ es))
skip []       es k       = suc k
skip (d ∷ ds) es zero    = zero
skip (d ∷ ds) es (suc k) = suc (skip ds es k)

-- The fresh leg sits at position `length ds`.
fresh : ∀ ds es → Fin (length (ds ++ 1 ∷ es))
fresh []       es = zero
fresh (d ∷ ds) es = suc (fresh ds es)

------------------------------------------------------------------------
-- Leg positions of a legwise product

-- `Zip` preserves the number of legs, so each factor's leg `k` sits at the
-- site of leg `k` of the product.  "The same sites" is exactly this.
siteˡ : ∀ {op ds es fs} → Zip op ds es fs → Fin (length ds) → Fin (length fs)
siteˡ end     ()
siteˡ (leg z) zero    = zero
siteˡ (leg z) (suc k) = suc (siteˡ z k)

siteʳ : ∀ {op ds es fs} → Zip op ds es fs → Fin (length es) → Fin (length fs)
siteʳ end     ()
siteʳ (leg z) zero    = zero
siteʳ (leg z) (suc k) = suc (siteʳ z k)

------------------------------------------------------------------------
-- Simultaneous permutation of legs and sites

-- The coordinate of leg `k` of an index.
lookupIndex : ∀ {ds} → Index ds → (k : Fin (length ds)) → Fin (lookup ds k)
lookupIndex {d ∷ ds} (i , is) zero    = i
lookupIndex {d ∷ ds} (i , is) (suc k) = lookupIndex is k

-- A relabelling of `ds` as `es`: a bijection `pos` of leg positions, matching
-- leg dimensions, and the induced map on indices.  `coherent` forces `write`
-- to be the index map induced by `pos`; without it `write` would be an
-- arbitrary reindexing and no price law could hold.
record Relabelling (ds es : Shape) : Set where
  field
    pos        : Fin (length es) → Fin (length ds)
    pos-inj    : ∀ {k l} → pos k ≡ pos l → k ≡ l
    pos-onto   : ∀ k → ∃ λ l → pos l ≡ k
    dims       : ∀ k → lookup ds (pos k) ≡ lookup es k
    write      : Index es → Index ds
    coherent   : ∀ j k → cast (dims k) (lookupIndex (write j) (pos k)) ≡ lookupIndex j k

-- The relabelled tensor.
move : ∀ {ds es} → Relabelling ds es → Tensor ds → Tensor es
move r T j = T (Relabelling.write r j)

------------------------------------------------------------------------
-- The transport interface for a placed price

-- `P` is the set of sites, `C` the price codomain, `_~_` the comparison the
-- client needs (equality, or an inequality in one direction).
module Placed {p a b} {P : Set p} {C : Set a} (_~_ : C → C → Set b)
  (ref : ∀ {x} → x ~ x) (chain : ∀ {x y z} → x ~ y → y ~ z → x ~ z)
  (price : ∀ {ds} → (Fin (length ds) → P) → Tensor ds → C) where

  -- The end instance alone: the centre leg O adjoined after the four vertex legs
  -- a, a′, b, b′.  This is all that the five-leg square argument uses, so clients
  -- that need only it take this weaker interface; every `Adjoin` supplies one.
  record End4 : Set (p ⊔ a ⊔ b ⊔ c ⊔ ℓ) where
    field
      at-end-4 : ∀ {d₀ d₁ d₂ d₃}
        (T : Tensor (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []))
        (i : Index (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ [])) → ¬ (T i ≈ 0#) →
        (y : Fin 5 → P) →
        price y (splice (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []) [] T) ~
        price (λ k → y (skip (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []) [] k)) T

  -- (1) Adjoining a leg of dimension 1 at a chosen position.  The fresh leg
  -- may be placed at any site; the old legs keep theirs.  The nonzero entry is
  -- the same hypothesis the push law of Arithmetic.TensorPrefixPush carries.
  record Adjoin : Set (p ⊔ a ⊔ b ⊔ c ⊔ ℓ) where
    field
      splice-price : ∀ ds es (T : Tensor (ds ++ es)) (i : Index (ds ++ es)) →
        ¬ (T i ≈ 0#) → (y : Fin (length (ds ++ 1 ∷ es)) → P) →
        price y (splice ds es T) ~ price (y ∘ skip ds es) T

    -- Front instance: this is the law assumed as `push-one` in
    -- Arithmetic.TensorPrefixPush, read at an arbitrary shape.
    at-front : ∀ es (T : Tensor es) (i : Index es) → ¬ (T i ≈ 0#) →
      (y : Fin (suc (length es)) → P) →
      price y (splice [] es T) ~ price (y ∘ suc) T
    at-front es T i nz y = splice-price [] es T i nz y

    -- End instance at the four legs of the weighted square: the centre leg O
    -- is adjoined after a, a′, b, b′ and placed at `y (fresh …)`.
    at-end-4 : ∀ {d₀ d₁ d₂ d₃}
      (T : Tensor (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []))
      (i : Index (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ [])) → ¬ (T i ≈ 0#) →
      (y : Fin 5 → P) →
      price y (splice (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []) [] T) ~
      price (λ k → y (skip (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []) [] k)) T
    at-end-4 {d₀} {d₁} {d₂} {d₃} T i nz y =
      splice-price (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []) [] T i nz y

    end4 : End4
    end4 = record { at-end-4 = at-end-4 }

  -- (2) Simultaneous permutation of legs and of sites.  The sites travel with
  -- the legs: the site of leg `k` of the relabelled tensor is the site of leg
  -- `pos k` of the original.  Fixing the sites instead would be false.
  record Relabel : Set (p ⊔ a ⊔ b ⊔ c ⊔ ℓ) where
    field
      relabel-price : ∀ {ds es} (r : Relabelling ds es) (T : Tensor ds)
        (i : Index ds) → ¬ (T i ≈ 0#) → (x : Fin (length ds) → P) →
        price (x ∘ Relabelling.pos r) (move r T) ~ price x T

  -- (3) Multiplying two tensors whose legs occupy the same sites.  `_∙_` is
  -- the price monoid operation of the client.
  record Merge (_∙_ : C → C → C) : Set (p ⊔ a ⊔ b ⊔ c ⊔ ℓ) where
    field
      merge-price : ∀ {ds es fs} (z : Zip _*ₙ_ ds es fs)
        (S : Tensor ds) (T : Tensor es) (y : Fin (length fs) → P) →
        price y (kron z S T) ~ (price (y ∘ siteˡ z) S ∙ price (y ∘ siteʳ z) T)

  -- Instantiating the unplaced prices of Arithmetic.SquareValue and
  -- Arithmetic.SquarePreflatBound: one placement per shape.  No law about any
  -- other arity is imposed; each transport above is used only at the shapes the
  -- client names.
  module Shapewise (place : ∀ ds → Fin (length ds) → P) where
    unplaced : ∀ {ds} → Tensor ds → C
    unplaced {ds} T = price (place ds) T

    -- What a client must know about `place` to use a transport: the placement
    -- chosen for the larger shape must restrict to the one chosen for the
    -- smaller.  This is a condition on `place`, not on `price`.
    Agrees : Shape → Shape → Set p
    Agrees ds es = ∀ k → place (ds ++ 1 ∷ es) (skip ds es k) ≡ place (ds ++ es) k
