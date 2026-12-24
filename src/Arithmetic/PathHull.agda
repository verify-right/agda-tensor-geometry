{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Corollary A.4(b,c).
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
-- A finite universe can include auxiliary points used in segment proofs.
open import Data.Nat.Base using (ℕ)
module Arithmetic.PathHull {n : ℕ} where

open import Arithmetic.Intersecting {n} using (extend; merge; module Prices)
open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset
open import Data.Fin.Subset.Properties
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_; _×_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.ClosureOperator using (ClosureOperator)
open import Relation.Binary.PropositionalEquality using (subst) renaming (sym to ≡-sym)

private
  Site = Fin n
  Mask = Subset n

pair : Site → Site → Mask
pair p q = ⁅ p ⁆ ∪ ⁅ q ⁆

private
  sing : ∀ {p : Site} {A} → p ∈ A → ⁅ p ⁆ ⊆ A
  sing {p} {A} h e = subst (_∈ A) (≡-sym (x∈⁅y⁆⇒x≡y p e)) h

  left : ∀ p q → p ∈ pair p q
  left p q = p⊆p∪q ⁅ q ⁆ (x∈⁅x⁆ p)

  right : ∀ p q → q ∈ pair p q
  right p q = q⊆p∪q ⁅ p ⁆ ⁅ q ⁆ (x∈⁅x⁆ q)

vertices : Site → List Site → Mask
vertices p [] = ⁅ p ⁆
vertices p (q ∷ xs) = pair p q ∪ vertices q xs

start : ∀ p xs → p ∈ vertices p xs
start p [] = x∈⁅x⁆ p
start p (q ∷ xs) = p⊆p∪q (vertices q xs) (left p q)

module Geometry {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  (δ : Mask → Carrier)
  (sub : Prices.Intersecting M _≤_ ref chain mono δ)
  (point : ∀ p → δ ⁅ p ⁆ ≈ ε)
  (grows : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤ δ B) where

  -- Pair prices give the distance. In Eto this is A.1(d).
  d : Site → Site → Carrier
  d p q = δ (pair p q)

  length : Site → List Site → Carrier
  length p [] = ε
  length p (q ∷ xs) = d p q ∙ length q xs

  private
    id≤ : ∀ {x} → x ≤ x
    id≤ = ref refl

  pair-bound : ∀ {p q A} → p ∈ A → q ∈ A → d p q ≤ δ A
  pair-bound {p} {q} h k = grows (p , left p q) (merge (sing h) (sing k))

  join-bound : ∀ A B → Nonempty (A ∩ B) → δ (A ∪ B) ≤ (δ A ∙ δ B)
  join-bound A B (p , h) = chain (ref (sym (identityʳ (δ (A ∪ B)))))
    (chain (mono id≤ (chain (ref (sym (point p)))
      (grows (p , x∈⁅x⁆ p) (sing h)))) (sub A B (p , h)))

  -- Repeated sites are allowed. Each edge meets the suffix at q.
  path : ∀ p xs → δ (vertices p xs) ≤ length p xs
  path p [] = ref (point p)
  path p (q ∷ xs) = chain (join-bound (pair p q) (vertices q xs)
    (q , x∈p∩q⁺ (right p q , start q xs))) (mono id≤ (path q xs))

  -- The reverse triangle bound is all the segment argument needs.
  Between : Site → Site → Site → Set _
  Between p z q = (d p z ∙ d z q) ≤ d p q

  -- A certificate is a finite tree of binary segment constructions.
  -- All intermediate sites must belong to the ambient Fin n.
  data Hull (A : Mask) : Site → Set o where
    given : ∀ {p} → p ∈ A → Hull A p
    segment : ∀ {p z q} → Hull A p → Hull A q → Between p z q → Hull A z

  hull-closure : ClosureOperator (λ A p → p ∈ A) Hull
  hull-closure = record { return = given ; bind = bind }
    where
    bind : ∀ {A B z} → (∀ {p} → p ∈ A → Hull B p) → Hull A z → Hull B z
    bind f (given p)         = f p
    bind f (segment x y btw) = segment (bind f x) (bind f y) btw

  module Closure (cancel : Prices.Cancel M _≤_ ref chain mono δ) where
    insert : ∀ {p q A} z → p ∈ A → q ∈ A → Between p z q → δ (A ∪ ⁅ z ⁆) ≤ δ A
    insert {p} {q} {A} z pa qa line =
      cancel (pair p q) (p , left p q) (δ (A ∪ ⁅ z ⁆)) (δ A)
        (chain (mono larger common) (chain (sub A T (p , x∈p∩q⁺ (pa , pt)))
          (mono id≤ (chain triangle line))))
      where
      T = pair p z ∪ pair z q
      pt : p ∈ T
      pt = p⊆p∪q (pair z q) (left p z)
      qt : q ∈ T
      qt = q⊆p∪q (pair p z) (pair z q) (right z q)
      zt : z ∈ T
      zt = p⊆p∪q (pair z q) (right p z)
      triangle : δ T ≤ (d p z ∙ d z q)
      triangle = join-bound (pair p z) (pair z q)
        (z , x∈p∩q⁺ (right p z , left z q))
      larger : δ (A ∪ ⁅ z ⁆) ≤ δ (A ∪ T)
      larger = grows (p , p⊆p∪q ⁅ z ⁆ pa)
        (merge (p⊆p∪q T) (sing (q⊆p∪q A T zt)))
      common : d p q ≤ δ (A ∩ T)
      common = pair-bound (x∈p∩q⁺ (pa , pt)) (x∈p∩q⁺ (qa , qt))

    -- Temporary endpoints may be discarded by monotonicity.
    adjoin : ∀ {A z} → Hull A z → ∀ B → A ⊆ B → δ (B ∪ ⁅ z ⁆) ≤ δ B
    adjoin (given {p} h) B inc = grows (p , p⊆p∪q ⁅ p ⁆ (inc h))
      (merge ⊆-refl (sing (inc h)))
    adjoin (segment {p} {z} {q} hp hq line) B inc =
      chain (grows (z , q⊆p∪q B ⁅ z ⁆ (x∈⁅x⁆ z))
        (merge (⊆-trans into (p⊆p∪q ⁅ z ⁆)) (q⊆p∪q D ⁅ z ⁆)))
      (chain (insert z pd qd line)
      (chain (adjoin hq C (⊆-trans inc (p⊆p∪q ⁅ p ⁆))) (adjoin hp B inc)))
      where
      C = B ∪ ⁅ p ⁆
      D = C ∪ ⁅ q ⁆
      into : B ⊆ D
      into = ⊆-trans (p⊆p∪q ⁅ p ⁆) (p⊆p∪q ⁅ q ⁆)
      pd : p ∈ D
      pd = p⊆p∪q ⁅ q ⁆ (q⊆p∪q B ⁅ p ⁆ (x∈⁅x⁆ p))
      qd : q ∈ D
      qd = q⊆p∪q C ⁅ q ⁆ (x∈⁅x⁆ q)

    -- Adding any finite family of certified points has zero cost.
    hull-bound : ∀ A C → Nonempty A → (∀ {z} → z ∈ C → Hull A z) →
      δ (A ∪ C) ≤ δ A
    hull-bound A C (p , pa) cert =
      chain (grows (p , pc) (q⊆p∪q A (A ∪ C)))
        (extend A P base step (A ∪ C) (p , x∈p∩q⁺ (pa , pc)) all)
      where
      pc : p ∈ A ∪ C
      pc = p⊆p∪q C pa

      all : ∀ {z} → z ∈ A ∪ C → Hull A z
      all h with x∈p∪q⁻ A C h
      ... | inj₁ a = given a
      ... | inj₂ c = cert c

      P : Mask → Set _
      P B = (∀ {z} → z ∈ B → Hull A z) → δ (A ∪ B) ≤ δ A

      base : ∀ B → B ⊆ A → Nonempty B → P B
      base B inc _ _ = grows (p , p⊆p∪q B pa) (merge ⊆-refl inc)

      step : ∀ B z → Nonempty B → z ∉ A ∪ B → P B → P (B ∪ ⁅ z ⁆)
      step B z _ _ ih h rewrite ≡-sym (∪-assoc A B ⁅ z ⁆) =
        chain (adjoin (h (q⊆p∪q B ⁅ z ⁆ (x∈⁅x⁆ z))) (A ∪ B) (p⊆p∪q B))
          (ih (λ b → h (p⊆p∪q ⁅ z ⁆ b)))

    module Exact (antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y) where
      hull-invariant : ∀ A C → Nonempty A → (∀ {z} → z ∈ C → Hull A z) →
        δ (A ∪ C) ≈ δ A
      hull-invariant A C ne cert = antisym (hull-bound A C ne cert)
        (grows ne (p⊆p∪q C))

      -- The endpoints attain the price and bound every pair in A.
      -- No maximum operation or comparison of distances is needed.
      collinear : ∀ A p q → p ∈ A → q ∈ A →
        (∀ {z} → z ∈ A → Between p z q) →
        (δ A ≈ d p q) × (∀ {x y} → x ∈ A → y ∈ A → d x y ≤ d p q)
      collinear A p q pa qa line = antisym upper (pair-bound pa qa) ,
        λ x y → chain (pair-bound x y) upper
        where
        upper : δ A ≤ d p q
        upper = chain (grows (p , pa) (q⊆p∪q (pair p q) A))
          (hull-bound (pair p q) A (p , left p q)
            (λ h → segment (given (left p q)) (given (right p q)) (line h)))
