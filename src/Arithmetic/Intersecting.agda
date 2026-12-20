{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Corollary A.4(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
-- Finite sites are numbered by Fin n. A mask records a subset without
-- requiring decidable equality of the underlying geometric points.
open import Data.Nat.Base using (ℕ)
module Arithmetic.Intersecting {n : ℕ} where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset
open import Data.Fin.Subset.Properties
open import Data.Fin.Subset.Induction using (Acc; acc; ⊂-wellFounded)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; subst) renaming (sym to ≡-sym)

private
  SiteSet = Subset n

  merge : ∀ {A B C : SiteSet} → A ⊆ C → B ⊆ C → A ∪ B ⊆ C
  merge {A} {B} f g p with x∈p∪q⁻ A B p
  ... | inj₁ a = f a
  ... | inj₂ b = g b

  remove : SiteSet → Fin n → SiteSet
  remove B z = B ∩ ∁ ⁅ z ⁆

  fresh : ∀ B z → z ∉ remove B z
  fresh B z e = x∈∁p⇒x∉p (p∩q⊆q B (∁ ⁅ z ⁆) e) (x∈⁅x⁆ z)

  restore : ∀ B z → z ∈ B → remove B z ∪ ⁅ z ⁆ ≡ B
  restore B z mem = ⊆-antisym
    (merge (p∩q⊆p B (∁ ⁅ z ⁆))
      (λ e → subst (_∈ B) (≡-sym (x∈⁅y⁆⇒x≡y z e)) mem)) back
    where
    back : B ⊆ remove B z ∪ ⁅ z ⁆
    back {x} p with x ∈? ⁅ z ⁆
    ... | yes e = x∈p∪q⁺ (inj₂ e)
    ... | no ne = x∈p∪q⁺ (inj₁ (x∈p∩q⁺ (p , x∉p⇒x∈∁p ne)))

-- Induct from A ∩ B to B, keeping A fixed. The step only adds sites
-- outside A, so the very same shared point works at every stage.
extend : ∀ {p} (A : SiteSet) (P : SiteSet → Set p) →
  (∀ B → B ⊆ A → Nonempty B → P B) →
  (∀ B z → Nonempty B → z ∉ A ∪ B → P B → P (B ∪ ⁅ z ⁆)) →
  ∀ B → Nonempty (A ∩ B) → P B
extend A P base step = λ B → go B (⊂-wellFounded B)
  where
  go : ∀ B → Acc _⊂_ B → Nonempty (A ∩ B) → P B
  go B (acc rec) (w , hit) with nonempty? (B ∩ ∁ A)
  ... | no empty = base B sub (w , p∩q⊆q A B hit)
    where
    sub : B ⊆ A
    sub {x} b with x ∈? A
    ... | yes a = a
    ... | no na = ⊥-elim (empty (x , x∈p∩q⁺ (b , x∉p⇒x∈∁p na)))
  ... | yes (z , e) = subst P (restore B z mem)
      (step R z (w , wr) outside-both (go R (rec smaller) (w , x∈p∩q⁺ (wa , wr))))
    where
    R = remove B z
    mem = p∩q⊆p B (∁ A) e
    absent : z ∉ A
    absent = x∈∁p⇒x∉p (p∩q⊆q B (∁ A) e)
    wa = p∩q⊆p A B hit
    wr : w ∈ R
    wr = x∈p∩q⁺ (p∩q⊆q A B hit , x∉p⇒x∈∁p
      (λ eq → absent (subst (_∈ A) (x∈⁅y⁆⇒x≡y z eq) wa)))
    smaller : R ⊂ B
    smaller = p∩q⊆p B (∁ ⁅ z ⁆) , z , mem , fresh B z
    outside-both : z ∉ A ∪ R
    outside-both h with x∈p∪q⁻ A R h
    ... | inj₁ a = absent a
    ... | inj₂ r = fresh B z r

private
  unchanged : ∀ (A B : SiteSet) z → z ∉ A ∪ B → A ∩ (B ∪ ⁅ z ⁆) ≡ A ∩ B
  unchanged A B z out = ⊆-antisym drop
    (λ h → x∈p∩q⁺ (p∩q⊆p A B h , p⊆p∪q ⁅ z ⁆ (p∩q⊆q A B h)))
    where
    drop : A ∩ (B ∪ ⁅ z ⁆) ⊆ A ∩ B
    drop h with x∈p∩q⁻ A (B ∪ ⁅ z ⁆) h
    ... | a , u with x∈p∪q⁻ B ⁅ z ⁆ u
    ...   | inj₁ b = x∈p∩q⁺ (a , b)
    ...   | inj₂ e = ⊥-elim (out (p⊆p∪q B (subst (_∈ A) (x∈⁅y⁆⇒x≡y z e) a)))

open import Algebra.Bundles using (CommutativeMonoid)

module Prices {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  (δ : SiteSet → Carrier) where

  open import Algebra.Properties.CommutativeSemigroup commutativeSemigroup using (xy∙z≈x∙zy; x∙yz≈y∙xz)
  open import Arithmetic.LinearOverhead M _≤_ ref chain mono using (Archimedean)
  open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
  open import Data.Nat.Base using (zero; suc)

  Copying : Set _
  Copying = ∀ I J z → Nonempty I → I ⊆ J → z ∉ J →
    (δ (J ∪ ⁅ z ⁆) ∙ δ I) ≤ (δ J ∙ δ (I ∪ ⁅ z ⁆))

  Intersecting : Set _
  Intersecting = ∀ A B → Nonempty (A ∩ B) →
    (δ (A ∪ B) ∙ δ (A ∩ B)) ≤ (δ A ∙ δ B)

  -- Only a price of a nonempty intermediate set needs to be cancelled.
  Cancel : Set _
  Cancel = ∀ B → Nonempty B → ∀ x y → (x ∙ δ B) ≤ (y ∙ δ B) → x ≤ y

  private
    swap : ∀ a b c → ((a ∙ b) ∙ c) ≤ ((a ∙ c) ∙ b)
    swap a b c = ref (trans (xy∙z≈x∙zy a b c) (sym (assoc a c b)))

    id≤ : ∀ {x} → x ≤ x
    id≤ = ref refl

  submodular : Cancel → Copying → Intersecting
  submodular cancel copy A = extend A P base step
    where
    P : SiteSet → Set _
    P B = (δ (A ∪ B) ∙ δ (A ∩ B)) ≤ (δ A ∙ δ B)

    base : ∀ B → B ⊆ A → Nonempty B → P B
    base B sub ne rewrite ⊆-antisym {i = A ∪ B} {j = A}
      (merge ⊆-refl sub) (p⊆p∪q B)
      | ⊆-antisym (p∩q⊆q A B) (λ b → x∈p∩q⁺ (sub b , b)) = id≤

    step : ∀ B z → Nonempty B → z ∉ A ∪ B → P B → P (B ∪ ⁅ z ⁆)
    step B z ne out ih rewrite unchanged A B z out | ≡-sym (∪-assoc A B ⁅ z ⁆) =
      cancel B ne (u ∙ i) (δ A ∙ v)
        (chain (swap u i (δ B))
        (chain (mono (copy B (A ∪ B) z ne (q⊆p∪q A B) out) id≤)
        (chain (swap (δ (A ∪ B)) v i)
        (chain (mono ih id≤) (swap (δ A) (δ B) v)))))
      where
      u = δ ((A ∪ B) ∪ ⁅ z ⁆)
      i = δ (A ∩ B)
      v = δ (B ∪ ⁅ z ⁆)

  -- Reuse the same error δ B for every repetition. Moving it through
  -- the sum lets us replace one x by y at a time.
  cancel-price : Archimedean → (∀ B → Nonempty B → ε ≤ δ B) → Cancel
  cancel-price arch positive B ne x y paid = arch x y d estimate
    where
    d = δ B
    repeat : ∀ k → ((k × x) ∙ d) ≤ ((k × y) ∙ d)
    repeat zero = id≤
    repeat (suc k) = chain (ref (assoc x (k × x) d))
      (chain (mono id≤ (repeat k))
      (chain (ref (x∙yz≈y∙xz x (k × y) d))
      (chain (mono id≤ paid)
      (chain (ref (x∙yz≈y∙xz (k × y) y d)) (ref (sym (assoc y (k × y) d)))))))

    estimate : ∀ i → (suc i × x) ≤ ((suc i × y) ∙ d)
    estimate i = chain (ref (sym (identityʳ (suc i × x))))
      (chain (mono id≤ (positive B ne)) (repeat (suc i)))

  from-copying : Archimedean → (∀ B → Nonempty B → ε ≤ δ B) →
    Copying → Intersecting
  from-copying arch positive = submodular (cancel-price arch positive)
