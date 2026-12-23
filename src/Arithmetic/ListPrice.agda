{-# OPTIONS --safe --without-K #-}
-- A price on lists of points of ℚ², and its restriction to every finite universe.
--
-- Eto, The Integers We Thought We Knew, Lemma A.6(a) (the price depends on the hull only),
-- with the subadditivity and monotonicity used in Lemmas A.8 and A.9:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `ListPrice δL` states the laws of a price δL : List Point → V directly on lists:
--   hull-inv   lists with the same convex hull have the same price (so δL is constant
--              under permutation and duplication);
--   point      δL [x] = 0;
--   grows      A ⊆ B, A nonempty ⇒ δL A ≤ δL B;
--   sub        δL (A ∪ B) + δL (A ∩ B) ≤ δL A + δL B for nonempty A ∩ B, with the
--              intersection given by its members.
-- Cancellation (x + δ B ≤ y + δ B ⇒ x ≤ y) is a law of every ordered abelian group.
--
-- `Restrict U inj` is the price δ X = δL (members U X) of the sites of a universe
-- U : Vec Point M with distinct entries. It satisfies the mask laws of
-- Arithmetic.Intersecting.Prices (sub, point, grows, cancel), the hypotheses of
-- Arithmetic.PointCutNode.Geom, so mask-level results apply to it.
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Level using () renaming (zero to lzero)
module Arithmetic.ListPrice (G : OrderedAbelianGroup lzero lzero) where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EdgeCutGeometry using (hull-sub)
open import Arithmetic.MaskMembers using (members; members-sites; sites-members)
open import Arithmetic.PlanarHull using (InHull)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; ⁅_⁆; Nonempty; _⊆_; _∪_; _∩_) renaming (_∈_ to _∈ˢ_)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺; x∈p∪q⁻; x∈p∩q⁺; x∈p∩q⁻; x∈⁅x⁆; x∈⁅y⁆⇒x≡y)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open OrderedAbelianGroup G renaming (Carrier to V)

record ListPrice (δL : List Point → V) : Set where
  field
    hull-inv : ∀ {A B} → (∀ {x} → InHull A x → InHull B x) → (∀ {x} → InHull B x → InHull A x) →
      δL A ≡ δL B
    point : ∀ x → δL (x ∷ []) ≡ 0#
    grows : ∀ {A B x} → x ∈ A → (∀ {y} → y ∈ A → y ∈ B) → δL A ≤ δL B
    sub : ∀ {A B I x} → x ∈ I → (∀ {y} → y ∈ I → y ∈ A × y ∈ B) → (∀ {y} → y ∈ A → y ∈ B → y ∈ I) →
      (δL (A ++ B) + δL I) ≤ (δL A + δL B)

  -- Lists with the same members have the same price.
  members-inv : ∀ {A B} → (∀ {y} → y ∈ A → y ∈ B) → (∀ {y} → y ∈ B → y ∈ A) → δL A ≡ δL B
  members-inv AB BA = hull-inv (hull-sub AB) (hull-sub BA)

module Restrict (δL : List Point → V) (P : ListPrice δL) {M : ℕ} (U : Vec Point M)
  (inj : ∀ i j → lookup U i ≡ lookup U j → i ≡ j) where
  open ListPrice P
  open import Arithmetic.Intersecting {M} using (module Prices)

  δ : Subset M → V
  δ X = δL (members (lookup U) X)

  private
    mem⁺ : ∀ {X : Subset M} {i} → i ∈ˢ X → lookup U i ∈ members (lookup U) X
    mem⁺ {X} {i} i∈ = sites-members (lookup U) X (i , i∈ , refl)

    -- Sites are recovered from points by injectivity.
    mem⁻ : ∀ {X : Subset M} {x} → x ∈ members (lookup U) X → ∃ λ i → i ∈ˢ X × lookup U i ≡ x
    mem⁻ {X} m = members-sites (lookup U) X m

    mem-∪ : ∀ (A B : Subset M) {y} → y ∈ members (lookup U) (A ∪ B) → y ∈ (members (lookup U) A ++ members (lookup U) B)
    mem-∪ A B m = go (mem⁻ m)
      where
      go : ∀ {y} → (∃ λ i → i ∈ˢ (A ∪ B) × lookup U i ≡ y) → y ∈ (members (lookup U) A ++ members (lookup U) B)
      go (i , i∈ , refl) = split (x∈p∪q⁻ A B i∈)
        where split : i ∈ˢ A ⊎ i ∈ˢ B → lookup U i ∈ (members (lookup U) A ++ members (lookup U) B)
              split (inj₁ iA) = ∈-++⁺ˡ (mem⁺ iA)
              split (inj₂ iB) = ∈-++⁺ʳ (members (lookup U) A) (mem⁺ iB)

    mem-∪⁻ : ∀ (A B : Subset M) {y} → y ∈ (members (lookup U) A ++ members (lookup U) B) → y ∈ members (lookup U) (A ∪ B)
    mem-∪⁻ A B {y} m = go (∈-++⁻ (members (lookup U) A) m)
      where
      go : y ∈ members (lookup U) A ⊎ y ∈ members (lookup U) B → y ∈ members (lookup U) (A ∪ B)
      go (inj₁ mA) = from (mem⁻ mA)
        where from : (∃ λ i → i ∈ˢ A × lookup U i ≡ y) → y ∈ members (lookup U) (A ∪ B)
              from (i , i∈ , refl) = mem⁺ (x∈p∪q⁺ (inj₁ i∈))
      go (inj₂ mB) = from (mem⁻ mB)
        where from : (∃ λ i → i ∈ˢ B × lookup U i ≡ y) → y ∈ members (lookup U) (A ∪ B)
              from (i , i∈ , refl) = mem⁺ (x∈p∪q⁺ (inj₂ i∈))

    mem-∩ : ∀ (A B : Subset M) {y} → y ∈ members (lookup U) (A ∩ B) → y ∈ members (lookup U) A × y ∈ members (lookup U) B
    mem-∩ A B m = go (mem⁻ m)
      where
      go : ∀ {y} → (∃ λ i → i ∈ˢ (A ∩ B) × lookup U i ≡ y) → y ∈ members (lookup U) A × y ∈ members (lookup U) B
      go (i , i∈ , refl) = let a , b = x∈p∩q⁻ A B i∈ in mem⁺ a , mem⁺ b

    mem-∩⁻ : ∀ (A B : Subset M) {y} → y ∈ members (lookup U) A → y ∈ members (lookup U) B → y ∈ members (lookup U) (A ∩ B)
    mem-∩⁻ A B mA mB = go (mem⁻ mA) (mem⁻ mB)
      where
      go : ∀ {y} → (∃ λ i → i ∈ˢ A × lookup U i ≡ y) → (∃ λ j → j ∈ˢ B × lookup U j ≡ y) → y ∈ members (lookup U) (A ∩ B)
      go (i , iA , refl) (j , jB , e) = mem⁺ (x∈p∩q⁺ (iA , subst (_∈ˢ B) (inj j i e) jB))

  point-δ : ∀ i → δ ⁅ i ⁆ ≡ 0#
  point-δ i = trans (members-inv fwd bwd) (point (lookup U i))
    where
    fwd : ∀ {y} → y ∈ members (lookup U) ⁅ i ⁆ → y ∈ (lookup U i ∷ [])
    fwd m with mem⁻ m
    ... | j , j∈ , refl = here (cong (lookup U) (x∈⁅y⁆⇒x≡y i j∈))
    bwd : ∀ {y} → y ∈ (lookup U i ∷ []) → y ∈ members (lookup U) ⁅ i ⁆
    bwd (here refl) = mem⁺ (x∈⁅x⁆ i)

  grows-δ : ∀ {A B : Subset M} → Nonempty A → A ⊆ B → δ A ≤ δ B
  grows-δ {A} {B} (i , i∈) AB = grows (mem⁺ i∈) fwd
    where
    fwd : ∀ {y} → y ∈ members (lookup U) A → y ∈ members (lookup U) B
    fwd m with mem⁻ m
    ... | j , j∈ , refl = mem⁺ (AB j∈)

  sub-δ : Prices.Intersecting commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ
  sub-δ A B (i , i∈) = ≤-trans
    (≤-reflexive (cong (_+ δ (A ∩ B)) (members-inv (mem-∪ A B) (mem-∪⁻ A B))))
    (sub (mem⁺ i∈) (mem-∩ A B) (mem-∩⁻ A B))

  cancel-δ : Prices.Cancel commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ
  cancel-δ B _ x y h = cancelʳ h
