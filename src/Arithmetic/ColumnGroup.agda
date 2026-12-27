{-# OPTIONS --safe --without-K #-}

-- The column group of a tableau, as a duplicate-free list of signed permutations.
--
-- For position data pos : Fin n → Fin ℓ × Col (the cell of each entry), the column group is
--     C = { σ ∈ S_n | σ preserves the column of every entry },
-- the product of the symmetric groups of the columns (James, LNM 682, Def. 3.1; Sagan,
-- The Symmetric Group, 2nd ed., Def. 2.3.2).  It is the decidable filter of
-- `allSPerms n` (Arithmetic.SignedPermutationList) by
--     Cok σ  =  Honest σ  ×  (∀ x → colOf pos (σ⁻¹ x) ≡ colOf pos x),
-- where `Honest σ` says that the stored sign is the sign of the underlying permutation.
-- Proved: `ColumnGroup-unique`, `id-∈-ColumnGroup`, closure under composition
-- (`∘-ColumnGroup`) and under inverses (`inv-ColumnGroup-left`, `inv-ColumnGroup-right`),
-- and `ColumnGroup-cols` (every member preserves columns).  These are the hypotheses of
-- Arithmetic.RightTranslationClosed.right-translation-↭ and Arithmetic.GarnirWiring.

module Arithmetic.ColumnGroup where

open import Data.Bool.Base using (Bool; true; false; _xor_)
import Data.Bool.Properties as BoolP
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
import Data.Fin.Permutation as FP
open import Data.List.Base using (List; filter)
import Data.List.Membership.Setoid as Membership
import Data.List.Membership.Setoid.Properties as MemP
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Any using (Any)
import Data.List.Relation.Unary.Any as Any
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
import Data.List.Relation.Unary.Unique.Setoid.Properties as UniqueSP
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (Inverse)
open import Function.Properties.Inverse using (↔-sym)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Decidable using (Dec; _×?_)

open import Arithmetic.SignedPermutationAction using (SPerm; _∘ₚ_; idₚ)
open SPerm
open import Arithmetic.SignedPermutationList
  using (_≈ₛ_; mk≈; SPermSetoid; allSPerms; allSPerms-unique; allSPerms-complete; Honest)
open _≈ₛ_
open import Arithmetic.PermutationSign using (sgnB; sgnB-∘; sgnB-cong; sgnB-id)
open import Arithmetic.MonotonePermutation using (perm-inj)
open import Arithmetic.GarnirTableau using (colOf; src; InColumnGroup)

private
  to : ∀ {m} → SPerm (Fin m) → Fin m → Fin m
  to p = Inverse.to (π p)

------------------------------------------------------------------------
-- Honest signs

module Honesty {m : ℕ} where

  honest-∘ : ∀ {x y : SPerm (Fin m)} → Honest x → Honest y → Honest (x ∘ₚ y)
  honest-∘ {x} {y} hx hy =
    trans (cong₂ _xor_ hx hy) (sym (sgnB-∘ {g = to x} {h = to y} (λ u v → perm-inj (π x)) (λ u v → perm-inj (π y))))

  honest-resp : ∀ {p q : SPerm (Fin m)} → p ≈ₛ q → Honest p → Honest q
  honest-resp e hp = trans (sym (sign≈ e)) (trans hp (sgnB-cong (fun≈ e)))

  -- sgn σ⁻¹ = sgn σ
  sgnB-inverse : ∀ (x : SPerm (Fin m)) → sgnB (Inverse.from (π x)) ≡ sgnB (to x)
  sgnB-inverse x = xor-false (sgnB (to x)) (sgnB (Inverse.from (π x))) (trans (sym prod) idsign)
    where
    prod : sgnB (λ z → to x (Inverse.from (π x) z)) ≡ sgnB (to x) xor sgnB (Inverse.from (π x))
    prod = (sgnB-∘ {g = to x} {h = Inverse.from (π x)} (λ u v → perm-inj (π x)) (λ u v → perm-inj (↔-sym-perm x)))
      where ↔-sym-perm : ∀ (x : SPerm (Fin m)) → FP.Permutation m m
            ↔-sym-perm x = ↔-sym (π x)
    idsign : sgnB (λ z → to x (Inverse.from (π x) z)) ≡ false
    idsign = trans (sgnB-cong (λ z → FP.inverseʳ (π x))) (sgnB-id m)
    xor-false : ∀ a b → a xor b ≡ false → b ≡ a
    xor-false false false _ = refl
    xor-false true  true  _ = refl
    xor-false false true  ()
    xor-false true  false ()

open Honesty public

------------------------------------------------------------------------

module _ {n ℓ : ℕ} {Col : Set} (_≟C_ : (a b : Col) → Dec (a ≡ b))
         (pos : Fin n → Fin ℓ × Col) where

  Cok : SPerm (Fin n) → Set
  Cok p = Honest p × InColumnGroup pos p

  private
    S = SPermSetoid n

    Cok? : ∀ p → Dec (Cok p)
    Cok? p = (sign p BoolP.≟ sgnB (to p)) ×? FinP.all? (λ x → colOf pos (src pos p x) ≟C colOf pos x)

    from-≈ : ∀ {p q : SPerm (Fin n)} → p ≈ₛ q → ∀ x → Inverse.from (π p) x ≡ Inverse.from (π q) x
    from-≈ {p} {q} e x =
      trans (cong (Inverse.from (π p)) (sym (FP.inverseʳ (π q))))
        (trans (cong (Inverse.from (π p)) (sym (fun≈ e _))) (FP.inverseˡ (π p)))

    Cok-resp : ∀ {p q} → p ≈ₛ q → Cok p → Cok q
    Cok-resp {p} {q} e (h , c) = honest-resp e h ,
      (λ x → subst (λ w → colOf pos w ≡ colOf pos x) (from-≈ e x) (c x))

  -- the column group
  ColumnGroup : List (SPerm (Fin n))
  ColumnGroup = filter Cok? (allSPerms n)

  ColumnGroup-unique : UniqueS.Unique S ColumnGroup
  ColumnGroup-unique = UniqueSP.filter⁺ S Cok? (allSPerms-unique n)

  ColumnGroup-cols : All (InColumnGroup pos) ColumnGroup
  ColumnGroup-cols = All.map proj₂ (AllP.all-filter Cok? (allSPerms n))

  private
    open Membership S using (_∈_)

    ∈-Cok : ∀ {z} → z ∈ ColumnGroup → Cok z
    ∈-Cok {z} m = proj₂ (MemP.∈-filter⁻ S {P = Cok} Cok? Cok-resp {v = z} {xs = allSPerms n} m)

  -- membership in the column group is `Cok`
  ∈-ColumnGroup : ∀ {z} → Cok z → z ∈ ColumnGroup
  ∈-ColumnGroup {z} c = MemP.∈-filter⁺ S {P = Cok} Cok? Cok-resp {v = z} {xs = allSPerms n} (allSPerms-complete z (proj₁ c)) c

  ColumnGroup-∈ : ∀ {z} → z ∈ ColumnGroup → Cok z
  ColumnGroup-∈ = ∈-Cok

  id-∈-ColumnGroup : idₚ ∈ ColumnGroup
  id-∈-ColumnGroup = ∈-ColumnGroup (sym (sgnB-id n) , (λ x → refl))

  ∘-ColumnGroup : ∀ {a b} → a ∈ ColumnGroup → b ∈ ColumnGroup → (a ∘ₚ b) ∈ ColumnGroup
  ∘-ColumnGroup {a} {b} ma mb with ∈-Cok ma | ∈-Cok mb
  ... | ha , ca | hb , cb = ∈-ColumnGroup (honest-∘ {x = a} {b} ha hb ,
    λ x → trans (cb (Inverse.from (π a) x)) (ca x))

  private
    -- the inverse, with the sign of the original
    invS : SPerm (Fin n) → SPerm (Fin n)
    π    (invS p) = ↔-sym (π p)
    sign (invS p) = sign p

    inv-Cok : ∀ {p} → Cok p → Cok (invS p)
    inv-Cok {p} (h , c) = trans h (sym (sgnB-inverse p)) ,
      λ x → trans (sym (c (to p x))) (cong (colOf pos) (FP.inverseˡ (π p)))

  -- left inverse: b ∘ a ≈ id
  inv-ColumnGroup-left : ∀ {a} → a ∈ ColumnGroup → ∃ λ b → b ∈ ColumnGroup × (b ∘ₚ a) ≈ₛ idₚ
  inv-ColumnGroup-left {a} m = invS a , ∈-ColumnGroup {invS a} (inv-Cok {a} (∈-Cok {a} m)) ,
    mk≈ (λ z → FP.inverseˡ (π a)) (xor-self (sign a))
    where
    xor-self : ∀ b → b xor b ≡ false
    xor-self true = refl
    xor-self false = refl

  -- right inverse: a ∘ b ≈ id
  inv-ColumnGroup-right : ∀ {a} → a ∈ ColumnGroup → ∃ λ b → b ∈ ColumnGroup × (a ∘ₚ b) ≈ₛ idₚ
  inv-ColumnGroup-right {a} m = invS a , ∈-ColumnGroup {invS a} (inv-Cok {a} (∈-Cok {a} m)) ,
    mk≈ (λ z → FP.inverseʳ (π a)) (xor-self (sign a))
    where
    xor-self : ∀ b → b xor b ≡ false
    xor-self true = refl
    xor-self false = refl
