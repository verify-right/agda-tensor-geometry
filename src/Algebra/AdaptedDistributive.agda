{-# OPTIONS --safe --without-K #-}
-- An adapted basis forces distributivity.
--
-- In the coordinates of an adapted basis every member of the family is a coordinate subspace
-- Span S = {x | xᵢ = 0 for i ∉ S}, S a Boolean mask (`Mem`). Coordinate subspaces satisfy the distributive law
--   Span S ∩ (Span T + Span U) ⊆ (Span S ∩ Span T) + (Span S ∩ Span U)
-- with the explicit witness x = x|_{S∧T} + x|_{S∧¬T∧U} (`distribute`): on S∧¬T∧¬U, x = y + z with y, z vanishing there.
-- Meets are `Mem (S ∧ T)` (`meet`). The reverse inclusion holds in every lattice of subspaces. Hence a family of
-- subspaces with an adapted basis generates a distributive lattice; the converse (distributive ⇒ adapted basis) is
-- the join-irreducible construction, experiments/homology/adapted-basis-join-irreducibles.md.
-- The F₂³ arrangement ker x₁, ker x₂, ker x₃, ⟨e₁ + e₂⟩ violates the law (computed in
-- experiments/homology/product_kunneth.py; not formalized), so it has no adapted basis.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.AdaptedDistributive {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false; _∧_; not)
open import Data.Product.Base using (Σ-syntax; _×_; _,_)
import Relation.Binary.PropositionalEquality as P

Vec′ : ℕ → Set c
Vec′ n = Fin n → Carrier

Mask : ℕ → Set
Mask n = Fin n → Bool

Mem : ∀ {n} → Mask n → Vec′ n → Set ℓ
Mem S x = ∀ i → S i P.≡ false → x i ≈ 0#

-- Restriction x|_S.
restrict : ∀ {n} → Mask n → Vec′ n → Vec′ n
restrict S x i with S i
... | true = x i
... | false = 0#

restrict-mem : ∀ {n} (S : Mask n) x → Mem S (restrict S x)
restrict-mem S x i e with S i
restrict-mem S x i () | true
... | false = refl

meet : ∀ {n} (S T : Mask n) x → Mem S x → Mem T x → Mem (λ i → S i ∧ T i) x
meet S T x sx tx i e with S i in eS
... | false = sx i eS
... | true = tx i e

meet-left : ∀ {n} (S T : Mask n) x → Mem (λ i → S i ∧ T i) x → Mem S x
meet-left S T x m i e = m i (P.cong (_∧ T i) e)

meet-right : ∀ {n} (S T : Mask n) x → Mem (λ i → S i ∧ T i) x → Mem T x
meet-right S T x m i e with S i in eS
... | false = m i (P.cong (_∧ T i) eS)
... | true = m i (P.trans (P.cong (_∧ T i) eS) e)

distribute : ∀ {n} (S T U : Mask n) (x y z : Vec′ n) → Mem S x → Mem T y → Mem U z → (∀ i → x i ≈ y i + z i) →
  Σ[ y′ ∈ Vec′ n ] Σ[ z′ ∈ Vec′ n ]
    (Mem (λ i → S i ∧ T i) y′ × Mem (λ i → S i ∧ U i) z′ × (∀ i → x i ≈ y′ i + z′ i))
distribute {n} S T U x y z sx ty uz e =
  restrict ST x , restrict SnTU x , restrict-mem ST x , zmem , sum
  where
  ST SnTU : Mask n
  ST i = S i ∧ T i
  SnTU i = S i ∧ (not (T i) ∧ U i)
  zmem : Mem (λ i → S i ∧ U i) (restrict SnTU x)
  zmem i eq with S i | T i | U i
  ... | false | _ | _ = refl
  ... | true | true | _ = refl
  ... | true | false | true = ⊥-elim′ eq
    where ⊥-elim′ : true P.≡ false → _
          ⊥-elim′ ()
  ... | true | false | false = refl
  sum : ∀ i → x i ≈ restrict ST x i + restrict SnTU x i
  sum i with S i in eS | T i in eT | U i in eU
  ... | false | _ | _ = trans (sx i eS) (sym (+-identityʳ 0#))
  ... | true | true | _ = sym (+-identityʳ _)
  ... | true | false | true = sym (+-identityˡ _)
  ... | true | false | false = trans (e i) (+-cong (ty i eT) (uz i eU))
