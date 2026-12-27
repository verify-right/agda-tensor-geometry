{-# OPTIONS --safe --without-K #-}

-- The embedding of a Garnir exchange set.
--
-- For lists A, B of positions in Fin n with A ++ B free of repetitions, the position
-- function  Fin (|A| + |B|) → Fin n  that lists A and then B is an embedding with decidable image
-- (Arithmetic.SignedPermutationExtend.Emb).  Hence every permutation of Fin (|A| + |B|)
-- (for instance a shuffle in R₀ |A| |B|) acts on Fin n by `extend`, fixing every position outside A ++ B.
-- Reference: James, LNM 682, §7 (Young subgroup of a subset).

module Arithmetic.GarnirEmbedding where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; _++_; length; lookup)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-lookup)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Maybe.Base using (Maybe; just; nothing; map)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Arithmetic.SignedPermutationExtend using (Emb)

module _ {n : ℕ} where

  -- list A, then list B
  ιAB : (A B : List (Fin n)) → Fin (length A + length B) → Fin n
  ιAB []      B j       = lookup B j
  ιAB (x ∷ A) B zero    = x
  ιAB (x ∷ A) B (suc i) = ιAB A B i

  -- first index of a position, if any
  preAB : (A B : List (Fin n)) → Fin n → Maybe (Fin (length A + length B))
  preAB []      []      x = nothing
  preAB []      (y ∷ B) x with x ≟ y
  ... | yes _ = just zero
  ... | no  _ = map suc (preAB [] B x)
  preAB (y ∷ A) B       x with x ≟ y
  ... | yes _ = just zero
  ... | no  _ = map suc (preAB A B x)

  ιAB-∈ : ∀ A B j → ιAB A B j ∈ A ++ B
  ιAB-∈ []      B j       = ∈-lookup j
  ιAB-∈ (x ∷ A) B zero    = here refl
  ιAB-∈ (x ∷ A) B (suc i) = there (ιAB-∈ A B i)

  preAB-ι : ∀ A B → Unique (A ++ B) → ∀ j → preAB A B (ιAB A B j) ≡ just j
  preAB-ι []      []      u ()
  preAB-ι []      (y ∷ B) u zero with y ≟ y
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)
  preAB-ι []      (y ∷ B) (y∉ ∷ u) (suc j) with ιAB [] B j ≟ y
  ... | yes e = ⊥-elim (All.lookup y∉ (ιAB-∈ [] B j) (sym e))
  ... | no _ = cong (map suc) (preAB-ι [] B u j)
  preAB-ι (y ∷ A) B       u zero with y ≟ y
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)
  preAB-ι (y ∷ A) B (y∉ ∷ u) (suc j) with ιAB A B j ≟ y
  ... | yes e = ⊥-elim (All.lookup y∉ (ιAB-∈ A B j) (sym e))
  ... | no _ = cong (map suc) (preAB-ι A B u j)

  ι-preAB : ∀ A B {x i} → preAB A B x ≡ just i → ιAB A B i ≡ x
  ι-preAB []      []      ()
  ι-preAB []      (y ∷ B) {x} e with x ≟ y
  ... | yes q = go e q
    where go : ∀ {i} → just zero ≡ just i → x ≡ y → ιAB [] (y ∷ B) i ≡ x
          go refl q' = sym q'
  ... | no _ = go (preAB [] B x) refl e
    where go : ∀ {i} (p : Maybe (Fin (length B))) → preAB [] B x ≡ p → map suc p ≡ just i → ιAB [] (y ∷ B) i ≡ x
          go (just k) q refl = ι-preAB [] B q
          go nothing  q ()
  ι-preAB (y ∷ A) B {x} e with x ≟ y
  ... | yes q = go e q
    where go : ∀ {i} → just zero ≡ just i → x ≡ y → ιAB (y ∷ A) B i ≡ x
          go refl q' = sym q'
  ... | no _ = go (preAB A B x) refl e
    where go : ∀ {i} (p : Maybe (Fin (length A + length B))) → preAB A B x ≡ p → map suc p ≡ just i → ιAB (y ∷ A) B i ≡ x
          go (just k) q refl = ι-preAB A B q
          go nothing  q ()

  -- the Garnir embedding
  garnirEmb : (A B : List (Fin n)) → Unique (A ++ B) → Emb (length A + length B) n
  garnirEmb A B u = record
    { ι = ιAB A B ; pre = preAB A B
    ; pre-ι = preAB-ι A B u ; ι-pre = ι-preAB A B }

  -- E (↑ˡ i) = A!i and E (↑ʳ j) = B!j
  ιAB-left : ∀ A B (i : Fin (length A)) → ιAB A B (i ↑ˡ length B) ≡ lookup A i
  ιAB-left []      B ()
  ιAB-left (x ∷ A) B zero    = refl
  ιAB-left (x ∷ A) B (suc i) = ιAB-left A B i

  ιAB-right : ∀ A B (j : Fin (length B)) → ιAB A B (length A ↑ʳ j) ≡ lookup B j
  ιAB-right []      B j = refl
  ιAB-right (x ∷ A) B j = ιAB-right A B j
