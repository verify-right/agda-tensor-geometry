{-# OPTIONS --safe --without-K #-}
-- Natural numbers inside the semiring of three-leg tensors, and the restriction preorder.
--
-- Over any commutative semiring R, on `Arithmetic.TensorRestrictionSemiring.tensorSemiring R 3`:
--   `_≲_`            S ≲ T  means  T restricts to S  (`T ≳ S`); it contains restriction-equivalence;
--   `≲-isPreorder`, `add-mono`, `mul-mono`   from `restricts-D` and `restricts-K`;
--   `least`          every tensor restricts to the empty tensor, so 0 ≲ T;
--   `natCast-mono`   m ≤ n gives natCast m ≲ natCast n, by induction on ≤;
--   `natT≃PT`        natCast n is restriction-equivalent to the unit tensor ⟨n⟩ of shape (n,n,n);
--   `act-PT`         A, B, C applied to ⟨n⟩ have entries Σ_s A(i,s) B(j,s) C(k,s);
--   `natT-restricts` a decomposition into r pure tensors gives natCast r ≳ T, and conversely `exact-natT`;
--   `bounded`        every tensor of shape a × b × c satisfies T ≲ natCast (a·b) (slice decomposition).
-- Equality in the semiring is mutual restriction, so no field, decidability or quotient is needed.
-- Source: Strassen, "The asymptotic spectrum of tensors", J. reine angew. Math. 384 (1988), §2,
-- https://doi.org/10.1515/crll.1988.384.102.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TensorStrassenNat {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base as N using (ℕ; suc)
open import Data.Nat.Base using () renaming (zero to nzero)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base as V using (Vec)
open import Data.List.Base as L using (List)
open import Data.Product.Base using (_,_; ∃)
open import Data.Unit.Base using (tt)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsPreorder)
import Relation.Binary.PropositionalEquality as PE
import Algebra.StrassenPreorder as SP
open import Tensor.Finite R
open import Tensor.Decomposition R using (Exact)
open import Tensor.Restriction R using (Restricts; restricts; restricts-refl; restricts-trans; restricts-congʳ)
open import Tensor.Rank R using (exact-restricts)
open import Tensor.Legwise using (Zip; leg; end)
open import Arithmetic.CopyRestriction R using (unit; unit-entry)
open import Arithmetic.TensorRestrictionSemiring R 3
open import Arithmetic.TensorDirectLaws R using (restricts-D; D)
open import Arithmetic.TensorKronLaws R using (restricts-K)
open import Arithmetic.TensorStrassenUnit R
import Arithmetic.DirectEntry R as DE
private module TS = CommutativeSemiring tensorSemiring

------------------------------------------------------------------------
-- The restriction preorder

infix 4 _≲_
_≲_ : Rel PTensor (c ⊔ ℓ)
S ≲ T = T ≳ S

≲-refl : ∀ {X} → X ≲ X
≲-refl {X} = restricts-refl (tensor X)

≲-trans : ∀ {X Y Z} → X ≲ Y → Y ≲ Z → X ≲ Z
≲-trans p q = restricts-trans q p

≲-reflexive : ∀ {X Y} → X ≃ Y → X ≲ Y
≲-reflexive = back

≲-isPreorder : IsPreorder _≃_ _≲_
≲-isPreorder = record { isEquivalence = TS.isEquivalence ; reflexive = ≲-reflexive ; trans = ≲-trans }

-- Restriction respects restriction-equivalence on both sides.
≲-resp : ∀ {X X′ Y Y′} → X ≃ X′ → Y ≃ Y′ → X ≲ Y → X′ ≲ Y′
≲-resp e f p = ≲-trans (≲-reflexive (TS.sym e)) (≲-trans p (≲-reflexive f))

add-mono : ∀ {a b a′ b′} → a ≲ b → a′ ≲ b′ → (a ⊕ a′) ≲ (b ⊕ b′)
add-mono = restricts-D

mul-mono : ∀ {a b a′ b′} → a ≲ b → a′ ≲ b′ → (a ⊗ a′) ≲ (b ⊗ b′)
mul-mono = restricts-K

-- Every tensor restricts to the empty tensor.
least : ∀ X → 𝟘 ≲ X
least ((a V.∷ b V.∷ c V.∷ V.[]) ,ᵖ T) = restricts ((λ ()) ∷ ((λ ()) ∷ ((λ ()) ∷ []))) (λ { (() , _) })

------------------------------------------------------------------------
-- Natural numbers

natT : ℕ → PTensor
natT = SP.natCast tensorSemiring

natCast-mono : ∀ {m n} → m N.≤ n → natT m ≲ natT n
natCast-mono N.z≤n = least _
natCast-mono (N.s≤s p) = add-mono (≲-refl {𝟙}) (natCast-mono p)

-- The unit tensor ⟨n⟩ of shape (n,n,n).
PT : ℕ → PTensor
PT m = (m V.∷ m V.∷ m V.∷ V.[]) ,ᵖ unit m (m L.∷ m L.∷ m L.∷ L.[])

private
  -- ⟨m⟩(i,j,k) = δ(i,j) δ(i,k).
  ent : ∀ {m} (i j k : Fin m) → unit m (m L.∷ m L.∷ m L.∷ L.[]) (i , j , k , tt) ≈ I i j * (I i k * 1#)
  ent {m} i j k = unit-entry {m} {m} {m L.∷ m L.∷ L.[]} i (j , k , tt)

  z0 : Fin 1
  z0 = F.zero

  zipS : ∀ n → Zip N._+_ (1 L.∷ 1 L.∷ 1 L.∷ L.[]) (n L.∷ n L.∷ n L.∷ L.[]) (suc n L.∷ suc n L.∷ suc n L.∷ L.[])
  zipS n = leg (leg (leg end))

  mixed : ∀ n (x : Index (suc n L.∷ suc n L.∷ suc n L.∷ L.[])) →
    DE.HasLeft (zipS n) x → DE.HasRight (zipS n) x →
    tensor (𝟙 ⊕ PT n) x ≈ 0#
  mixed n x hl hr = DE.direct-mixed (zipS n) (tensor 𝟙) (tensor (PT n)) hl hr

-- ⟨1+n⟩ and 1 ⊕ ⟨n⟩ have the same entries.
PT-suc-entry : ∀ n (x : Index (suc n L.∷ suc n L.∷ suc n L.∷ L.[])) →
  tensor (𝟙 ⊕ PT n) x ≈ tensor (PT (suc n)) x
PT-suc-entry n (F.zero , F.zero , F.zero , tt) =
  trans (DE.direct-inl (leg (leg end)) (tensor 𝟙) (tensor (PT n)) (z0 , z0 , z0 , tt))
        (sym (trans (ent {suc n} F.zero F.zero F.zero) (trans (*-identityˡ _) (*-identityˡ _))))
PT-suc-entry n (F.zero , F.zero , F.suc c , tt) =
  trans (mixed n (F.zero , F.zero , F.suc c , tt) (DE.here PE.refl) (DE.there (DE.there (DE.here PE.refl))))
        (sym (trans (ent {suc n} F.zero F.zero (F.suc c)) (trans (*-identityˡ _) (zeroˡ _))))
PT-suc-entry n (F.zero , F.suc b , c , tt) =
  trans (mixed n (F.zero , F.suc b , c , tt) (DE.here PE.refl) (DE.there (DE.here PE.refl)))
        (sym (trans (ent {suc n} F.zero (F.suc b) c) (zeroˡ _)))
PT-suc-entry n (F.suc a , F.zero , c , tt) =
  trans (mixed n (F.suc a , F.zero , c , tt) (DE.there (DE.here PE.refl)) (DE.here PE.refl))
        (sym (trans (ent {suc n} (F.suc a) F.zero c) (zeroˡ _)))
PT-suc-entry n (F.suc a , F.suc b , F.zero , tt) =
  trans (mixed n (F.suc a , F.suc b , F.zero , tt) (DE.there (DE.there (DE.here PE.refl))) (DE.here PE.refl))
        (sym (trans (ent {suc n} (F.suc a) (F.suc b) F.zero) (trans (*-cong refl (zeroˡ _)) (zeroʳ _))))
PT-suc-entry n (F.suc a , F.suc b , F.suc c , tt) =
  trans (DE.direct-inr (leg (leg end)) (tensor 𝟙) (tensor (PT n)) (a , b , c , tt))
        (trans (ent a b c) (sym (ent {suc n} (F.suc a) (F.suc b) (F.suc c))))

PT-suc : ∀ n → (𝟙 ⊕ PT n) ≃ PT (suc n)
PT-suc n = equiv
  (restricts-congʳ (PT-suc-entry n) (restricts-refl (tensor (𝟙 ⊕ PT n))))
  (restricts-congʳ (λ x → sym (PT-suc-entry n x)) (restricts-refl (tensor (PT (suc n)))))

PT-zero : PT 0 ≃ 𝟘
PT-zero = equiv (least (PT 0)) (restricts (idMaps _) (λ { (() , _) }))

-- natCast n is restriction-equivalent to the unit tensor ⟨n⟩.
natT≃PT : ∀ n → natT n ≃ PT n
natT≃PT nzero = TS.sym PT-zero
natT≃PT (suc n) = TS.trans (TS.+-cong TS.refl (natT≃PT n)) (PT-suc n)

-- Action on ⟨m⟩: (A,B,C)⟨m⟩ (i,j,k) = Σ_s A(i,s) B(j,s) C(k,s).
act-PT : ∀ {m n} (A B C : Matrix n m) (i j k : Fin n) →
  act (A ∷ (B ∷ (C ∷ []))) (tensor (PT m)) (i , j , k , tt) ≈ sum {m} (λ s → A i s * (B j s * (C k s * 1#)))
act-PT {m} A B C i j k = act-unit (m L.∷ m L.∷ m L.∷ L.[]) (A ∷ (B ∷ (C ∷ []))) (i , j , k , tt)

-- n pure tensors summing to T give natCast n ≳ T, and conversely.
natT-restricts : ∀ {a b c} {T : Tensor (a L.∷ b L.∷ c L.∷ L.[])} {r} →
  Exact T r → natT r ≳ ((a V.∷ b V.∷ c V.∷ V.[]) ,ᵖ T)
natT-restricts {r = r} e = restricts-trans (forth (natT≃PT r)) (restricts-exact e)

exact-natT : ∀ {a b c} {T : Tensor (a L.∷ b L.∷ c L.∷ L.[])} {r} →
  natT r ≳ ((a V.∷ b V.∷ c V.∷ V.[]) ,ᵖ T) → Exact T r
exact-natT {r = r} h = exact-restricts (restricts-trans (back (natT≃PT r)) h) (exact-unit r (r L.∷ r L.∷ r L.∷ L.[]))

-- Every tensor lies below natCast (a·b).
bounded : ∀ X → ∃ λ n → X ≲ natT n
bounded ((a V.∷ b V.∷ c V.∷ V.[]) ,ᵖ T) = a N.* b , natT-restricts (slice-exact T)
