{-# OPTIONS --safe --without-K #-}
-- The pair arrays `EPRPair k i j m` are the arrays `EprM P m` of a mask P with exactly two marked legs.
--
-- For a shape fs of length k, `pairMask fs i j` marks the legs at positions i and j.  For i < j < k the shapes
-- `Pshape fs (pairMask fs i j) m` and `dimsPair k i j m` are equal (`pairShape`), and the two arrays agree on
-- corresponding indices.  Hence restriction witnesses transfer in both directions (`pair⇒mask`, `mask⇒pair`);
-- for j < i `restricts-pair-sym` of Tensor.EPRPair supplies the order swap (`pair⇒mask-sym`, `mask⇒pair-sym`).
-- The shape is induced one leg at a time by a predicate on positions, `maskPred f`, so the induction on the list
-- of legs needs no position arithmetic: the tail uses `f ∘ suc`, and `suc n ≡ᵇ suc i` reduces to `n ≡ᵇ i`.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.EPRPairMask {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero; refl; sym; trans)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_; _<_; s≤s)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_)
import Data.Bool.Properties as B
open import Data.Fin.Base using (toℕ)
open import Data.List.Base using (List; []; _∷_; length; tabulate)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; subst)
import Relation.Binary.PropositionalEquality as ≡
open import Tensor.PartitionMask using (Mask)
open import Tensor.Index using (Shape; Index)
open import Tensor.Finite R using (Tensor)
open import Tensor.Restriction R using (Restricts)
open import Tensor.EPRMask R using (Pshape; marks; allEq; EprM)
open import Tensor.EPRPair R using (compℕ; dimsPair; EPRPair; compℕ-cast; restricts-reshape; restricts-pair-sym; ≡ᵇ-comm)

-- The mask marking the legs whose position satisfies f.
maskPred : (ℕ → Bool) → (fs : Shape) → Mask fs
maskPred f []        = tt
maskPred f (d ∷ fs)  = f 0 , maskPred (λ n → f (suc n)) fs

pairPred : ℕ → ℕ → ℕ → Bool
pairPred i j n = (n ≡ᵇ i) ∨ (n ≡ᵇ j)

pairMask : (fs : Shape) → ℕ → ℕ → Mask fs
pairMask fs i j = maskPred (pairPred i j) fs

predShape : ∀ f fs m → Pshape fs (maskPred f fs) m ≡ tabulate {n = length fs} (λ x → if f (toℕ x) then m else 1)
predShape f []        m = refl
predShape f (d ∷ fs)  m = cong ((if f 0 then m else 1) ∷_) (predShape (λ n → f (suc n)) fs m)

pairShape : ∀ fs i j m → Pshape fs (pairMask fs i j) m ≡ dimsPair (length fs) i j m
pairShape fs i j m = predShape (pairPred i j) fs m

------------------------------------------------------------------------
-- Marked coordinates

private
  marks-none : ∀ fs m (x : Index (Pshape fs (maskPred (λ _ → false) fs) m)) → marks (maskPred (λ _ → false) fs) x ≡ []
  marks-none []        m x        = refl
  marks-none (d ∷ fs)  m (a , x)  = marks-none fs m x

  -- One marked leg.
  marks-one : ∀ fs j m (x : Index (Pshape fs (maskPred (λ n → n ≡ᵇ j) fs) m)) → j < length fs →
              marks (maskPred (λ n → n ≡ᵇ j) fs) x ≡ compℕ j x ∷ []
  marks-one []        j        m x        ()
  marks-one (d ∷ fs)  zero     m (a , x)  _ = cong (toℕ a ∷_) (marks-none fs m x)
  marks-one (d ∷ fs)  (suc j)  m (a , x)  (s≤s lt) = marks-one fs j m x lt

  allEq-two : ∀ a b → allEq (a ∷ b ∷ []) ≡ (a ≡ᵇ b)
  allEq-two a b = B.∧-identityʳ (a ≡ᵇ b)

  ≤-zero-absurd : ∀ {j} → j < 0 → ∀ {A : Set} → A
  ≤-zero-absurd ()

-- Two marked legs i < j: the marked coordinates are those at positions i and j.
allEq-pair : ∀ fs i j m (x : Index (Pshape fs (pairMask fs i j) m)) → i < j → j < length fs →
             allEq (marks (pairMask fs i j) x) ≡ (compℕ i x ≡ᵇ compℕ j x)
allEq-pair []        i        j        m x        _ ()
allEq-pair (d ∷ fs)  zero     (suc j)  m (a , x)  _ (s≤s lt) =
  ≡.trans (cong allEq (cong (toℕ a ∷_) (marks-one fs j m x lt))) (allEq-two (toℕ a) (compℕ j x))
allEq-pair (d ∷ fs)  (suc i)  (suc j)  m (a , x)  (s≤s ij) (s≤s lt) = allEq-pair fs i j m x ij lt

------------------------------------------------------------------------
-- Transfer of restriction witnesses

pair⇒mask : ∀ {fs′ T} fs i j m → i < j → j < length fs →
            Restricts {ds = fs′} T (EPRPair (length fs) i j m) → Restricts T (EprM (pairMask fs i j) m)
pair⇒mask {T = T} fs i j m ij jk =
  restricts-reshape (sym e) {B = EPRPair (length fs) i j m} {B′ = EprM (pairMask fs i j) m} entry
  where
  e = pairShape fs i j m
  entry : ∀ x → EPRPair (length fs) i j m x ≈ EprM (pairMask fs i j) m (subst Index (sym e) x)
  entry x = reflexive (≡.trans (cong (λ b → if b then 1# else 0#) (cong₂ _≡ᵇ_ (sym (compℕ-cast (sym e) i x)) (sym (compℕ-cast (sym e) j x))))
              (cong (λ b → if b then 1# else 0#) (sym (allEq-pair fs i j m (subst Index (sym e) x) ij jk))))

mask⇒pair : ∀ {fs′ T} fs i j m → i < j → j < length fs →
            Restricts {ds = fs′} T (EprM (pairMask fs i j) m) → Restricts T (EPRPair (length fs) i j m)
mask⇒pair {T = T} fs i j m ij jk =
  restricts-reshape e {B = EprM (pairMask fs i j) m} {B′ = EPRPair (length fs) i j m} entry
  where
  e = pairShape fs i j m
  entry : ∀ x → EprM (pairMask fs i j) m x ≈ EPRPair (length fs) i j m (subst Index e x)
  entry x = reflexive (≡.trans (cong (λ b → if b then 1# else 0#) (allEq-pair fs i j m x ij jk))
              (cong (λ b → if b then 1# else 0#) (cong₂ _≡ᵇ_ (sym (compℕ-cast e i x)) (sym (compℕ-cast e j x)))))

-- Either order of the pair.
pair⇒mask-sym : ∀ {fs′ T} fs i j m → j < i → i < length fs →
                Restricts {ds = fs′} T (EPRPair (length fs) i j m) → Restricts T (EprM (pairMask fs j i) m)
pair⇒mask-sym fs i j m ji ik r = pair⇒mask fs j i m ji ik (restricts-pair-sym (length fs) i j m r)

mask⇒pair-sym : ∀ {fs′ T} fs i j m → j < i → i < length fs →
                Restricts {ds = fs′} T (EprM (pairMask fs j i) m) → Restricts T (EPRPair (length fs) i j m)
mask⇒pair-sym fs i j m ji ik r = restricts-pair-sym (length fs) j i m (mask⇒pair fs j i m ji ik r)
