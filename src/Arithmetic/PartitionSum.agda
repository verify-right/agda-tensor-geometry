{-# OPTIONS --safe --without-K #-}
-- Finite sums over the bounded vectors  (y₀, …, y_{a−1}) ∈ {0,…,k}^a.
--
-- `sumVec a k G` is the sum of G v over all vectors v with a entries, each at most k, defined by the first entry:
-- it is a sum over y ∈ Fin (k+1) of the sum for a−1 entries of v ↦ G (y ∷ v).  The set of partitions with at most a rows and
-- parts at most k is the subset of weakly decreasing vectors; a sum over it is the sum over all vectors of a function that
-- is 0 off the decreasing vectors (`Arithmetic.PathCutting`).
--
-- Laws, all by induction on a:
--   `sumVec-cong`    termwise equal functions have equal sums;
--   `sumVec-∑`       a sum over Fin n of functions commutes with `sumVec`;
--   `sumVec-scale`   a constant factor can be taken out;
--   `sumVec-delta`   Σ_v G v · [v = r] = G r  for every vector r with entries at most k.
-- Here [v = r] = `one-if (v ≟ᵛ r)` is the indicator of equality.

module Arithmetic.PartitionSum where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; s≤s)
import Data.Nat.Properties as ℕₚ
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using () renaming (solve to solveℕ; _:*_ to _:*ℕ_; _:=_ to _:=ℕ_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<)
import Data.Fin.Properties as Finₚ
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.Vec.Properties as Vecₚ
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
import Data.Vec.Relation.Binary.Equality.DecPropositional as VecEq
open import Function.Base using (_∘_)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Algebra.Properties.Semiring.Sum ℕₚ.+-*-semiring using (sum-cong-≗; ∑-comm; *-distribˡ-sum) renaming (sum to ∑)
open import Arithmetic.YoungDiagram using (one-if)

private variable
  a n k : ℕ

_≟ᵛ_ : (u v : Vec ℕ a) → Dec (u ≡ v)
_≟ᵛ_ = VecEq._≡?_ ℕₚ._≟_

------------------------------------------------------------------------
-- The indicator of equality

one-if-yes : ∀ {P : Set} (d : Dec P) → P → one-if d ≡ 1
one-if-yes (yes _) _ = refl
one-if-yes (no ¬p) p = Data.Empty.⊥-elim (¬p p)
  where import Data.Empty

one-if-no : ∀ {P : Set} (d : Dec P) → ¬ P → one-if d ≡ 0
one-if-no (yes p) ¬p = Data.Empty.⊥-elim (¬p p)
  where import Data.Empty
one-if-no (no _)  _  = refl

-- The indicator depends only on the truth value.
one-if-cong : ∀ {P Q : Set} (d : Dec P) (e : Dec Q) → (P → Q) → (Q → P) → one-if d ≡ one-if e
one-if-cong (yes p) (yes q) _  _  = refl
one-if-cong (yes p) (no ¬q) pq _  = Data.Empty.⊥-elim (¬q (pq p))
  where import Data.Empty
one-if-cong (no ¬p) (yes q) _  qp = Data.Empty.⊥-elim (¬p (qp q))
  where import Data.Empty
one-if-cong (no _)  (no _)  _  _  = refl

∷-indicator : ∀ (y x : ℕ) (v r : Vec ℕ a) →
  one-if ((y ∷ v) ≟ᵛ (x ∷ r)) ≡ one-if (y ℕₚ.≟ x) * one-if (v ≟ᵛ r)
∷-indicator y x v r = go (y ℕₚ.≟ x) (v ≟ᵛ r)
  where
    go : (dy : Dec (y ≡ x)) (dv : Dec (v ≡ r)) → one-if ((y ∷ v) ≟ᵛ (x ∷ r)) ≡ one-if dy * one-if dv
    go (yes refl) (yes refl) = one-if-yes ((y ∷ v) ≟ᵛ (y ∷ v)) refl
    go (yes refl) (no ¬e)    = one-if-no ((y ∷ v) ≟ᵛ (y ∷ r)) (λ e → ¬e (Vecₚ.∷-injectiveʳ e))
    go (no ¬e)    dv         = trans (one-if-no ((y ∷ v) ≟ᵛ (x ∷ r)) (λ e → ¬e (Vecₚ.∷-injectiveˡ e))) refl

------------------------------------------------------------------------
-- The sum

-- Summation preserves pointwise equality (the functions are explicit: `sum` is not injective for unification).
∑≗ : ∀ {n} (f g : Fin n → ℕ) → (∀ y → f y ≡ g y) → ∑ f ≡ ∑ g
∑≗ _ _ = sum-cong-≗

mutual
  sumVec : ∀ a → ℕ → (Vec ℕ a → ℕ) → ℕ
  sumVec zero    k G = G []
  sumVec (suc a) k G = ∑ (slice a k G)

  -- The terms of the sum over the first entry.
  slice : ∀ a k → (Vec ℕ (suc a) → ℕ) → Fin (suc k) → ℕ
  slice a k G y = sumVec a k (λ v → G (toℕ y ∷ v))

sumVec-cong : ∀ a k {G H : Vec ℕ a → ℕ} → (∀ v → G v ≡ H v) → sumVec a k G ≡ sumVec a k H
sumVec-cong zero    k e = e []
sumVec-cong (suc a) k {G} {H} e = ∑≗ (slice a k G) (slice a k H) (λ y → sumVec-cong a k (λ v → e (toℕ y ∷ v)))

sumVec-∑ : ∀ a k {n} (f : Fin n → Vec ℕ a → ℕ) →
  sumVec a k (λ v → ∑ (λ j → f j v)) ≡ ∑ (λ j → sumVec a k (f j))
sumVec-∑ zero    k f = refl
sumVec-∑ (suc a) k f =
  trans (∑≗ (slice a k (λ v → ∑ (λ j → f j v))) (λ y → ∑ (λ j → sumVec a k (λ v → f j (toℕ y ∷ v))))
            (λ y → sumVec-∑ a k (λ j v → f j (toℕ y ∷ v))))
        (∑-comm (λ (y : Fin (suc k)) (j : Fin _) → sumVec a k (λ v → f j (toℕ y ∷ v))))

sumVec-scale : ∀ a k c (G : Vec ℕ a → ℕ) → sumVec a k (λ v → c * G v) ≡ c * sumVec a k G
sumVec-scale zero    k c G = refl
sumVec-scale (suc a) k c G =
  trans (∑≗ (slice a k (λ v → c * G v)) (λ y → c * slice a k G y)
            (λ y → sumVec-scale a k c (λ v → G (toℕ y ∷ v))))
        (sym (*-distribˡ-sum c (slice a k G)))

sumVec-zero : ∀ a k → sumVec a k (λ _ → 0) ≡ 0
sumVec-zero a k = sumVec-scale a k 0 (λ _ → 0)

------------------------------------------------------------------------
-- The equality indicator selects one term

private
  ∑-zero : ∀ {n} (f : Fin n → ℕ) → (∀ y → f y ≡ 0) → ∑ f ≡ 0
  ∑-zero {zero}  f z = refl
  ∑-zero {suc n} f z = trans (cong₂ _+_ (z zero) (∑-zero (f ∘ suc) (z ∘ suc))) refl

  select : ∀ n x (T : ℕ → ℕ) → x < n → ∑ (λ (y : Fin n) → one-if (toℕ y ℕₚ.≟ x) * T (toℕ y)) ≡ T x
  select (suc n) zero    T _ =
    trans (cong₂ _+_ (cong (_* T 0) (one-if-yes (0 ℕₚ.≟ 0) refl) )
                     (∑-zero (λ (y : Fin n) → one-if (suc (toℕ y) ℕₚ.≟ 0) * T (suc (toℕ y))) (λ y → cong (_* T (suc (toℕ y))) (one-if-no (suc (toℕ y) ℕₚ.≟ 0) (λ ()))))) (trans (ℕₚ.+-identityʳ _) (ℕₚ.*-identityˡ _))
  select (suc n) (suc x) T (s≤s x<n) =
    trans (cong₂ _+_ (cong (_* T 0) (one-if-no (0 ℕₚ.≟ suc x) (λ ()))) 
            (trans (∑≗ (λ (y : Fin n) → one-if (suc (toℕ y) ℕₚ.≟ suc x) * T (suc (toℕ y))) (λ y → one-if (toℕ y ℕₚ.≟ x) * T (suc (toℕ y))) (λ y → cong (_* T (suc (toℕ y)))
                      (one-if-cong (suc (toℕ y) ℕₚ.≟ suc x) (toℕ y ℕₚ.≟ x) ℕₚ.suc-injective (cong suc))))
                   (select n x (λ j → T (suc j)) x<n))) refl

-- Σ_v G v · [v = r] = G r
sumVec-delta : ∀ a k (r : Vec ℕ a) → All (_≤ k) r → (G : Vec ℕ a → ℕ) →
  sumVec a k (λ v → G v * one-if (v ≟ᵛ r)) ≡ G r
sumVec-delta zero    k []      [] G = trans (cong (G [] *_) (one-if-yes ([] ≟ᵛ []) refl)) (ℕₚ.*-identityʳ _)
sumVec-delta (suc a) k (x ∷ r) (x≤k ∷ ins) G =
  trans (∑≗ (slice a k (λ v → G v * one-if (v ≟ᵛ (x ∷ r)))) (λ y → one-if (toℕ y ℕₚ.≟ x) * sumVec a k (λ v → G (toℕ y ∷ v) * one-if (v ≟ᵛ r))) (λ y → trans (sumVec-cong a k (λ v → pointwise (toℕ y) v))
                                 (sumVec-scale a k (one-if (toℕ y ℕₚ.≟ x)) _)))
    (trans (select (suc k) x (λ j → sumVec a k (λ v → G (j ∷ v) * one-if (v ≟ᵛ r))) (s≤s x≤k))
           (sumVec-delta a k r ins (λ v → G (x ∷ v))))
  where
    pointwise : ∀ y v → G (y ∷ v) * one-if ((y ∷ v) ≟ᵛ (x ∷ r)) ≡ one-if (y ℕₚ.≟ x) * (G (y ∷ v) * one-if (v ≟ᵛ r))
    pointwise y v = trans (cong (G (y ∷ v) *_) (∷-indicator y x v r))
      (solveℕ 3 (λ g i j → g :*ℕ (i :*ℕ j) :=ℕ i :*ℕ (g :*ℕ j)) refl (G (y ∷ v)) (one-if (y ℕₚ.≟ x)) (one-if (v ≟ᵛ r)))
