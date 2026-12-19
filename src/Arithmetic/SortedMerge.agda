{-# OPTIONS --safe --without-K #-}
-- The prefix sums of a merge of two types are at most the sums of the prefix sums.
--
-- For decreasing, nonnegative integer lists a and b (types of finite abelian p-groups),
--     `merge-P`:   P k (a ⊕ b) ≤ P k a + P k b           for every k.
-- Meaning: the k largest parts of the merged type take at most k parts from a and k from b. This is the
-- `genk` hypothesis of `Arithmetic.ExactSequenceSandwich.Certificate` for a direct sum.
-- Proof. Insertion sort builds a ⊕ b from `x ∷ a` by inserting x into the sorted a' ⊕ b. For any list m and
-- bound B, if both P (k+1) m ≤ B and x + P k m ≤ B then P (k+1) (insert x m) ≤ B (`insert-P`): either x lands in
-- front, giving x + P k m, or it lands below the first part y and the claim follows by induction on m, with the
-- bound B − y. Then in the step case x ≥ every part of a (`P-tail`), and P is monotone in k on nonnegative lists
-- (`P-mono`).
module Arithmetic.SortedMerge where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; -_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Linked using ([]; [-]; _∷_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.Majorization using (P)
open import Arithmetic.SortedConcat using (Decreasing; _⊕_; ≥-order; module S)
import Data.List.Sort.InsertionSort.Base ≥-order as IB
open import Arithmetic.TypeSandwich using (Nonneg)

private
  shift : ∀ a b c → a + b ≤ᶻ c → b ≤ᶻ c - a
  shift a b c h = ZP.≤-trans (ZP.≤-reflexive (eq a b)) (ZP.+-monoˡ-≤ (- a) h)
    where eq : ∀ a b → b ≡ (a + b) - a
          eq = solve-∀

  unshift : ∀ a b c → b ≤ᶻ c - a → a + b ≤ᶻ c
  unshift a b c h = ZP.≤-trans (ZP.+-monoʳ-≤ a h) (ZP.≤-reflexive (eq a c))
    where eq : ∀ a c → a + (c - a) ≡ c
          eq = solve-∀

  swap : ∀ x y t → x + (y + t) ≡ y + (x + t)
  swap = solve-∀

insert-P : ∀ x m k B → P (suc k) m ≤ᶻ B → x + P k m ≤ᶻ B → P (suc k) (IB.insert x m) ≤ᶻ B
insert-P x [] k B h₁ h₂ = h₂
insert-P x (y ∷ m) k B h₁ h₂ with y ZP.≤? x
... | yes _ = h₂
... | no _ = go k h₁ h₂
  where
  go : ∀ k → P (suc k) (y ∷ m) ≤ᶻ B → x + P k (y ∷ m) ≤ᶻ B → P (suc k) (y ∷ IB.insert x m) ≤ᶻ B
  go zero g₁ g₂ = g₁
  go (suc j) g₁ g₂ = unshift y _ B (insert-P x m j (B - y) (shift y _ B g₁)
                       (shift y _ B (ZP.≤-trans (ZP.≤-reflexive (swap y x _)) g₂)))

private
  P-nil : ∀ j → P j ([] {A = ℤ}) ≡ 0ℤ
  P-nil zero = PE.refl
  P-nil (suc j) = PE.refl

  tail-dec : ∀ {x a} → Decreasing (x ∷ a) → Decreasing a
  tail-dec [-] = []
  tail-dec (_ ∷ d) = d

-- P is monotone in k on nonnegative lists.
P-mono : ∀ b j → Nonneg b → P j b ≤ᶻ P (suc j) b
P-mono [] j _ = ZP.≤-reflexive (PE.trans (P-nil j) (PE.sym (P-nil (suc j))))
P-mono (y ∷ b) zero (py ∷ _) = ZP.≤-trans (ZP.≤-reflexive PE.refl) (ZP.≤-trans py (ZP.≤-reflexive (PE.sym (ZP.+-identityʳ y))))
P-mono (y ∷ b) (suc i) (_ ∷ nb) = ZP.+-monoʳ-≤ y (P-mono b i nb)

-- In a decreasing nonnegative list x ∷ a, the first k+1 parts of a are at most x plus the first k.
P-tail : ∀ x a j → Nonneg (x ∷ a) → Decreasing (x ∷ a) → P (suc j) a ≤ᶻ x + P j a
P-tail x [] j (px ∷ _) _ = ZP.≤-trans (ZP.≤-reflexive (P-nil (suc j))) (ZP.≤-trans px (ZP.≤-trans (ZP.≤-reflexive (PE.sym (ZP.+-identityʳ x))) (ZP.+-monoʳ-≤ x (ZP.≤-reflexive (PE.sym (P-nil j))))))
P-tail x (y ∷ a) zero (_ ∷ _) (r ∷ _) = ZP.≤-trans (ZP.+-monoʳ-≤ y (ZP.≤-reflexive PE.refl)) (ZP.+-monoˡ-≤ 0ℤ r)
P-tail x (y ∷ a) (suc i) (_ ∷ nn@(_ ∷ _)) (r ∷ d) =
  ZP.≤-trans (ZP.+-monoʳ-≤ y (ZP.≤-trans (P-tail y a i nn d) (ZP.+-monoˡ-≤ (P i a) r)))
             (ZP.≤-reflexive (swap y x (P i a)))

-- Sorting a decreasing nonnegative list does not increase prefix sums.
sort-P : ∀ b → Decreasing b → Nonneg b → ∀ k → P k (S.sort b) ≤ᶻ P k b
sort-P [] _ _ k = ZP.≤-reflexive PE.refl
sort-P (y ∷ b) d (py ∷ nb) zero = ZP.≤-refl
sort-P (y ∷ b) d nn@(py ∷ nb) (suc k) =
  insert-P y (S.sort b) k (P (suc k) (y ∷ b))
    (ZP.≤-trans (sort-P b (tail-dec d) nb (suc k)) (P-tail y b k nn d))
    (ZP.+-monoʳ-≤ y (sort-P b (tail-dec d) nb k))

-- The prefix sums of a merge are at most the sums of the prefix sums.
merge-P : ∀ a b → Decreasing a → Nonneg a → Nonneg b → Decreasing b → ∀ k → P k (a ⊕ b) ≤ᶻ P k a + P k b
merge-P [] b _ _ nb db k = ZP.≤-trans (sort-P b db nb k) (ZP.≤-reflexive (PE.sym (PE.trans (PE.cong (_+ P k b) (P-nil k)) (ZP.+-identityˡ (P k b)))))
merge-P (x ∷ a) b da na@(px ∷ na′) nb db zero = ZP.≤-refl
merge-P (x ∷ a) b da na@(px ∷ na′) nb db (suc j) =
  insert-P x (a ⊕ b) j (P (suc j) (x ∷ a) + P (suc j) b)
    (ZP.≤-trans (merge-P a b (tail-dec da) na′ nb db (suc j))
       (ZP.+-monoˡ-≤ (P (suc j) b) (P-tail x a j na da)))
    (ZP.≤-trans (ZP.+-monoʳ-≤ x (merge-P a b (tail-dec da) na′ nb db j))
       (ZP.≤-trans (ZP.≤-reflexive (PE.sym (assoc x (P j a) (P j b))))
                   (ZP.+-monoʳ-≤ (x + P j a) (P-mono b j nb))))
  where assoc : ∀ x s t → (x + s) + t ≡ x + (s + t)
        assoc = solve-∀

------------------------------------------------------------------------
-- The certificate of a split extension

open import Data.List.Base using (length)
open import Arithmetic.ConvexFunctional using (trunc; trunc-excess)
open import Arithmetic.Legendre using (excess)
open import Arithmetic.MajorizationClosure using (excess-⊕)
open import Arithmetic.SortedConcat using (⊕-decreasing; ⊕-total; ⊕-length)
open import Arithmetic.TypeSandwich using (nonneg-⊕)
open import Arithmetic.Majorization using (T)
open import Arithmetic.ExactSequenceSandwich using (Certificate)

-- Truncated sums are additive over a merge: trunc + excess = total, and excess and total are additive.
trunc-⊕ : ∀ t a b → trunc t (a ⊕ b) ≡ trunc t a + trunc t b
trunc-⊕ t a b = cancel _ _ (excess t (a ⊕ b)) (
  PE.trans (trunc-excess t (a ⊕ b))
  (PE.trans (⊕-total a b)
  (PE.trans (PE.sym (PE.cong₂ _+_ (trunc-excess t a) (trunc-excess t b)))
  (PE.trans (regroup (trunc t a) (excess t a) (trunc t b) (excess t b))
            (PE.cong (λ u → (trunc t a + trunc t b) + u) (PE.sym (excess-⊕ t a b)))))))
  where
  regroup : ∀ p q r s → (p + q) + (r + s) ≡ (p + r) + (q + s)
  regroup = solve-∀
  cancel : ∀ x y z → x + z ≡ y + z → x ≡ y
  cancel x y z h = PE.trans (eq x z) (PE.trans (PE.cong (_+ (- z)) h) (PE.sym (eq y z)))
    where eq : ∀ x z → x ≡ (x + z) + (- z)
          eq = solve-∀

-- The direct sum of two p-group types of equal length is a certificate for the split extension.
split-certificate : ∀ α β → length α ≡ length β → Decreasing α → Decreasing β → Nonneg α → Nonneg β → Certificate α β (α ⊕ β)
split-certificate α β len dα dβ nα nβ = record
  { len = len ; decα = dα ; decβ = dβ ; decμ = ⊕-decreasing α β
  ; nnα = nα ; nnβ = nβ ; nnμ = nonneg-⊕ α β nα nβ
  ; degree = ⊕-total α β ; parts = ⊕-length α β
  ; layer = λ k → ZP.≤-reflexive (trunc-⊕ (+ k) α β)
  ; genk = λ k → merge-P α β dα nα nβ dβ k }
