{-# OPTIONS --safe --without-K #-}
-- Cutting standard tableaux at an intermediate shape: counting form.
--
-- A standard tableau of shape σ with n+m boxes is a path ∅ ⊂ … ⊂ μ ⊂ … ⊂ σ.  Cutting it where the shape μ has m boxes gives a
-- tableau of shape μ and a skew tableau of shape σ/μ with n boxes, and conversely (`Arithmetic.SkewTableaux.cutSYT`,
-- `joinSYT`, a bijection).  Summing over the finitely many shapes μ inside the rectangle k^a gives the counting identity
--
--   #SYT_{n+m}(σ)  =  Σ_{μ ⊆ k^a}  #SYT_m(μ) · #SSYT_n(σ/μ)          for σ ⊆ k^a       (`cut-count`),
--
-- where only shapes with |μ| = m contribute, because `cnt m μ = 0` when |μ| ≠ m (`cnt-vanish`, `cut-count-size`).
-- For σ = k^a this is the prefix identity
--
--   #SYT(k^a)  =  Σ_{|μ| = m}  #SYT(μ) · #SYT(k^a / μ),      m + n = a·k        (`prefix-rect`).
--
-- The proof is by induction on n, from the branching recursions of `cnt` and `cntSkew`.  It does not use the bijection;
-- the bijection `cutSYT` shows that both sides count the same set.  The sum over shapes is `sumParts`: the sum over all
-- vectors in {0,…,k}^a (`Arithmetic.PartitionSum`) of a function that is 0 off the weakly decreasing vectors.
-- Not covered here: the identification of #SYT(k^a/μ) with #SYT(μ^c) (`Arithmetic.SkewRotation`).
--
-- Reference: R. P. Stanley, Enumerative Combinatorics, vol. 2, Cambridge Univ. Press 1999, §7.10, §7.21;
-- B. Sagan, The Symmetric Group, 2nd ed., GTM 203, §3.10.

module Arithmetic.PathCutting where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_)
import Data.Nat.Properties as ℕₚ
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Vec.Base using (Vec; []; _∷_; replicate)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Data.Vec.Relation.Unary.Linked using (linked?)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Algebra.Properties.Semiring.Sum ℕₚ.+-*-semiring using (*-distribˡ-sum) renaming (sum to ∑)
open import Arithmetic.YoungDiagram
open import Arithmetic.SYTEnumeration using (enum-SYT; enum-SYT-length)
open import Arithmetic.SkewTableaux
open import Arithmetic.PartitionSum
open import Arithmetic.PrefixLaw using (Inside)
open import Arithmetic.RectangularSYT using (rect; size-rect)

private variable
  a k m n : ℕ

------------------------------------------------------------------------
-- Sums over partitions inside k^a

decr? : (v : Vec ℕ a) → Dec (Decreasing v)
decr? = linked? (λ x y → y ℕₚ.≤? x)

-- A function on partitions, extended by 0 to all vectors.
wtd-aux : (Partition a → ℕ) → (v : Vec ℕ a) → Dec (Decreasing v) → ℕ
wtd-aux F v (yes d) = F (v , d)
wtd-aux F v (no _)  = 0

wtd : (Partition a → ℕ) → Vec ℕ a → ℕ
wtd F v = wtd-aux F v (decr? v)

-- Σ_{μ ⊆ k^a} F μ
sumParts : ∀ a k → (Partition a → ℕ) → ℕ
sumParts a k F = sumVec a k (wtd F)

private
  wtd-cong : ∀ {F G : Partition a → ℕ} → (∀ μ → F μ ≡ G μ) → ∀ v → wtd F v ≡ wtd G v
  wtd-cong {F = F} {G} e v = go (decr? v)
    where
      go : (d : Dec (Decreasing v)) → wtd-aux F v d ≡ wtd-aux G v d
      go (yes d) = e (v , d)
      go (no _)  = refl

  wtd-∑ : ∀ {n} (f : Fin n → Partition a → ℕ) v → wtd (λ μ → ∑ (λ j → f j μ)) v ≡ ∑ (λ j → wtd (f j) v)
  wtd-∑ {n = n} f v = go (decr? v)
    where
      go : (d : Dec (Decreasing v)) → wtd-aux (λ μ → ∑ (λ j → f j μ)) v d ≡ ∑ (λ j → wtd-aux (f j) v d)
      go (yes d) = refl
      go (no _)  = sym (∑-zero (λ (j : Fin n) → 0) (λ _ → refl))

  wtd-indicator : ∀ (F : Partition a → ℕ) (r : Vec ℕ a) v →
    wtd (λ μ → F μ * one-if (rows μ ≟ᵛ r)) v ≡ wtd F v * one-if (v ≟ᵛ r)
  wtd-indicator F r v = go (decr? v)
    where
      go : (d : Dec (Decreasing v)) →
        wtd-aux (λ μ → F μ * one-if (rows μ ≟ᵛ r)) v d ≡ wtd-aux F v d * one-if (v ≟ᵛ r)
      go (yes d) = refl
      go (no _)  = refl

  -- Evaluating at a partition: the decreasing proof is irrelevant.
  wtd-at : ∀ (F : Partition a → ℕ) (σ : Partition a) → wtd F (rows σ) ≡ F σ
  wtd-at F σ = go (decr? (rows σ))
    where
      go : (d : Dec (Decreasing (rows σ))) → wtd-aux F (rows σ) d ≡ F σ
      go (yes d) = cong F (Partition-≡ refl)
      go (no ¬d) = ⊥-elim (¬d (decr σ))

sumParts-cong : ∀ a k {F G : Partition a → ℕ} → (∀ μ → F μ ≡ G μ) → sumParts a k F ≡ sumParts a k G
sumParts-cong a k e = sumVec-cong a k (wtd-cong e)

sumParts-∑ : ∀ a k {n} (f : Fin n → Partition a → ℕ) →
  sumParts a k (λ μ → ∑ (λ j → f j μ)) ≡ ∑ (λ j → sumParts a k (f j))
sumParts-∑ a k f = trans (sumVec-cong a k (wtd-∑ f)) (sumVec-∑ a k (λ j → wtd (f j)))

sumParts-zero : ∀ a k → sumParts a k (λ _ → 0) ≡ 0
sumParts-zero a k = trans (sumVec-cong a k wtd-zero) (sumVec-zero a k)
  where
    wtd-zero : ∀ (v : Vec ℕ a) → wtd (λ _ → 0) v ≡ 0
    wtd-zero v = go (decr? v)
      where
        go : (d : Dec (Decreasing v)) → wtd-aux (λ _ → 0) v d ≡ 0
        go (yes _) = refl
        go (no _)  = refl

-- Σ_{μ ⊆ k^a} F μ · [μ = σ] = F σ,  for σ ⊆ k^a.
sumParts-delta : ∀ a k (σ : Partition a) → Inside k (rows σ) → (F : Partition a → ℕ) →
  sumParts a k (λ μ → F μ * one-if (rows μ ≟ᵛ rows σ)) ≡ F σ
sumParts-delta a k σ ins F =
  trans (sumVec-cong a k (wtd-indicator F (rows σ)))
        (trans (sumVec-delta a k (rows σ) ins (wtd F)) (wtd-at F σ))

------------------------------------------------------------------------
-- Removing a corner keeps the shape inside k^a

dec-inside : ∀ {ν : Vec ℕ a} {j} → Corner ν j → All (_≤ k) ν → All (_≤ k) (dec ν j)
dec-inside here-last (h ∷ [])  = ℕₚ.≤-trans (ℕₚ.n≤1+n _) h ∷ []
dec-inside (here _)  (h ∷ t)   = ℕₚ.≤-trans (ℕₚ.n≤1+n _) h ∷ t
dec-inside (there c) (h ∷ t)   = h ∷ dec-inside c t

------------------------------------------------------------------------
-- The counting identity

-- #SYT_{n+m}(σ) = Σ_{μ ⊆ k^a} #SYT_m(μ) · #SSYT_n(σ/μ)
cut-count : ∀ {a} n m k (σ : Partition a) → Inside k (rows σ) →
  cnt (n + m) σ ≡ sumParts a k (λ μ → cnt m μ * cntSkew n μ σ)
cut-count {a} zero m k σ ins = sym (sumParts-delta _ k σ ins (cnt m))
cut-count {a} (suc n) m k σ ins =
  trans (∑≗ _ _ term)
    (trans (sym (sumParts-∑ a k (λ j μ → cnt m μ * cntSkew-term n μ σ j (corner? (rows σ) j))))
           (sumParts-cong a k (λ μ → sym (*-distribˡ-sum (cnt m μ) (λ j → cntSkew-term n μ σ j (corner? (rows σ) j))))))
  where
    term : ∀ j → cnt-term (n + m) σ j (corner? (rows σ) j)
               ≡ sumParts a k (λ μ → cnt m μ * cntSkew-term n μ σ j (corner? (rows σ) j))
    term j = go (corner? (rows σ) j)
      where
        go : (d : Dec (Corner (rows σ) j)) → cnt-term (n + m) σ j d ≡ sumParts a k (λ μ → cnt m μ * cntSkew-term n μ σ j d)
        go (yes c) = cut-count n m k (remove σ c) (dec-inside c ins)
        go (no _)  = sym (trans (sumParts-cong a k {F = λ μ → cnt m μ * 0} {G = λ _ → 0} (λ μ → ℕₚ.*-zeroʳ (cnt m μ))) (sumParts-zero a k))

-- Only shapes with m boxes contribute.
cnt-vanish : ∀ n (μ : Partition a) → ¬ (size (rows μ) ≡ n) → cnt n μ ≡ 0
cnt-vanish n μ ¬s = trans (sym (enum-SYT-length n μ)) (go (enum-SYT n μ) (λ t → ¬s (SYT-size t)))
  where
    go : (l : List (SYT n μ)) → (SYT n μ → ⊥) → length l ≡ 0
    go []      _ = refl
    go (t ∷ _) f = ⊥-elim (f t)

cut-count-size : ∀ {a} n m k (σ : Partition a) → Inside k (rows σ) →
  cnt (n + m) σ ≡ sumParts a k (λ μ → one-if (size (rows μ) ℕₚ.≟ m) * (cnt m μ * cntSkew n μ σ))
cut-count-size {a} n m k σ ins =
  trans (cut-count n m k σ ins) (sumParts-cong a k (λ μ → pointwise μ (size (rows μ) ℕₚ.≟ m)))
  where
    pointwise : ∀ μ (d : Dec (size (rows μ) ≡ m)) →
      cnt m μ * cntSkew n μ σ ≡ one-if d * (cnt m μ * cntSkew n μ σ)
    pointwise μ (yes _) = sym (ℕₚ.*-identityˡ _)
    pointwise μ (no ¬s) = trans (cong (_* cntSkew n μ σ) (cnt-vanish m μ ¬s)) refl

------------------------------------------------------------------------
-- The prefix identity for the rectangle

inside-rect : ∀ a k → Inside k (replicate a k)
inside-rect zero    k = []
inside-rect (suc a) k = ℕₚ.≤-refl ∷ inside-rect a k

-- #SYT(k^a) = Σ_{μ ⊆ k^a} #SYT_m(μ) · #SSYT_n(k^a/μ),  n + m = a·k.
prefix-rect : ∀ a k n m → n + m ≡ a * k →
  #SYT (rect a k) ≡ sumParts a k (λ μ → cnt m μ * cntSkew n μ (rect a k))
prefix-rect a k n m nm =
  trans (cong (λ s → cnt s (rect a k)) (trans (size-rect a k) (sym nm)))
        (cut-count n m k (rect a k) (inside-rect a k))
