{-# OPTIONS --safe --without-K #-}
-- Skew standard tableaux as growth paths, and the cutting of a path at an intermediate shape.
--
-- A skew standard tableau of shape σ/ν with n boxes is a path ν = ρ⁰ ⊂ ρ¹ ⊂ … ⊂ ρⁿ = σ of partitions with at most `a` rows,
-- each step adding one box.  As for `Arithmetic.YoungDiagram.SYT` the path is read from the top:
-- `SSYT n ν σ` is either empty (`nil`, n = 0, ν = σ) or a removable corner c of σ with a path of length n from ν to `remove σ c`
-- (`grow`).  The ordinary tableaux are the case ν = ∅ (their `nil` asks that every row of the shape is 0).
-- `cntSkew n ν σ` is the number of such paths, defined by the branching recursion
--   #SSYT_{n+1}(σ/ν) = Σ_{k removable} #SSYT_n((σ − e_k)/ν),   #SSYT_0(σ/ν) = [ν = σ].
--
-- Cutting a path of length n+m at step n gives a path of length n from the intermediate shape μ to σ and a path of length m
-- ending in μ.  This is the bijection
--   SSYT (n+m) ν σ  ≅  Σ_μ  SSYT n μ σ × SSYT m ν μ        (`cutSSYT`, `joinSSYT`, with laws `cut∘join`, `join∘cut`)
-- and, for ν = ∅, the same with SYT m μ in place of SSYT m ν μ (`cutSYT`, `joinSYT`).  Both are proved by induction on n from
-- the constructors `nil` and `grow`; the intermediate shape μ is not constrained to have size m, this follows from
-- `SYT-size`/`SSYT-size`.  The sum over the finitely many μ is taken in `Arithmetic.PathCutting`.
--
-- Reference for the branching of skew tableaux:  R. P. Stanley, Enumerative Combinatorics, vol. 2, Cambridge Univ. Press 1999,
-- §7.10 (skew shapes) and §7.21; B. Sagan, The Symmetric Group, 2nd ed., GTM 203, §3.10.

module Arithmetic.SkewTableaux where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (≤-irrelevant; _≟_)
open import Data.Vec.Base using (Vec)
open import Data.Vec.Relation.Unary.Linked using (irrelevant)
import Data.Vec.Relation.Binary.Equality.DecPropositional as VecEq
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
import Data.Nat.Properties as ℕₚ
open import Algebra.Properties.CommutativeMonoid.Sum ℕₚ.+-0-commutativeMonoid using () renaming (sum to ∑)
open import Arithmetic.YoungDiagram

private variable
  a m n : ℕ

------------------------------------------------------------------------
-- Partitions are determined by their rows

Partition-≡ : {ν σ : Partition a} → rows ν ≡ rows σ → ν ≡ σ
Partition-≡ {ν = r , d} {σ = .r , d′} refl = cong (r ,_) (irrelevant ≤-irrelevant d d′)

------------------------------------------------------------------------
-- Skew tableaux

data SSYT : ∀ {a} → ℕ → Partition a → Partition a → Set where
  nil  : ∀ {m} {σ : Partition m} → SSYT 0 σ σ
  grow : ∀ {n m} {ν σ : Partition m} {k} (c : Corner (rows σ) k) → SSYT n ν (remove σ c) → SSYT (suc n) ν σ

-- A path of length n from ν to σ adds n boxes.
SSYT-size : ∀ {ν σ : Partition a} → SSYT n ν σ → size (rows σ) ≡ n + size (rows ν)
SSYT-size nil        = refl
SSYT-size (grow c t) = trans (dec-size c) (cong suc (SSYT-size t))

------------------------------------------------------------------------
-- The number of skew tableaux

private
  _≟ᵛ_ : (u v : Vec ℕ a) → Dec (u ≡ v)
  _≟ᵛ_ = VecEq._≡?_ _≟_

mutual
  cntSkew : ℕ → Partition a → Partition a → ℕ
  cntSkew zero    ν σ = one-if (rows ν ≟ᵛ rows σ)
  cntSkew (suc n) ν σ = ∑ (λ k → cntSkew-term n ν σ k (corner? (rows σ) k))

  cntSkew-term : ∀ n (ν σ : Partition a) k → Dec (Corner (rows σ) k) → ℕ
  cntSkew-term n ν σ k (yes c) = cntSkew n ν (remove σ c)
  cntSkew-term n ν σ k (no _)  = 0

cntSkew-branch : ∀ n (ν σ : Partition a) →
  cntSkew (suc n) ν σ ≡ ∑ (λ k → cntSkew-term n ν σ k (corner? (rows σ) k))
cntSkew-branch n ν σ = refl

------------------------------------------------------------------------
-- Cutting a path

-- Gluing: a path from μ to σ after a path from ν to μ.
joinSSYT : ∀ {ν μ σ : Partition a} → SSYT n μ σ → SSYT m ν μ → SSYT (n + m) ν σ
joinSSYT nil        u = u
joinSSYT (grow c s) u = grow c (joinSSYT s u)

private
  step : ∀ {k} {σ : Partition a} (c : Corner (rows σ) k) {P : Partition a → Set} →
    Σ (Partition a) (λ μ → SSYT n μ (remove σ c) × P μ) → Σ (Partition a) (λ μ → SSYT (suc n) μ σ × P μ)
  step c x = proj₁ x , grow c (proj₁ (proj₂ x)) , proj₂ (proj₂ x)

cutSSYT : ∀ n m (ν σ : Partition a) → SSYT (n + m) ν σ → Σ (Partition a) (λ μ → SSYT n μ σ × SSYT m ν μ)
cutSSYT zero    m ν σ t        = σ , nil , t
cutSSYT (suc n) m ν σ (grow c t) = step c (cutSSYT n m ν (remove _ c) t)

cut∘join-SSYT : ∀ {ν μ σ : Partition a} (s : SSYT n μ σ) (u : SSYT m ν μ) →
  cutSSYT n m ν σ (joinSSYT s u) ≡ (μ , s , u)
cut∘join-SSYT nil        u = refl
cut∘join-SSYT (grow c s) u = cong (step c) (cut∘join-SSYT s u)

join∘cut-SSYT : ∀ n m (ν σ : Partition a) (t : SSYT (n + m) ν σ) →
  joinSSYT (proj₁ (proj₂ (cutSSYT n m ν σ t))) (proj₂ (proj₂ (cutSSYT n m ν σ t))) ≡ t
join∘cut-SSYT zero    m ν σ t        = refl
join∘cut-SSYT (suc n) m ν σ (grow c t) = cong (grow c) (join∘cut-SSYT n m ν (remove _ c) t)

-- The same for ordinary tableaux, ν = ∅.
joinSYT : ∀ {μ σ : Partition a} → SSYT n μ σ → SYT m μ → SYT (n + m) σ
joinSYT nil        u = u
joinSYT (grow c s) u = grow c (joinSYT s u)

cutSYT : ∀ n m (σ : Partition a) → SYT (n + m) σ → Σ (Partition a) (λ μ → SSYT n μ σ × SYT m μ)
cutSYT zero    m σ t          = σ , nil , t
cutSYT (suc n) m σ (grow c t) = step c {SYT _} (cutSYT n m (remove _ c) t)

cut∘join-SYT : ∀ {μ σ : Partition a} (s : SSYT n μ σ) (u : SYT m μ) →
  cutSYT n m σ (joinSYT s u) ≡ (μ , s , u)
cut∘join-SYT nil        u = refl
cut∘join-SYT (grow c s) u = cong (step c {SYT _}) (cut∘join-SYT s u)

join∘cut-SYT : ∀ n m (σ : Partition a) (t : SYT (n + m) σ) →
  joinSYT (proj₁ (proj₂ (cutSYT n m σ t))) (proj₂ (proj₂ (cutSYT n m σ t))) ≡ t
join∘cut-SYT zero    m σ t          = refl
join∘cut-SYT (suc n) m σ (grow c t) = cong (grow c) (join∘cut-SYT n m (remove _ c) t)
