{-# OPTIONS --safe --without-K #-}
-- Young diagrams with a fixed number of rows, removable corners and standard Young tableaux as growth paths.
--
-- A partition with at most `a` rows is a weakly decreasing vector ν = (ν₀ ≥ … ≥ ν_{a−1}) of natural numbers; the rows beyond
-- `a` are 0 (`ext`, the zero extension).  Appending a zero row (`pad`) does not change the diagram (`ext-pad`).
-- A box of ν is *removable* (`Corner ν k`) when row k is non-empty and strictly longer than row k+1 (or k is the last row).
-- Removing it gives again a partition (`remove`).
--
-- A standard Young tableau of shape ν with n boxes is a growth path ∅ = ν⁰ ⊂ ν¹ ⊂ … ⊂ νⁿ = ν, each step adding one box.
-- Read backwards, a tableau is a removable corner of ν together with a tableau of the smaller shape (`SYT`, constructor `grow`);
-- this is the branching rule  #SYT(ν) = Σ_{k removable} #SYT(ν − e_k)  (`syt-branch`, an explicit bijection;
-- Sagan, The Symmetric Group, 2nd ed., Springer GTM 203, §3.10 and §3.5).
-- `cnt n ν` is the number of such paths, defined by that recursion; `cnt-branch` states that it satisfies it, and
-- `SYT-size` shows that a tableau of shape ν has exactly `size ν` boxes.
-- Not covered: dominance order, conjugation, hook lengths.

module Arithmetic.YoungDiagram where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s; pred; _+_)
open import Data.Nat.Properties using (_≟_; _≤?_; ≤-refl; ≤-trans; n≤1+n; ≤-pred)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; replicate; lookup; sum)
open import Data.Vec.Relation.Unary.All as All using (All; []; _∷_; all?)
open import Data.Vec.Relation.Unary.Linked as Linked using (Linked; [-]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
import Data.Nat.Properties as ℕₚ
open import Algebra.Properties.CommutativeMonoid.Sum ℕₚ.+-0-commutativeMonoid using () renaming (sum to ∑)

private variable
  a n : ℕ

------------------------------------------------------------------------
-- Partitions with at most a rows

Decreasing : Vec ℕ a → Set
Decreasing = Linked (λ x y → y ≤ x)

record Partition (a : ℕ) : Set where
  constructor _,_
  field
    rows : Vec ℕ a
    decr : Decreasing rows

open Partition public

size : Vec ℕ a → ℕ
size = sum

-- λᵢ for every natural i: the rows beyond the last are empty.
ext : Vec ℕ a → ℕ → ℕ
ext []      i       = 0
ext (x ∷ ν) zero    = x
ext (x ∷ ν) (suc i) = ext ν i

-- Appending an empty row.
pad : Partition a → Partition (suc a)
pad (ν , d) = ν ∷ʳ 0 , pad-decr ν d
  where
    pad-decr : ∀ {a} (ν : Vec ℕ a) → Decreasing ν → Decreasing (ν ∷ʳ 0)
    pad-decr []           d        = [-]
    pad-decr (x ∷ [])     [-]      = z≤n ∷ [-]
    pad-decr (x ∷ y ∷ ν)  (h ∷ d)  = h ∷ pad-decr (y ∷ ν) d

ext-pad : ∀ (ν : Vec ℕ a) i → ext (ν ∷ʳ 0) i ≡ ext ν i
ext-pad []      zero    = refl
ext-pad []      (suc i) = refl
ext-pad (x ∷ ν) zero    = refl
ext-pad (x ∷ ν) (suc i) = ext-pad ν i

size-pad : ∀ (ν : Vec ℕ a) → size (ν ∷ʳ 0) ≡ size ν
size-pad []      = refl
size-pad (x ∷ ν) = cong (x +_) (size-pad ν)

------------------------------------------------------------------------
-- Removable corners

-- Corner ν k: the last box of row k can be removed and the result is again decreasing.
data Corner : ∀ {a} → Vec ℕ a → Fin a → Set where
  here-last : ∀ {x : ℕ}   → Corner (suc x ∷ []) zero
  here      : ∀ {x y m} {ys : Vec ℕ m} → y ≤ x → Corner (suc x ∷ y ∷ ys) zero
  there     : ∀ {x m} {ν : Vec ℕ m} {k} → Corner ν k → Corner (x ∷ ν) (suc k)

-- Decrement row k.
dec : Vec ℕ a → Fin a → Vec ℕ a
dec (x ∷ ν) zero    = pred x ∷ ν
dec (x ∷ ν) (suc k) = x ∷ dec ν k

dec-size : ∀ {ν : Vec ℕ a} {k} → Corner ν k → size ν ≡ suc (size (dec ν k))
dec-size here-last  = refl
dec-size (here _)  = refl
dec-size {ν = x ∷ ν} (there c) = trans (cong (x +_) (dec-size c)) (ℕₚ.+-suc x _)

dec-decr : ∀ {ν : Vec ℕ a} {k} → Corner ν k → Decreasing ν → Decreasing (dec ν k)
dec-decr here-last [-]         = [-]
dec-decr (here y≤x) (_ ∷ d)    = y≤x ∷ d
dec-decr {ν = x ∷ _ ∷ _} (there here-last) (h ∷ d)  = ≤-trans (n≤1+n _) h ∷ [-]
dec-decr {ν = x ∷ _ ∷ _} (there (here y≤x)) (h ∷ d) = ≤-trans (n≤1+n _) h ∷ dec-decr (here y≤x) d
dec-decr {ν = x ∷ _ ∷ _} (there (there c)) (h ∷ d)  = h ∷ dec-decr (there c) d

-- Removing a corner.
remove : (ν : Partition a) {k : Fin a} → Corner (rows ν) k → Partition a
remove (ν , d) {k} c = dec ν k , dec-decr c d

corner? : (ν : Vec ℕ a) (k : Fin a) → Dec (Corner ν k)
corner? (zero  ∷ [])     zero    = no λ ()
corner? (suc x ∷ [])     zero    = yes here-last
corner? (zero  ∷ y ∷ ys) zero    = no λ ()
corner? (suc x ∷ y ∷ ys) zero    with y ≤? x
... | yes p = yes (here p)
... | no ¬p = no λ { (here p) → ¬p p }
corner? (x ∷ ν) (suc k) with corner? ν k
... | yes c = yes (there c)
... | no ¬c = no λ { (there c) → ¬c c }

------------------------------------------------------------------------
-- Standard Young tableaux as growth paths

-- SYT n ν: tableaux of shape ν with n boxes, listed backwards from the last box.
data SYT : ∀ {a} → ℕ → Partition a → Set where
  nil  : ∀ {m} {ν : Partition m} → All (_≡ 0) (rows ν) → SYT 0 ν
  grow : ∀ {n m} {ν : Partition m} {k} (c : Corner (rows ν) k) → SYT n (remove ν c) → SYT (suc n) ν

-- Branching: a tableau with n+1 boxes is a removable corner and a tableau of the smaller shape (H-D).
syt-branch : ∀ {n} (ν : Partition a) →
  SYT (suc n) ν → Σ (Fin _) λ k → Σ (Corner (rows ν) k) λ c → SYT n (remove ν c)
syt-branch ν (grow {k = k} c t) = k , c , t

syt-branch⁻¹ : ∀ {n} (ν : Partition a) →
  (Σ (Fin _) λ k → Σ (Corner (rows ν) k) λ c → SYT n (remove ν c)) → SYT (suc n) ν
syt-branch⁻¹ ν (k , c , t) = grow c t

syt-branch-η : ∀ {n} (ν : Partition a) (t : SYT (suc n) ν) → syt-branch⁻¹ ν (syt-branch ν t) ≡ t
syt-branch-η ν (grow c t) = refl

syt-branch-ε : ∀ {n} (ν : Partition a) (x : Σ (Fin _) λ k → Σ (Corner (rows ν) k) λ c → SYT n (remove ν c)) →
  syt-branch ν (syt-branch⁻¹ ν x) ≡ x
syt-branch-ε ν (k , c , t) = refl

-- The tableau has size ν boxes.
SYT-size : ∀ {n} {ν : Partition a} → SYT n ν → size (rows ν) ≡ n
SYT-size (nil z) = all-zero z
  where
    all-zero : ∀ {a} {ν : Vec ℕ a} → All (_≡ 0) ν → size ν ≡ 0
    all-zero []         = refl
    all-zero (refl ∷ z) = all-zero z
SYT-size {ν = ν} (grow c t) = trans (dec-size c) (cong suc (SYT-size t))

------------------------------------------------------------------------
-- The number of tableaux

one-if : ∀ {P : Set} → Dec P → ℕ
one-if (yes _) = 1
one-if (no  _) = 0

mutual
  -- cnt n ν = number of growth paths of length n from the empty diagram to ν, by the branching recursion.
  cnt : ℕ → Partition a → ℕ
  cnt zero    ν = one-if (all? (λ x → x ≟ 0) (rows ν))
  cnt (suc n) ν = ∑ (λ k → cnt-term n ν k (corner? (rows ν) k))

  cnt-term : ∀ n (ν : Partition a) k → Dec (Corner (rows ν) k) → ℕ
  cnt-term n ν k (yes c) = cnt n (remove ν c)
  cnt-term n ν k (no  _) = 0

-- The branching rule for the numbers: #SYT(ν) = Σ_{k removable} #SYT(ν − e_k).
cnt-branch : ∀ n (ν : Partition a) →
  cnt (suc n) ν ≡ ∑ (λ k → cnt-term n ν k (corner? (rows ν) k))
cnt-branch n ν = refl

-- Number of standard Young tableaux of shape ν.
#SYT : Partition a → ℕ
#SYT ν = cnt (size (rows ν)) ν
