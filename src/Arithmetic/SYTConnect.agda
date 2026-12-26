{-# OPTIONS --safe --without-K #-}
-- Adjacent-transposition connectivity of standard Young tableaux of one shape.
--
-- Entries j and j+1 of a standard Young tableau T may be exchanged when the result is again standard.  In the growth-path
-- model of `Arithmetic.YoungDiagram` (a tableau read backwards is a list of removable corners), the entries j+1 and j sit
-- in the rows k and k′ of two consecutive corners; exchanging them is legal exactly when the corner k′ of the shape is
-- removable first and the corner k remains removable afterwards.  `Swap` is this relation, applied either to the last
-- two boxes (`swap-top`) or, deeper, to two consecutive boxes below a common set of later boxes (`swap-under`).
-- Legality is the pair of corner proofs `c₁′`, `c₂′`: in a column, for example, the swap is not available.
--
-- Result (`connected`): any two standard Young tableaux of the same shape are joined by a chain of legal swaps.
-- Proof: induction on the number of boxes.  If the last boxes lie in the same row, use the induction hypothesis below it.
-- Otherwise both last corners k₁ ≠ k₂ are corners of the shape, and k₂ stays a corner after removing k₁ (`corner-dec`).
-- Fix any tableau w of the shape with both boxes removed (it exists: `exists-SYT`).  Then
--   t ~ [w, k₂, k₁] ~(swap of the last two boxes)~ [w, k₁, k₂] ~ u.
-- This is the linear-extension (bubble-sort) argument for the poset of boxes; compare Sagan, The Symmetric Group,
-- 2nd ed., GTM 203, §3.5 and §3.10, and Garsia–McLarnan, Relations between Young's natural and the Kazhdan–Lusztig
-- representations of S_n, Adv. Math. 69 (1988).  Source of the use in the seminormal setting: Chen–Yuan arXiv:2611.28474v2.
-- Not covered: the effect of a swap on seminormal vectors (see `Arithmetic.ContentSwapRatio`).

module Arithmetic.SYTConnect where

open import Arithmetic.YoungDiagram
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s; pred; _+_)
open import Data.Nat.Properties as ℕₚ using (≤-trans; n≤1+n; ≤-irrelevant; m+n≡0⇒m≡0; m+n≡0⇒n≡0)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Data.Vec.Relation.Unary.Linked using (Linked; []; [-]; _∷_)
open import Relation.Binary.Construct.Closure.Equivalence using (EqClosure; gmap; return)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
open import Relation.Nullary using (yes; no)

private variable
  a n m : ℕ

------------------------------------------------------------------------
-- Proof irrelevance for shapes and corners

Decreasing-irrelevant : ∀ {ν : Vec ℕ a} (d d′ : Decreasing ν) → d ≡ d′
Decreasing-irrelevant []       []        = refl
Decreasing-irrelevant [-]      [-]       = refl
Decreasing-irrelevant (h ∷ d)  (h′ ∷ d′) = cong₂ _∷_ (≤-irrelevant h h′) (Decreasing-irrelevant d d′)

-- A partition is determined by its rows.
Partition-≡ : {p q : Partition a} → rows p ≡ rows q → p ≡ q
Partition-≡ {p = ν , d} {q = _ , d′} refl = cong (ν ,_) (Decreasing-irrelevant d d′)

Corner-irrelevant : ∀ {ν : Vec ℕ a} {k} (c c′ : Corner ν k) → c ≡ c′
Corner-irrelevant here-last   here-last    = refl
Corner-irrelevant (here p)    (here p′)    = cong here (≤-irrelevant p p′)
Corner-irrelevant (there c)   (there c′)   = cong there (Corner-irrelevant c c′)

all-zero-irrelevant : ∀ {ν : Vec ℕ a} (z z′ : All (_≡ 0) ν) → z ≡ z′
all-zero-irrelevant []        []         = refl
all-zero-irrelevant (p ∷ z)   (p′ ∷ z′)  = cong₂ _∷_ (ℕₚ.≡-irrelevant p p′) (all-zero-irrelevant z z′)

------------------------------------------------------------------------
-- Removing two boxes

-- Removing boxes from two rows commutes.
dec-comm : ∀ (ν : Vec ℕ a) k k′ → dec (dec ν k) k′ ≡ dec (dec ν k′) k
dec-comm (x ∷ ν) zero    zero     = refl
dec-comm (x ∷ ν) zero    (suc k′) = refl
dec-comm (x ∷ ν) (suc k) zero     = refl
dec-comm (x ∷ ν) (suc k) (suc k′) = cong (x ∷_) (dec-comm ν k k′)

-- A second corner survives the removal of the first.
corner-dec : ∀ {ν : Vec ℕ a} {k k′} → Corner ν k → Corner ν k′ → k ≢ k′ → Corner (dec ν k) k′
corner-dec here-last   here-last   ne = ⊥-elim (ne refl)
corner-dec (here p)    (here q)    ne = ⊥-elim (ne refl)
corner-dec (here p)    (there c′)  ne = there c′
corner-dec (there c)   (there c′)  ne = there (corner-dec c c′ (λ e → ne (cong suc e)))
corner-dec {ν = suc x ∷ y ∷ ys} (there here-last)      (here q) ne =
  here (≤-trans (ℕₚ.pred[n]≤n) q)
corner-dec {ν = suc x ∷ y ∷ ys} (there (here p))      (here q) ne =
  here (≤-trans (n≤1+n _) q)
corner-dec {ν = suc x ∷ y ∷ ys} (there (there c))     (here q) ne = here q

------------------------------------------------------------------------
-- Existence of a tableau of every shape

size-zero⇒all-zero : ∀ (ν : Vec ℕ a) → size ν ≡ 0 → All (_≡ 0) ν
size-zero⇒all-zero []       eq = []
size-zero⇒all-zero (x ∷ ν)  eq = m+n≡0⇒m≡0 x eq ∷ size-zero⇒all-zero ν (m+n≡0⇒n≡0 x eq)

-- A partition with a box has a removable corner.
corner-exists : ∀ (ν : Vec ℕ a) → Decreasing ν → size ν ≢ 0 → Σ (Fin a) (Corner ν)
corner-exists []                d       ne = ⊥-elim (ne refl)
corner-exists (zero ∷ [])       d       ne = ⊥-elim (ne refl)
corner-exists (suc x ∷ [])      d       ne = zero , here-last
corner-exists (x ∷ y ∷ ys)      (h ∷ d) ne with size (y ∷ ys) ℕₚ.≟ 0
corner-exists (x ∷ y ∷ ys)      (h ∷ d) ne | no ne′ with corner-exists (y ∷ ys) d ne′
... | k , c = suc k , there c
corner-exists (zero ∷ y ∷ ys)   (h ∷ d) ne | yes z = ⊥-elim (ne z)
corner-exists (suc x ∷ y ∷ ys)  (h ∷ d) ne | yes z =
  zero , here (subst (_≤ x) (sym (m+n≡0⇒m≡0 y z)) z≤n)

exists-SYT : ∀ n (ν : Partition a) → size (rows ν) ≡ n → SYT n ν
exists-SYT zero    ν eq = nil (size-zero⇒all-zero (rows ν) eq)
exists-SYT (suc n) ν eq with corner-exists (rows ν) (decr ν) (λ z → ℕₚ.1+n≢0 (trans (sym eq) z))
... | k , c = grow c (exists-SYT n (remove ν c) (ℕₚ.suc-injective (trans (sym (dec-size c)) eq)))

------------------------------------------------------------------------
-- Legal swaps of adjacent entries

data Swap : ∀ {n a} {ν : Partition a} → SYT n ν → SYT n ν → Set where
  swap-top   : ∀ {m a} {ν : Partition a} {k k′}
               (c₁ : Corner (rows ν) k) (c₂ : Corner (dec (rows ν) k) k′)
               (c₁′ : Corner (rows ν) k′) (c₂′ : Corner (dec (rows ν) k′) k)
               (t : SYT m (remove (remove ν c₁) c₂)) →
               Swap (grow c₁ (grow c₂ t))
                    (grow c₁′ (grow c₂′ (subst (SYT m) (Partition-≡ (dec-comm (rows ν) k k′)) t)))
  swap-under : ∀ {n a} {ν : Partition a} {k} (c : Corner (rows ν) k) {t u : SYT n (remove ν c)} →
               Swap t u → Swap (grow c t) (grow c u)

-- Chains of swaps, in either direction.
Connected : ∀ {a} {ν : Partition a} → SYT n ν → SYT n ν → Set
Connected = EqClosure Swap

connected-grow : ∀ {ν : Partition a} {k} (c : Corner (rows ν) k) {t u : SYT n (remove ν c)} →
  Connected t u → Connected (grow c t) (grow c u)
connected-grow c = gmap (grow c) (swap-under c)

private
  step : ∀ {ν : Partition a} {t u : SYT n ν} → Swap t u → Connected t u
  step s = return s

  all-zero-size : ∀ {ν : Vec ℕ a} → All (_≡ 0) ν → size ν ≡ 0
  all-zero-size []         = refl
  all-zero-size (refl ∷ z) = all-zero-size z

  -- Two tableaux whose last boxes lie in different rows.
  different : ∀ n → (∀ {a} (ν : Partition a) (t u : SYT n ν) → Connected t u) →
    ∀ {a} (ν : Partition a) {k₁ k₂} (c₁ : Corner (rows ν) k₁) (c₂ : Corner (rows ν) k₂) → k₁ ≢ k₂ →
    (t : SYT n (remove ν c₁)) (u : SYT n (remove ν c₂)) → Connected (grow c₁ t) (grow c₂ u)
  different zero ih ν {k₁} {k₂} c₁ c₂ ne (nil z) u =
    ⊥-elim (ℕₚ.1+n≢0 (trans (sym (dec-size (corner-dec c₁ c₂ ne))) (all-zero-size z)))
  different (suc n) ih ν {k₁} {k₂} c₁ c₂ ne t u =
    connected-grow c₁ (ih (remove ν c₁) t (grow c₂′ w))
    ◅◅ step (swap-top c₁ c₂′ c₂ c₁′ w)
    ◅◅ connected-grow c₂ (ih (remove ν c₂) (grow c₁′ w′) u)
    where
      c₂′ : Corner (dec (rows ν) k₁) k₂
      c₂′ = corner-dec c₁ c₂ ne
      c₁′ : Corner (dec (rows ν) k₂) k₁
      c₁′ = corner-dec c₂ c₁ (λ e → ne (sym e))
      w : SYT n (remove (remove ν c₁) c₂′)
      w = exists-SYT n _ (ℕₚ.suc-injective (trans (sym (dec-size c₂′)) (SYT-size t)))
      w′ : SYT n (remove (remove ν c₂) c₁′)
      w′ = subst (SYT n) (Partition-≡ (dec-comm (rows ν) k₁ k₂)) w

connected : ∀ n {a} (ν : Partition a) (t u : SYT n ν) → Connected t u
connected zero    ν (nil z) (nil z′) rewrite all-zero-irrelevant z z′ = ε
connected (suc n) ν (grow {k = k₁} c₁ t) (grow {k = k₂} c₂ u) with k₁ ≟ k₂
... | no ne = different n (connected n) ν c₁ c₂ ne t u
... | yes refl with Corner-irrelevant c₁ c₂
...   | refl = connected-grow c₁ (connected n (remove ν c₁) t u)
