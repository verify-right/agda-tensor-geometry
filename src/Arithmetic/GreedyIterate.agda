{-# OPTIONS --safe --without-K #-}
-- Iterated greedy column flush with activity-indexed state.
--
-- Data. Blocks i : Fin n carry rᵢ rows (qᵢₛ , zᵢₛ , Pᵢₛ), s < rᵢ: linear functionals qᵢₛ on V, dual vectors zᵢₛ with
-- qᵢₛ(zᵢₛ′) = δ (the constructive form of "the rows are independent", cf. Arithmetic.RelativeFactorization) and a
-- payload Pᵢₛ (the column of the relative rank factorization). The rows are not required to be a basis of the dual space.
--
-- Run. The greedy choice picks columns u₀, u₁, … one per time step t. Block i is *active* at step t when t < rᵢ and
-- then receives its row t. The state of block i with m rows is a list T of rows (qᵢₛ, wₛ, Pᵢₛ), s < m, whose
-- pairs (qᵢₛ, wₛ) form a biorthogonal system (Arithmetic.BiorthogonalExtension) with dual vectors wₛ in the span of
-- the columns `ls` used so far by this block. At step t the constrained blocks are the active ones; `GreedyStepList.stageL`
-- picks u with ℓᵢ(u) = qᵢₜ(res Fᵢ u) ≠ 0 for each active i, and `extend` adds the row.
--
-- Hypothesis on the field. Step t needs length(active t) + 1 distinct scalars, `scalars`. If an extra block
-- (for example the identity block q′ₛ = the coordinate functionals, used for invertibility of U) is constrained at every
-- step, it counts in length(active t). The scalar count is an explicit parameter.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Level using (0ℓ; _⊔_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.GreedyIterate {c ℓ ℓm} (R : CommutativeRing c ℓ)
  (V : LeftModule (CommutativeRing.ring R) 0ℓ ℓm)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#)
  (1≢0 : ¬ (K.1# K.≈ K.0#))
  (S : Set) (ι : S → K.Carrier) (X : Set) where

open CommutativeRing R renaming (setoid to Ksetoid)
open LeftModule V renaming (Carrierᴹ to Vec)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; _⊓_; _+_; _∸_)
open import Data.Nat.Properties using (≮⇒≥; m≤n⇒m⊓n≡m; m≥n⇒m⊓n≡n; m⊓n≤m; <⇒≤; <-trans; <⇒≢; ≤-trans; n≤1+n; _<?_; +-cancelʳ-≡)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; filter; allFin)
open import Data.List.Properties using (length-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-filter⁻; ∈-allFin)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Arithmetic.BiorthogonalExtension R V inv
open import Arithmetic.FlushState R V inv using (Span; gen; Span-mono)
open import Arithmetic.FlushSpan R V inv using (AllIn; extend-span)
import Arithmetic.GreedyStep R V _≟_ inv 1≢0 S ι as GSt
import Arithmetic.GreedyStepList R V _≟_ inv 1≢0 S ι as GS
import Arithmetic.ColumnFlush R _≟_ inv as CF

-- Rows (q, dual vector, payload) and their projections.
Row : Set _
Row = Fun × Vec × X

fn : List Row → List Pair
fn = map (λ t → proj₁ t , proj₁ (proj₂ t))

shape : List Row → List (Fun × X)
shape = map (λ t → proj₁ t , proj₂ (proj₂ t))

-- Update wₛ ↦ wₛ − q(wₛ)·w of the dual vectors, as in `upd`.
updR : Fun → Vec → List Row → List Row
updR q w [] = []
updR q w ((q′ , w′ , x) ∷ T) = (q′ , w′ +ᴹ (- q w′) *ₗ w , x) ∷ updR q w T

fn-upd : ∀ q w T → fn (updR q w T) ≡ upd q w (fn T)
fn-upd q w [] = ≡.refl
fn-upd q w (_ ∷ T) = ≡.cong (_ ∷_) (fn-upd q w T)

shape-upd : ∀ q w T → shape (updR q w T) ≡ shape T
shape-upd q w [] = ≡.refl
shape-upd q w (_ ∷ T) = ≡.cong (_ ∷_) (shape-upd q w T)

shape-All : ∀ {w} T → All (λ p → proj₁ p w ≈ 0#) (shape T) → All (λ p → proj₁ p w ≈ 0#) (fn T)
shape-All [] [] = []
shape-All (_ ∷ T) (e ∷ es) = e ∷ shape-All T es

-- Data of the blocks.
record Blocks : Set (c ⊔ ℓ ⊔ ℓm) where
  field
    n : ℕ
    r : Fin n → ℕ
    q : Fin n → ℕ → Fun
    z : Fin n → ℕ → Vec
    P : Fin n → ℕ → X
    lin : ∀ i s → s < r i → Lin (q i s)
    dual : ∀ i s → s < r i → q i s (z i s) ≈ 1#
    off : ∀ i s s′ → s < r i → s′ < r i → ¬ (s ≡ s′) → q i s (z i s′) ≈ 0#

module _ (B : Blocks) where
  open Blocks B

  -- Membership up to ≈ᴹ: the generating set of the columns used so far.
  Mem : List Vec → Vec → Set ℓm
  Mem ls x = Any (λ y → x ≈ᴹ y) ls

  Mem-there : ∀ {u ls x} → Mem ls x → Mem (u ∷ ls) x
  Mem-there = there

  canon : Fin n → ℕ → List (Fun × X)
  canon i zero = []
  canon i (suc s) = (q i s , P i s) ∷ canon i s

  -- State of block i after m rows.
  record Blk (i : Fin n) (m : ℕ) : Set (c ⊔ ℓ ⊔ ℓm) where
    field
      T : List Row
      ls : List Vec
      bio : Bio (fn T)
      lins : LinAll (fn T)
      sh : shape T ≡ canon i m
      spans : AllIn (Mem ls) (fn T)
      len : length ls ≡ m

  canon-vanish : ∀ i t m → m ≤ t → t < r i → All (λ p → proj₁ p (z i t) ≈ 0#) (canon i m)
  canon-vanish i t zero _ _ = []
  canon-vanish i t (suc m) m<t t<r =
    off i m t (<-trans m<t t<r) t<r (<⇒≢ m<t) ∷ canon-vanish i t m (≤-trans (n≤1+n m) m<t) t<r

  -- The functionals of a block that has used m ≤ t rows vanish at the dual vector z i t.
  blk-vanish : ∀ {i m} t → m ≤ t → t < r i → (b : Blk i m) → All (λ p → proj₁ p (z i t) ≈ 0#) (fn (Blk.T b))
  blk-vanish {i} {m} t m≤t t<r b =
    shape-All (Blk.T b) (≡.subst (All (λ p → proj₁ p (z i t) ≈ 0#)) (≡.sym (Blk.sh b)) (canon-vanish i t m m≤t t<r))

  -- Add row m with the column u.
  ext : ∀ {i m} → m < r i → (b : Blk i m) → ∀ u d → q i m (res (fn (Blk.T b)) u) * d ≈ 1# → Blk i (suc m)
  ext {i} {m} m<r b u d cd = record
    { T = (q i m , w , P i m) ∷ updR (q i m) w T
    ; ls = u ∷ ls
    ; bio = ≡.subst Bio (≡.sym eqf) (extend (lin i m m<r) bio lins u d cd)
    ; lins = ≡.subst LinAll (≡.sym eqf) (lin i m m<r ∷ GSt.linall-upd {q i m} {w} lins)
    ; sh = ≡.trans (≡.cong ((q i m , P i m) ∷_) (shape-upd (q i m) w T)) (≡.cong ((q i m , P i m) ∷_) sh)
    ; spans = ≡.subst (AllIn (Mem (u ∷ ls))) (≡.sym eqf)
        (extend-span (Mem (u ∷ ls)) d (gen (here ≈ᴹ-refl)) (All.map (Span-mono there) spans))
    ; len = ≡.cong suc len
    }
    where
      open Blk b
      w = d *ₗ res (fn T) u
      eqf : fn ((q i m , w , P i m) ∷ updR (q i m) w T) ≡ (q i m , w) ∷ upd (q i m) w (fn T)
      eqf = ≡.cong ((q i m , w) ∷_) (fn-upd (q i m) w T)

  -- Columns used by block i after t steps: min t rᵢ.
  cnt : Fin n → ℕ → ℕ
  cnt i t = t ⊓ r i

  cnt-active : ∀ {i t} → t < r i → cnt i t ≡ t
  cnt-active t<r = m≤n⇒m⊓n≡m (<⇒≤ t<r)

  cnt-active′ : ∀ {i t} → t < r i → cnt i (suc t) ≡ suc t
  cnt-active′ t<r = m≤n⇒m⊓n≡m t<r

  cnt-frozen : ∀ {i t} → ¬ (t < r i) → cnt i (suc t) ≡ cnt i t
  cnt-frozen {i} {t} nl = ≡.trans (m≥n⇒m⊓n≡n (≤-trans r≤t (n≤1+n t))) (≡.sym (m≥n⇒m⊓n≡n r≤t))
    where
      r≤t : r i ≤ t
      r≤t = ≮⇒≥ nl
