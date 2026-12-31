{-# OPTIONS --safe --without-K #-}
-- Zero block with more rows than columns (piece (c) of the block-sparse minor lemma).
--
-- Let N be an integer n × n matrix and b < a ≤ n. Suppose every entry N i t with toℕ i < a and b ≤ toℕ t
-- is 0. Then det N = 0 (`zero-block`).
-- Proof. The product expansion `Matrix.Determinant.product-expansion` with the identity matrix I as B gives
--     det N = Σ_τ term(rows of N, τ) · D(e_{τ 0}, …, e_{τ (n−1)}).
-- For a word τ, either some row i < a has τ_i ≥ b, and the factor N i τ_i = 0 kills the term; or all the a
-- rows i < a use only the b letters below b. Then the pigeonhole principle gives i < j < a with τ_i = τ_j, and
-- D(e_τ) = 0 by `Matrix.Adjugate.repeated-rows`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII, §4 (multilinear expansion of the determinant).
module Arithmetic.ZeroBlockDet where

open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin; toℕ; fromℕ<; inject≤)
open import Data.Fin.Properties using (pigeonhole; toℕ-injective; toℕ-fromℕ<; toℕ-inject≤; toℕ<n; any?)
open import Data.Vec.Base using (Vec; tabulate; map; lookup; _∷_)
open import Data.Vec.Properties using (tabulate-∘; lookup∘tabulate)
open import Data.Product.Base using (∃₂; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (_×?_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; cong; sym; trans)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ; 0ℤ) renaming (_*_ to _ℤ*_)
import Data.Integer.Properties as IP
open CommutativeRing IP.+-*-commutativeRing using (+-commutativeMonoid)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)
open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (Matrix; I; _·_; ·-identityʳ)
open import Matrix.Determinant IP.+-*-commutativeRing using (det; D; term; box; rows-times; product-expansion; box-vanishes; Row; det-cong)
open import Matrix.Adjugate IP.+-*-commutativeRing using (repeated-rows)

-- A term of the product vanishes when the factor it picks from row i is 0.
term-zero : ∀ {n m} (rs : Vec (Row m) n) (σ : Vec (Fin m) n) (i : Fin n) →
  lookup rs i (lookup σ i) ≡ 0ℤ → term rs σ ≡ 0ℤ
term-zero (r ∷ rs) (a ∷ σ) F.zero h = trans (cong (_ℤ* term rs σ) h) (IP.*-zeroˡ (term rs σ))
term-zero (r ∷ rs) (a ∷ σ) (F.suc i) h = trans (cong (r a ℤ*_) (term-zero rs σ i h)) (IP.*-zeroʳ (r a))

zero-block : ∀ {n a b} → a ℕ.≤ n → b ℕ.< a → (N : Matrix n n) →
  (∀ (i t : Fin n) → toℕ i ℕ.< a → b ℕ.≤ toℕ t → N i t ≡ 0ℤ) → det N ≡ 0ℤ
zero-block {n} {a} {b} a≤n b<a N vanish =
  trans (sym rows-det) (trans (product-expansion (tabulate N) I) (box-vanishes _ term-vanish))
  where
  rowI : Row n → Row n
  rowI r j = sum (λ l → r l ℤ* I l j)

  rows-det : D (rows-times (tabulate N) I) ≡ det N
  rows-det = trans (cong D (sym (tabulate-∘ rowI N))) (det-cong (λ i j → ·-identityʳ N i j))

  term-vanish : ∀ τ → term (tabulate N) τ ℤ* D (map I τ) ≡ 0ℤ
  term-vanish τ with any? (λ i → (toℕ i NP.<? a) ×? (b NP.≤? toℕ (lookup τ i)))
  ... | yes (i , ia , bτ) = trans (cong (_ℤ* D (map I τ)) (term-zero (tabulate N) τ i
            (trans (cong (λ x → x (lookup τ i)) (lookup∘tabulate N i)) (vanish i (lookup τ i) ia bτ))))
            (IP.*-zeroˡ (D (map I τ)))
  ... | no none = trans (cong (term (tabulate N) τ ℤ*_) repeated-cols) (IP.*-zeroʳ (term (tabulate N) τ))
    where
    low : ∀ (i : Fin n) → toℕ i ℕ.< a → toℕ (lookup τ i) ℕ.< b
    low i ia = NP.≰⇒> (λ bτ → none (i , ia , bτ))

    ia : ∀ (j : Fin a) → toℕ (inject≤ j a≤n) ℕ.< a
    ia j = P.subst (λ x → x ℕ.< a) (sym (toℕ-inject≤ j a≤n)) (toℕ<n j)

    g : Fin a → Fin b
    g j = fromℕ< (low (inject≤ j a≤n) (ia j))

    pig : ∃₂ (λ j₁ j₂ → (j₁ F.< j₂) × (g j₁ ≡ g j₂))
    pig = pigeonhole b<a g

    repeated-cols : D (map I τ) ≡ 0ℤ
    repeated-cols with pig
    ... | j₁ , j₂ , j₁<j₂ , gj = repeated-rows I τ ord eqτ
      where
      i₁ = inject≤ j₁ a≤n
      i₂ = inject≤ j₂ a≤n
      tv : toℕ (lookup τ i₁) ≡ toℕ (lookup τ i₂)
      tv = trans (sym (toℕ-fromℕ< (low i₁ (ia j₁)))) (trans (cong toℕ gj) (toℕ-fromℕ< (low i₂ (ia j₂))))
      eqτ : lookup τ i₁ ≡ lookup τ i₂
      eqτ = toℕ-injective tv
      ord : i₁ F.< i₂
      ord = P.subst₂ ℕ._<_ (sym (toℕ-inject≤ j₁ a≤n)) (sym (toℕ-inject≤ j₂ a≤n)) j₁<j₂
