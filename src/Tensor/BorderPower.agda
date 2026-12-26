{-# OPTIONS --safe --without-K #-}
-- From a border decomposition to exact decompositions of the Kronecker powers.
--
-- Setting.  `Approx T h r` (Tensor.Degeneration) says that T is the coefficient of X^h in a
-- polynomial tensor Σ_{m<r} (pure term m) over a polynomial ring P ⊇ R.  This is a border
-- decomposition of length r and order h; "T has border rank ≤ r" means that such an h exists.
-- Extracting the coefficient of X^{kh} from the k-th Kronecker power costs a factor
-- (kh+1)^(n−1) for a tensor with n legs, so
--
--   `power-bound`   Approx T h r  ⟹  ∃ s ≤ r^k · (kh+1)^(n−1), Exact (T^⊠k) s     for all k.
--
-- For fixed h the factor is polynomial in k, so the exponential rate of rank(T^⊠k) is at most
-- r.  This is the finite form of "asymptotic rank ≤ border rank" (Strassen, The asymptotic
-- spectrum of tensors, J. reine angew. Math. 384 (1988), §1; see also Bürgisser–Clausen–Shokrollahi,
-- Algebraic Complexity Theory, Springer 1997, ch. 15; exact statement number not checked).  Nothing here
-- defines a limit: the three tiers (exact decomposition, border decomposition, rates of powers)
-- are kept as separate statements, and no decision procedure is claimed.
-- Proof: `Tensor.Amplification.amplify` gives a border decomposition of T^⊠k with r^k terms and
-- order kh; `Tensor.Extraction.extract` turns it into an exact one with `slots` times more
-- terms; `Tensor.Amplification.overhead` bounds `slots`.
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Tensor.BorderPower {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open import Tensor.Finite R using (Tensor)
open import Tensor.Decomposition R using (Exact)
open import Tensor.Degeneration R P L using (Approx)
open import Tensor.Amplification R P L using (exact-power; overhead)
open import Tensor.Extraction R P L using (slots)
open import Tensor.Legwise using (module Ops)
open Ops R using (power)
open import Data.Nat.Base as N using (ℕ; _≤_; _*_; _^_; suc)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; length; map)
import Data.List.Base as List
import Level
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)

-- Rank at most n: some exact decomposition has at most n terms.
RankAtMost : ∀ {ds} → Tensor ds → ℕ → Set (c Level.⊔ ℓ)
RankAtMost T n = ∃ λ s → Exact T s × s ≤ n

private
  length-map : ∀ {A B : Set} (f : A → B) (xs : List A) → length (map f xs) ≡ length xs
  length-map f List.[] = refl
  length-map f (x List.∷ xs) = cong suc (length-map f xs)

power-bound : ∀ {d ds h r} {T : Tensor (d List.∷ ds)} → Approx T h r → ∀ k →
  RankAtMost (power T k) ((r ^ k) * (suc (k * h) ^ length ds))
power-bound {ds = ds} {h} {r} a k =
  _ , exact-power a k , NP.*-monoʳ-≤ (r ^ k)
    (subst (λ m → slots m (k * h) ≤ suc (k * h) ^ length ds) (sym′ (length-map (_^ k) ds)) (overhead (length ds) (k * h)))
  where sym′ = λ {A : Set} {x y : A} (e : x ≡ y) → subst (_≡ x) e refl
