{-# OPTIONS --safe --without-K #-}
-- Per-block ApproxK for X ⊕ Z ⪯ Y ⊕ Z from X ⪯ Y (the step of Lemma 5.2 that makes ⪯ compatible with ⊕).
--
-- Notation: X ⪯[B] Y is `Arithmetic.DyadicRestriction._⪯[_]_`: for all s, c there is N with
-- `Approx (B s c n) s (suc c) n X Y` for n ≥ N.  Let X, Y have shape d∷ds, Z shape e∷es, all with entries m/2^a,
-- |m| ≤ 2^β, and Y ≢ 0.  Fix s and c₀.  By `small-block′` there are C, D with, for D·j ≤ n,
--     ApproxK (C·n) s (suc c₀·n) n (Yʲ ⊗ Zᵏ) (Xʲ ⊗ Zᵏ)                       (j + k = n).
-- For D·j > n (so j > n/D), take c₁ = D·(a+β+suc c₀) and N₁ from X ⪯[B] Y at (s, c₁).  If D·N₁ ≤ n then j ≥ N₁ and
-- `fixed-block-K` multiplies Approx (B s c₁ j) s (suc c₁) j X Y by the exact factor Zᵏ: the error exponents satisfy
--     k·a + suc c₀·n ≤ suc c₁·j ,  k·β + suc c₀·n ≤ suc c₁·j      (`arith`, using n ≤ D·j).
-- Both cases have the common height Hj n j.  The copies C(n,j) ≤ 2ⁿ of the block are absorbed by
-- `ApproxK-copies`, which costs n bits of error exponent: suc c₀·n = n + c₀·n.  `ApproxK-power-blocks′` then gives
--     ApproxK H s (c₀·n) n ((Y ⊕ Z)ⁿ) ((X ⊕ Z)ⁿ)      for D·N₁ ≤ n,
-- with H explicit and linear in n when B is linear in its third argument.
-- Not covered: Y ≡ 0 (then X ≡ 0 by `zero-target`); the relation to Definition 5.1 of the paper.
module Arithmetic.DyadicApproxKPerBlock where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; _^_; z≤n; s≤s) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Product.Base using (Σ; ∃; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; Approx; _⪯[_]_)
open import Arithmetic.DyadicRestrictionOtimes3 using (Bounded)
open import Arithmetic.DyadicRestrictionOtimes4 using (Dims-zip; scaleShape; scaleZ)
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK; Approx→K; block)
open import Arithmetic.DyadicRestrictionTransitive using (Dims-power; Dims-mono; dims-exist)
open import Arithmetic.DyadicRestrictionBinomialBound using (maxUpTo; le-maxUpTo)
open import Arithmetic.DyadicRestrictionPascalCopies using (choose; pq; pz; dpx; dpy; Pjk)
open import Arithmetic.DyadicSmallBlock using (ApproxK-mono; small-block′)
open import Arithmetic.DyadicFixedBlockK using (fixed-block-K)
open import Arithmetic.DyadicApproxKCopies using (ApproxK-copies; m≤2^n)
open import Arithmetic.DyadicApproxKPowerBlocks using (ApproxK-power-blocks′; trowSh; trowTn)
open import Arithmetic.DyadicApproxKPerBlockShapes
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; module Ops)
open Ops CS using (kron; power; direct)

------------------------------------------------------------------------
-- Arithmetic

arith : ∀ D u w c₀ j k → u ≤ w → j +ₙ k < D ×ₙ j →
  k ×ₙ u +ₙ suc c₀ ×ₙ (j +ₙ k) ≤ suc (D ×ₙ (w +ₙ suc c₀)) ×ₙ j
arith D u w c₀ j k uw lt =
  NP.≤-trans (NP.+-monoˡ-≤ _ (NP.*-mono-≤ (NP.m≤n+m k j) uw))
  (NP.≤-trans (NP.≤-reflexive (alg (j +ₙ k) w c₀))
  (NP.≤-trans (NP.*-monoˡ-≤ (w +ₙ suc c₀) (NP.<⇒≤ lt))
  (NP.≤-trans (NP.≤-reflexive (alg2 D j (w +ₙ suc c₀)))
              (NP.*-monoˡ-≤ j (NP.n≤1+n (D ×ₙ (w +ₙ suc c₀)))))))
  where
  alg : ∀ n w c → n ×ₙ w +ₙ suc c ×ₙ n ≡ n ×ₙ (w +ₙ suc c)
  alg = solve-alg
    where solve-alg : ∀ n w c → n ×ₙ w +ₙ suc c ×ₙ n ≡ n ×ₙ (w +ₙ suc c)
          solve-alg = +-*-Solver.solve 3 (λ n w c → (n :* w) :+ ((con 1 :+ c) :* n) := n :* (w :+ (con 1 :+ c))) refl
  alg2 : ∀ D j q → (D ×ₙ j) ×ₙ q ≡ (D ×ₙ q) ×ₙ j
  alg2 = +-*-Solver.solve 3 (λ D j q → (D :* j) :* q := (D :* q) :* j) refl

height-le : ∀ B C j k σ σ′ →
  ((B +ₙ 0) +ₙ 0) +ₙ ((j +ₙ σ ×ₙ j) +ₙ (k +ₙ σ′ ×ₙ k)) ≤ C ×ₙ (j +ₙ k) +ₙ (B +ₙ ((j +ₙ σ ×ₙ j) +ₙ ((j +ₙ k) +ₙ σ′ ×ₙ (j +ₙ k))))
height-le B C j k σ σ′ =
  NP.≤-trans (NP.≤-reflexive (eq B (j +ₙ σ ×ₙ j) (k +ₙ σ′ ×ₙ k)))
  (NP.≤-trans (NP.+-monoʳ-≤ B (NP.+-monoʳ-≤ (j +ₙ σ ×ₙ j)
      (NP.+-mono-≤ (NP.m≤n+m k j) (NP.*-monoʳ-≤ σ′ (NP.m≤n+m k j)))))
    (NP.m≤n+m (B +ₙ ((j +ₙ σ ×ₙ j) +ₙ ((j +ₙ k) +ₙ σ′ ×ₙ (j +ₙ k)))) (C ×ₙ (j +ₙ k))))
  where
  eq : ∀ B P Q → ((B +ₙ 0) +ₙ 0) +ₙ (P +ₙ Q) ≡ B +ₙ (P +ₙ Q)
  eq B P Q = cong (_+ₙ (P +ₙ Q)) (trans (NP.+-identityʳ (B +ₙ 0)) (NP.+-identityʳ B))

suc-le-pow : ∀ n → suc n ≤ 2 ^ n
suc-le-pow zero    = s≤s z≤n
suc-le-pow (suc n) = NP.≤-trans (NP.+-mono-≤ (NP.m^n>0 2 n) (suc-le-pow n)) (NP.≤-reflexive (cong (2 ^ n +ₙ_) (sym (NP.+-identityʳ (2 ^ n)))))

------------------------------------------------------------------------
-- The blocks

module Blocks {d e ds es fs} (z : Zip _+ₙ_ (d ∷ ds) (e ∷ es) fs) {X Y : Tensor (d ∷ ds)} {Z : Tensor (e ∷ es)} {a β : ℕ}
  (bX : Bounded a β X) (bY : Bounded a β Y) (bZ : Bounded a β Z) (nz : ∃ λ i → Y i ≢ 0ℚ)
  (B : ℕ → ℕ → ℕ → ℕ) (hyp : X ⪯[ B ] Y) (s c₀ : ℕ) where

  σ σ′ : ℕ
  σ = proj₁ (dims-exist (d ∷ ds))
  σ′ = proj₁ (dims-exist (e ∷ es))
  dσ : Dims σ (d ∷ ds)
  dσ = proj₂ (dims-exist (d ∷ ds))
  dσ′ : Dims σ′ (e ∷ es)
  dσ′ = proj₂ (dims-exist (e ∷ es))

  sb = small-block′ (zprod z) {X} {Y} {Z} {a} {β} {s} {suc c₀} bX bY bZ nz
  C D : ℕ
  C = proj₁ sb
  D = proj₁ (proj₂ sb)

  c₁ : ℕ
  c₁ = D ×ₙ (a +ₙ β +ₙ suc c₀)

  N₁ : ℕ
  N₁ = proj₁ (hyp s c₁)

  Hj : ℕ → ℕ → ℕ
  Hj n j = C ×ₙ n +ₙ (B s c₁ j +ₙ ((j +ₙ σ ×ₙ j) +ₙ (n +ₙ σ′ ×ₙ n)))

  -- n/D < j: the hypothesis X ⪯[B] Y applies, with the exact factor Zᵏ
  large : ∀ j k → D ×ₙ N₁ ≤ j +ₙ k → j +ₙ k < D ×ₙ j →
    ApproxK (Hj (j +ₙ k) j) s (suc c₀ ×ₙ (j +ₙ k)) (j +ₙ k) (block (zprod z) j k Y Z) (block (zprod z) j k X Z)
  large j k hn lt = ApproxK-mono (height-le (B s c₁ j) C j k σ σ′)
    (fixed-block-K (zprod z) {σ} {σ′} {a} {β} {B s c₁ j} {s} {s} {suc c₀ ×ₙ (j +ₙ k)} {suc c₁ ×ₙ j} {j} {j} {j} {k} {X} {Y} {Z}
       dσ dσ′ bZ (arith D a (a +ₙ β) c₀ j k (NP.m≤m+n a β) lt) (arith D β (a +ₙ β) c₀ j k (NP.m≤n+m β a) lt)
       A (m≤2^n {ApproxK.m A} {s} {j} (ApproxK.m-bound A)) mb)
    where
    N₁≤j : N₁ ≤ j
    N₁≤j = NP.<⇒≤ (NP.*-cancelˡ-< D N₁ j (NP.≤-<-trans hn lt))
    A : ApproxK (B s c₁ j) s (suc c₁ ×ₙ j) j (power Y j) (power X j)
    A = Approx→K (proj₂ (hyp s c₁) j N₁≤j)
    mb : (ApproxK.m A ×ₙ 1) ^ suc s ≤ 2 ^ (j +ₙ k)
    mb = NP.≤-trans (NP.≤-reflexive (cong (_^ suc s) (NP.*-identityʳ (ApproxK.m A))))
           (NP.≤-trans (ApproxK.m-bound A) (NP.^-monoʳ-≤ 2 (NP.m≤m+n j k)))

  perblock : ∀ j k → D ×ₙ N₁ ≤ j +ₙ k →
    ApproxK (Hj (j +ₙ k) j) s (suc c₀ ×ₙ (j +ₙ k)) (j +ₙ k) (block (zprod z) j k Y Z) (block (zprod z) j k X Z)
  perblock j k hn with D ×ₙ j NP.≤? (j +ₙ k)
  ... | yes dle = ApproxK-mono (NP.m≤m+n (C ×ₙ (j +ₙ k)) _) (proj₂ (proj₂ sb) j k dle)
  ... | no ¬dle = large j k hn (NP.≰⇒> ¬dle)

  -- the zip of `Pjk`
  perblock-P : ∀ j k → D ×ₙ N₁ ≤ j +ₙ k →
    ApproxK (Hj (j +ₙ k) j) s (suc c₀ ×ₙ (j +ₙ k)) (j +ₙ k) (Pjk z Y Z j k) (Pjk z X Z j k)
  perblock-P j k hn = ApproxK-kron-zip {H = Hj (j +ₙ k) j} {s = s} {E = suc c₀ ×ₙ (j +ₙ k)} {n = j +ₙ k} {A = power Y j} {A′ = power X j} {B = power Z k} {B′ = power Z k} (shape-eq j k z) (scaleZ (_^ j) (_^ k) (zprod z)) (pz (dpx z j) (dpy z k)) (zip-eq j k z) (perblock j k hn)

  perblock-n : ∀ n j k → j +ₙ k ≡ n → D ×ₙ N₁ ≤ n →
    ApproxK (Hj n j) s (suc c₀ ×ₙ n) n (Pjk z Y Z j k) (Pjk z X Z j k)
  perblock-n .(j +ₙ k) j k refl hn = perblock-P j k hn

  -- uniform height
  Hn : ℕ → ℕ
  Hn n = maxUpTo (Hj n) n

  -- the block with its C(n,j) copies, with error exponent c₀·n
  Pσ : ℕ → ℕ
  Pσ n = σ ×ₙ n +ₙ σ′ ×ₙ n

  H₂ : ℕ → ℕ
  H₂ n = (Hn n +ₙ 0) +ₙ (n +ₙ (n +ₙ Pσ n))

  block-copies : ∀ n → D ×ₙ N₁ ≤ n → ∀ j k → j +ₙ k ≡ n →
    ApproxK (H₂ n) s (c₀ ×ₙ n) n (copies (choose n j) (Pjk z Y Z j k)) (copies (choose n j) (Pjk z X Z j k))
  block-copies n hn j k pf =
    ApproxK-copies {t = n} {e = c₀ ×ₙ n} {σ = Pσ n} (choose n j)
      (Dims-mono {a = σ ×ₙ j +ₙ σ′ ×ₙ k} {b = Pσ n} (NP.+-mono-≤ (NP.*-monoʳ-≤ σ (j≤n)) (NP.*-monoʳ-≤ σ′ (k≤n)))
        (Dims-zip {a = σ ×ₙ j} {b = σ′ ×ₙ k} (pz (dpx z j) (dpy z k)) (Dims-power {σ} j dσ) (Dims-power {σ′} k dσ′)))
      (choose-le n j)
      (ApproxK-mono (le-maxUpTo (Hj n) n j j≤n) (perblock-n n j k pf hn))
    where
    j≤n : j ≤ n
    j≤n = subst (j ≤_) pf (NP.m≤m+n j k)
    k≤n : k ≤ n
    k≤n = subst (k ≤_) pf (NP.m≤n+m k j)

  -- the power of the direct sum
  power-direct : ∀ n → D ×ₙ N₁ ≤ n →
    ApproxK ((H₂ n +ₙ ((n +ₙ (n +ₙ Pσ n)) +ₙ (n +ₙ (n +ₙ (n +ₙ Pσ n))))) +ₙ ((n +ₙ (n +ₙ (n +ₙ Pσ n))) +ₙ (n +ₙ (n +ₙ Pσ n))))
      s (c₀ ×ₙ n) n (power (direct z Y Z) n) (power (direct z X Z) n)
  power-direct n hn =
    ApproxK-power-blocks′ {h = H₂ n} {s = s} {en = c₀ ×ₙ n} {k = n} {a = n +ₙ Pσ n} {b = n} z Y X Z n (suc-le-pow n)
      (λ i → Dims-trow {σ = σ} {σ′ = σ′} {n = n} z dσ dσ′ n 0 i NP.≤-refl)
      (λ i → trow-lift {H = H₂ n} {s = s} {E = c₀ ×ₙ n} {n = n} z Y X Z (block-copies n hn) n 0 i refl)
