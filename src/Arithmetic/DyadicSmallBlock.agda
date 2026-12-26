{-# OPTIONS --safe --without-K #-}
-- The small-block step of Lemma 5.2: approximating Xʲ ⊗ Zᵏ by copies of Yʲ ⊗ Zᵏ.
--
-- Let X, Y be tensors of one shape and Z a tensor of another, all with entries m/2^a, |m| ≤ 2^β (`Bounded a β`),
-- and suppose Y has a nonzero entry Y p.  For every j and k:
--   1. Xʲ is approximated by Yʲ through the single pivot (Y p)ʲ: `Arithmetic.DyadicPivotApprox.pivot-approxK`
--      with m = R^j copies, R the number of indices, and error exponent k·a + k·β + c·(j+k);
--      the magnitudes needed come from `Arithmetic.DyadicPivotPower.pivot-power`.
--   2. `Arithmetic.DyadicFixedBlockK.fixed-block-K` multiplies by the fixed factor Zᵏ.
--   3. The number of copies satisfies (R^j)^(s+1) ≤ 2^(j+k) as soon as D·j ≤ j+k with D = R^(s+1)
--      (`Arithmetic.DyadicCopyCount.copies-fit`), and the height is at most C·(j+k) with C independent of j, k.
--   For j = k = 0 both blocks are the constant 1 and the identity maps give the approximation.
-- Result (`small-block`): there are C and D with, for all j, k with D·j ≤ j+k,
--     ApproxK (C·(j+k)) s (c·(j+k)) (j+k) (Yʲ ⊗ Zᵏ) (Xʲ ⊗ Zᵏ).
-- `TwoPoints` is used only through nonemptiness of the shape of X and Y.
-- Source: Lemma 5.2 of "Arithmetic tensor geometry" (OpenAI, Dec. 2026,
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf);
-- the formalisation carries out the rounding with explicit heights.
module Arithmetic.DyadicSmallBlock where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_; z≤n; s≤s) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; TwoPoints; HtRestricts-mono)
open import Arithmetic.DyadicRestrictionRefl using (Div2-zero; HtRestricts-copy₁; Small-zero)
open import Arithmetic.DyadicRestrictionTransitive using (Dims-mono; ≤2^)
open import Arithmetic.DyadicRestrictionOtimes3 using (Bounded)
open import Arithmetic.DyadicRestrictionOtimes4 using (Dims-zip; scaleShape; scaleZ)
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK; block)
open import Arithmetic.DyadicCopyCount using (copies-fit)
open import Arithmetic.DyadicIndexNumbering using (ix-enum; size-pow)
open import Arithmetic.DyadicPivotApprox using (pivot-approxK)
open import Arithmetic.DyadicPivotPower using (PivotPower; pivot-power)
open import Arithmetic.DyadicFixedBlockK using (fixed-block-K)
open import Tensor.IndexFin using (size; enum; ix; enum-ix)
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; module Ops)
open Ops CS using (kron; power)

------------------------------------------------------------------------
-- Generic facts on ApproxK

ApproxK-mono : ∀ {gs h h′ s e n} {S T : Tensor gs} → h ≤ h′ → ApproxK h s e n S T → ApproxK h′ s e n S T
ApproxK-mono le A = record
  { m = m; m-bound = m-bound; Pₙ = Pₙ; Gₙ = Gₙ; Lₙ = Lₙ
  ; restr = HtRestricts-mono le restr; high = high; low = low; split = split }
  where open ApproxK A

-- Tensors that agree entrywise approximate each other exactly, with one copy and no height.
ApproxK-same : ∀ {gs} s e n {S T : Tensor gs} → (∀ i → T i ≡ S i) → ApproxK 0 s e n S T
ApproxK-same s e n {S} eq = record
  { m = 1
  ; m-bound = subst (_≤ 2 ^ n) (sym (NP.^-zeroˡ (suc s))) (NP.m^n>0 2 n)
  ; Pₙ = S ; Gₙ = λ _ → 0ℚ ; Lₙ = λ _ → 0ℚ
  ; restr = HtRestricts-mono z≤n (HtRestricts-copy₁ S)
  ; high = λ _ → Div2-zero e
  ; low = λ _ → Small-zero e
  ; split = λ i → trans (eq i) (sym (trans (cong (S i ℚ.+_) (QP.+-identityʳ 0ℚ)) (QP.+-identityʳ _)))
  }

dims-exist : ∀ ds → Σ ℕ λ σ → Dims σ ds
dims-exist []       = 0 , []
dims-exist (d ∷ ds) with dims-exist ds
... | σ , dσ = (d +ₙ σ) , NP.≤-trans (≤2^ d) (NP.^-monoʳ-≤ 2 (NP.m≤m+n d σ)) ∷ Dims-mono (NP.m≤n+m σ d) dσ

------------------------------------------------------------------------
-- The height is linear in j + k

bound : ∀ j k a β c R σ σ′ → 1 ≤ j +ₙ k →
  (((suc (j ×ₙ β +ₙ (j ×ₙ β +ₙ ((k ×ₙ a +ₙ k ×ₙ β) +ₙ c ×ₙ (j +ₙ k))))) +ₙ 0) +ₙ 0) +ₙ ((R ×ₙ j +ₙ σ ×ₙ j) +ₙ (k +ₙ σ′ ×ₙ k))
  ≤ (((2 ×ₙ β +ₙ R +ₙ σ) +ₙ (a +ₙ β +ₙ 1 +ₙ σ′) +ₙ c) +ₙ 1) ×ₙ (j +ₙ k)
bound j k a β c R σ σ′ hu = NP.≤-trans (NP.m≤m+n _ slack) (NP.≤-trans (NP.≤-reflexive eq) (NP.≤-trans (NP.+-monoʳ-≤ (K ×ₙ (j +ₙ k)) hu) (NP.≤-reflexive (sym split))))
  where
  K : ℕ
  K = ((2 ×ₙ β +ₙ R +ₙ σ) +ₙ (a +ₙ β +ₙ 1 +ₙ σ′)) +ₙ c
  slack : ℕ
  slack = (a +ₙ β +ₙ 1 +ₙ σ′) ×ₙ j +ₙ (2 ×ₙ β +ₙ R +ₙ σ) ×ₙ k
  eq : (((suc (j ×ₙ β +ₙ (j ×ₙ β +ₙ ((k ×ₙ a +ₙ k ×ₙ β) +ₙ c ×ₙ (j +ₙ k))))) +ₙ 0) +ₙ 0) +ₙ ((R ×ₙ j +ₙ σ ×ₙ j) +ₙ (k +ₙ σ′ ×ₙ k)) +ₙ slack
       ≡ K ×ₙ (j +ₙ k) +ₙ 1
  eq = solve 8 (λ j k a β c R σ σ′ →
    (((con 1 :+ (j :* β :+ (j :* β :+ ((k :* a :+ k :* β) :+ c :* (j :+ k))))) :+ con 0) :+ con 0) :+ ((R :* j :+ σ :* j) :+ (k :+ σ′ :* k))
      :+ ((a :+ β :+ con 1 :+ σ′) :* j :+ (con 2 :* β :+ R :+ σ) :* k)
    := (((con 2 :* β :+ R :+ σ) :+ (a :+ β :+ con 1 :+ σ′)) :+ c) :* (j :+ k) :+ con 1) refl j k a β c R σ σ′
  split : (K +ₙ 1) ×ₙ (j +ₙ k) ≡ K ×ₙ (j +ₙ k) +ₙ (j +ₙ k)
  split = trans (NP.*-distribʳ-+ (j +ₙ k) K 1) (cong (K ×ₙ (j +ₙ k) +ₙ_) (NP.+-identityʳ (j +ₙ k)))

------------------------------------------------------------------------
-- The small block

small-block′ : ∀ {d ds es fs} (z : Zip _×ₙ_ (d ∷ ds) es fs) {X Y : Tensor (d ∷ ds)} {Z : Tensor es} {a β s c} →
  Bounded a β X → Bounded a β Y → Bounded a β Z → (∃ λ i → Y i ≢ 0ℚ) →
  ∃ λ C → ∃ λ D → ∀ j k → D ×ₙ j ≤ j +ₙ k →
  ApproxK (C ×ₙ (j +ₙ k)) s (c ×ₙ (j +ₙ k)) (j +ₙ k) (block z j k Y Z) (block z j k X Z)
small-block′ {d} {ds} {es} z {X} {Y} {Z} {a} {β} {s} {c} bX bY bZ (p , yp≢0) =
  (K +ₙ 1) , R ^ suc s , go
  where
  ds₀ : List ℕ
  ds₀ = d ∷ ds
  R σ σ′ : ℕ
  R = size ds₀
  σ = proj₁ (dims-exist ds₀)
  σ′ = proj₁ (dims-exist es)
  dσ : Dims σ ds₀
  dσ = proj₂ (dims-exist ds₀)
  dσ′ : Dims σ′ es
  dσ′ = proj₂ (dims-exist es)
  K : ℕ
  K = ((2 ×ₙ β +ₙ R +ₙ σ) +ₙ (a +ₙ β +ₙ 1 +ₙ σ′)) +ₙ c
  nz : ℚ.NonZero (Y p)
  nz = ℚ.≢-nonZero yp≢0
  inv₁ : ℚ
  inv₁ = ℚ.1/_ (Y p) {{nz}}
  si : Y p ℚ.* inv₁ ≡ 1ℚ
  si = QP.*-inverseʳ (Y p) {{nz}}

  core : ∀ j k → R ^ suc s ×ₙ j ≤ j +ₙ k → 1 ≤ j +ₙ k →
    ApproxK ((K +ₙ 1) ×ₙ (j +ₙ k)) s (c ×ₙ (j +ₙ k)) (j +ₙ k) (block z j k Y Z) (block z j k X Z)
  core j k dle hu = ApproxK-mono (bound j k a β c R σ σ′ hu)
    (fixed-block-K z {σ} {σ′} {a} {β} {_} {s} {s} {c ×ₙ (j +ₙ k)} {e′} {R ×ₙ j} {j +ₙ k} {j} {k} {X} {Y} {Z}
       dσ dσ′ bZ hd hs A le₁ mb)
    where
    e′ : ℕ
    e′ = (k ×ₙ a +ₙ k ×ₙ β) +ₙ c ×ₙ (j +ₙ k)
    hd : k ×ₙ a +ₙ c ×ₙ (j +ₙ k) ≤ e′
    hd = NP.+-monoˡ-≤ (c ×ₙ (j +ₙ k)) (NP.m≤m+n (k ×ₙ a) (k ×ₙ β))
    hs : k ×ₙ β +ₙ c ×ₙ (j +ₙ k) ≤ e′
    hs = NP.+-monoˡ-≤ (c ×ₙ (j +ₙ k)) (NP.m≤n+m (k ×ₙ β) (k ×ₙ a))
    pp : PivotPower X Y p a β j
    pp = pivot-power X Y p inv₁ si bX bY j
    sh : List ℕ
    sh = map (_^ j) ds₀
    m-le : size sh ^ suc s ≤ 2 ^ (j +ₙ k)
    m-le = subst (λ x → x ^ suc s ≤ 2 ^ (j +ₙ k)) (sym (size-pow j ds₀)) (copies-fit R s j (j +ₙ k) dle)
    A : ApproxK (suc (j ×ₙ β +ₙ (j ×ₙ β +ₙ e′))) s e′ (j +ₙ k) (power Y j) (power X j)
    A = pivot-approxK {k = s} {n = j +ₙ k} {B = j ×ₙ β} {b = j ×ₙ β} {e = e′} (power Y j) (power X j)
          (enum sh) (ix sh) (enum-ix sh) (ix-enum sh) (PivotPower.pⱼ pp) (PivotPower.inv pp)
          (PivotPower.inv-law pp) (PivotPower.pivot-mag pp) (PivotPower.inv-mag pp) m-le
    le₁ : ApproxK.m A ≤ 2 ^ (R ×ₙ j)
    le₁ = NP.≤-trans (NP.≤-reflexive (size-pow j ds₀))
            (NP.≤-trans (NP.^-monoˡ-≤ j (≤2^ R)) (NP.≤-reflexive (NP.^-*-assoc 2 R j)))
    mb : (ApproxK.m A ×ₙ 1) ^ suc s ≤ 2 ^ (j +ₙ k)
    mb = subst (λ x → x ^ suc s ≤ 2 ^ (j +ₙ k)) (sym (NP.*-identityʳ (size sh))) m-le

  go : ∀ j k → R ^ suc s ×ₙ j ≤ j +ₙ k →
    ApproxK ((K +ₙ 1) ×ₙ (j +ₙ k)) s (c ×ₙ (j +ₙ k)) (j +ₙ k) (block z j k Y Z) (block z j k X Z)
  go zero    zero    _   = ApproxK-mono z≤n (ApproxK-same s (c ×ₙ 0) 0 (λ _ → refl))
  go zero    (suc k) dle = core zero (suc k) dle (s≤s z≤n)
  go (suc j) k       dle = core (suc j) k dle (s≤s z≤n)

small-block : ∀ {ds es fs} (z : Zip _×ₙ_ ds es fs) {X Y : Tensor ds} {Z : Tensor es} {a β s c} →
  TwoPoints ds → Bounded a β X → Bounded a β Y → Bounded a β Z → (∃ λ i → Y i ≢ 0ℚ) →
  ∃ λ C → ∃ λ D → ∀ j k → D ×ₙ j ≤ j +ₙ k →
  ApproxK (C ×ₙ (j +ₙ k)) s (c ×ₙ (j +ₙ k)) (j +ₙ k) (block z j k Y Z) (block z j k X Z)
small-block {ds = []} z ()
small-block {ds = d ∷ ds} z {a = a} {β} {s} {c} tp bX bY bZ nz = small-block′ z {_} {_} {_} {a} {β} {s} {c} bX bY bZ nz
