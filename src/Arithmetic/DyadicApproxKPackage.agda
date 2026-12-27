{-# OPTIONS --safe --without-K #-}
-- Compatibility of ⪯[B] with ⊕: from X ⪯[B] Y to X ⊕ Z ⪯[B′] Y ⊕ Z (the step of Lemma 5.2 that makes ⪯ compatible with ⊕).
--
-- `Arithmetic.DyadicApproxKPerBlock.Blocks.power-direct` gives, for Y ≢ 0, an ApproxK of the power
--     (Y ⊕ Z)ⁿ  against  (X ⊕ Z)ⁿ   with error exponent c₀·n.
-- ApproxK h s (c·n) n (Yⁿ) (Xⁿ) is a field-by-field copy of `Approx h s c n X Y` (`ApproxK→Approx`); with c₀ = suc c
-- the result is the relation `_⪯[_]_` at rate suc c.  For every s = k and c the threshold is N = D·N₁ and the height
--     B′ k c n = Hn + (12 + 5(σ + σ′))·n ,   Hn = max_{j ≤ n} (C·n + B k c₁ j + (j + σj) + (n + σ′n)),
-- where C, D come from `small-block′` and c₁ = D·(a + β + suc (suc c)).  If B k c₁ j ≤ K·j then Hn ≤ (C + K + 2 + σ + σ′)·n,
-- so B′ is linear whenever B is (`package-linear`).
-- Y ≡ 0 (decided by `zero-or-nonzero`): `zero-target` gives X ≡ 0 at rate a + β + 2 and n = suc N, so the two sums are
-- pointwise equal and `Approx-refl` with B′ = 0 applies (`zero-case`).
-- Hypotheses: X, Y, Z of bounded height (a , β) (`Bounded`), the paper's hypothesis on entries is not derived here.
-- Source: Lemma 5.2 of "Arithmetic tensor geometry" (OpenAI, Dec. 2026,
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf).
-- The correspondence of `_⪯[_]_` with Definition 5.1 is not addressed.
module Arithmetic.DyadicApproxKPackage where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Base as Fin using (Fin)
import Data.Fin.Properties as FP
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Nullary.Decidable using (Dec)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; _≢_; refl; sym; trans; cong)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (Approx; _⪯[_]_; Linear)
open import Arithmetic.DyadicRestrictionRefl using (Approx-refl)
open import Arithmetic.DyadicRestrictionOtimes3 using (Bounded)
open import Arithmetic.DyadicRestrictionOtimes6 using (ApproxK)
open import Arithmetic.DyadicRestrictionBinomialBound using (maxUpTo; maxUpTo-sel)
open import Arithmetic.DyadicZeroTarget using (zero-target)
open import Arithmetic.DyadicApproxKPerBlock using (module Blocks)
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; module Ops)
open Ops CS using (kron; power; direct)
open import Tensor.DirectSumRestriction CS using (direct-cong)
open import Arithmetic.RestrictionPower CS using (power-cong)

------------------------------------------------------------------------
-- ApproxK at power level is Approx

ApproxK→Approx : ∀ {ds h s c n} {X Y : Tensor ds} → ApproxK h s (c ×ₙ n) n (power Y n) (power X n) → Approx h s c n X Y
ApproxK→Approx a = record { m = m; m-bound = m-bound; Pₙ = Pₙ; Gₙ = Gₙ; Lₙ = Lₙ
  ; restr = restr; high = high; low = low; split = split }
  where open ApproxK a

-- Replacing the left tensor by a pointwise equal one.
Approx-≈ˡ : ∀ {ds h s c n} {X X′ Y : Tensor ds} → (∀ i → X i ≡ X′ i) → Approx h s c n X Y → Approx h s c n X′ Y
Approx-≈ˡ {n = n} e a = record { m = m; m-bound = m-bound; Pₙ = Pₙ; Gₙ = Gₙ; Lₙ = Lₙ
  ; restr = restr; high = high; low = low; split = λ i → trans (sym (power-cong e n i)) (split i) }
  where open Approx a

------------------------------------------------------------------------
-- Deciding Y ≡ 0

nonzero? : ∀ ds (T : Tensor ds) → Dec (∃ λ i → T i ≢ 0ℚ)
nonzero? []       T with T tt QP.≟ 0ℚ
... | yes e = no (λ { (tt , ne) → ne e })
... | no ne = yes (tt , ne)
nonzero? (d ∷ ds) T with FP.any? (λ u → nonzero? ds (tail-at T u))
... | yes (u , is , ne) = yes ((u , is) , ne)
... | no ¬p = no (λ { ((u , is) , ne) → ¬p (u , is , ne) })

zero-or-nonzero : ∀ {ds} (T : Tensor ds) → (∃ λ i → T i ≢ 0ℚ) ⊎ (∀ i → T i ≡ 0ℚ)
zero-or-nonzero {ds} T with nonzero? ds T
... | yes p = inj₁ p
... | no ¬p = inj₂ (λ i → h i (T i QP.≟ 0ℚ))
  where
  h : ∀ i → Dec (T i ≡ 0ℚ) → T i ≡ 0ℚ
  h i (yes e) = e
  h i (no ne) = ⊥-elim (¬p (i , ne))

------------------------------------------------------------------------
-- Bounds

maxUpTo-le : ∀ f n M → (∀ j → j ≤ n → f j ≤ M) → maxUpTo f n ≤ M
maxUpTo-le f n M h with maxUpTo-sel f n
... | j , j≤ , e = NP.≤-trans (NP.≤-reflexive e) (h j j≤)

module Package {d e ds es fs} (z : Zip _+ₙ_ (d ∷ ds) (e ∷ es) fs) {X Y : Tensor (d ∷ ds)} {Z : Tensor (e ∷ es)} {a β : ℕ}
  (bX : Bounded a β X) (bY : Bounded a β Y) (bZ : Bounded a β Z)
  (B : ℕ → ℕ → ℕ → ℕ) (hyp : X ⪯[ B ] Y) where

  ----------------------------------------------------------------------
  -- Y ≢ 0

  module Nonzero (nz : ∃ λ i → Y i ≢ 0ℚ) where
    module M (k c : ℕ) = Blocks z {X} {Y} {Z} {a} {β} bX bY bZ nz B hyp k c

    -- the height of `power-direct` at s = k and c₀ = suc c
    B′ : ℕ → ℕ → ℕ → ℕ
    B′ k c n = ((M.H₂ k (suc c) n +ₙ ((n +ₙ (n +ₙ M.Pσ k (suc c) n)) +ₙ (n +ₙ (n +ₙ (n +ₙ M.Pσ k (suc c) n)))))
                +ₙ ((n +ₙ (n +ₙ (n +ₙ M.Pσ k (suc c) n))) +ₙ (n +ₙ (n +ₙ M.Pσ k (suc c) n))))

    package : direct z X Z ⪯[ B′ ] direct z Y Z
    package k c = M.D k (suc c) ×ₙ M.N₁ k (suc c) ,
      λ n hn → ApproxK→Approx {h = B′ k c n} (M.power-direct k (suc c) n hn)

    Hn-linear : ∀ k c K₀ → (∀ j → B k (M.c₁ k (suc c)) j ≤ K₀ ×ₙ j) → ∀ n →
      M.Hn k (suc c) n ≤ (M.C k (suc c) +ₙ K₀ +ₙ 2 +ₙ M.σ k (suc c) +ₙ M.σ′ k (suc c)) ×ₙ n
    Hn-linear k c K₀ le n = maxUpTo-le (M.Hj k (suc c) n) n _ step
      where
      alg : ∀ C K σ σ′ n → C ×ₙ n +ₙ (K ×ₙ n +ₙ ((n +ₙ σ ×ₙ n) +ₙ (n +ₙ σ′ ×ₙ n))) ≡ (C +ₙ K +ₙ 2 +ₙ σ +ₙ σ′) ×ₙ n
      alg = solve 5 (λ C K σ σ′ n → C :* n :+ (K :* n :+ ((n :+ σ :* n) :+ (n :+ σ′ :* n))) := (C :+ K :+ con 2 :+ σ :+ σ′) :* n) refl
      step : ∀ j → j ≤ n → M.Hj k (suc c) n j ≤ (M.C k (suc c) +ₙ K₀ +ₙ 2 +ₙ M.σ k (suc c) +ₙ M.σ′ k (suc c)) ×ₙ n
      step j j≤n = NP.≤-trans
        (NP.+-monoʳ-≤ (M.C k (suc c) ×ₙ n)
          (NP.+-mono-≤ (NP.≤-trans (le j) (NP.*-monoʳ-≤ K₀ j≤n))
            (NP.+-mono-≤ (NP.+-mono-≤ j≤n (NP.*-monoʳ-≤ (M.σ k (suc c)) j≤n)) NP.≤-refl)))
        (NP.≤-reflexive (alg (M.C k (suc c)) K₀ (M.σ k (suc c)) (M.σ′ k (suc c)) n))

    package-linear : Linear B → Linear B′
    package-linear lin k c with lin k (M.c₁ k (suc c))
    ... | K₀ , le = (L +ₙ (12 +ₙ 5 ×ₙ M.σ k (suc c) +ₙ 5 ×ₙ M.σ′ k (suc c))) , λ n →
      NP.≤-trans (NP.≤-reflexive (alg (M.Hn k (suc c) n) n (M.σ k (suc c)) (M.σ′ k (suc c))))
      (NP.≤-trans (NP.+-monoˡ-≤ _ (Hn-linear k c K₀ le n))
        (NP.≤-reflexive (sym (NP.*-distribʳ-+ n L _))))
      where
      L : ℕ
      L = M.C k (suc c) +ₙ K₀ +ₙ 2 +ₙ M.σ k (suc c) +ₙ M.σ′ k (suc c)
      alg : ∀ H n σ σ′ → (((H +ₙ 0) +ₙ (n +ₙ (n +ₙ (σ ×ₙ n +ₙ σ′ ×ₙ n)))) +ₙ ((n +ₙ (n +ₙ (σ ×ₙ n +ₙ σ′ ×ₙ n))) +ₙ (n +ₙ (n +ₙ (n +ₙ (σ ×ₙ n +ₙ σ′ ×ₙ n))))))
              +ₙ ((n +ₙ (n +ₙ (n +ₙ (σ ×ₙ n +ₙ σ′ ×ₙ n)))) +ₙ (n +ₙ (n +ₙ (σ ×ₙ n +ₙ σ′ ×ₙ n)))) ≡ H +ₙ (12 +ₙ 5 ×ₙ σ +ₙ 5 ×ₙ σ′) ×ₙ n
      alg = solve 4 (λ H n σ σ′ → (((H :+ con 0) :+ (n :+ (n :+ (σ :* n :+ σ′ :* n)))) :+ ((n :+ (n :+ (σ :* n :+ σ′ :* n))) :+ (n :+ (n :+ (n :+ (σ :* n :+ σ′ :* n))))))
              :+ ((n :+ (n :+ (n :+ (σ :* n :+ σ′ :* n)))) :+ (n :+ (n :+ (σ :* n :+ σ′ :* n)))) := H :+ (con 12 :+ con 5 :* σ :+ con 5 :* σ′) :* n) refl

  ----------------------------------------------------------------------
  -- Y ≡ 0

  zero-case : (∀ i → Y i ≡ 0ℚ) → Σ (ℕ → ℕ → ℕ → ℕ) λ B′ → Linear B′ × direct z X Z ⪯[ B′ ] direct z Y Z
  zero-case y0 = (λ _ _ _ → 0) , (λ _ _ → 0 , λ n → z≤n) , λ k c → 0 , λ n _ →
    Approx-≈ˡ {X = direct z Y Z} (λ i → sym (eq i)) (Approx-refl 0 k (suc c) n (direct z Y Z))
    where
    N : ℕ
    N = proj₁ (hyp 0 (a +ₙ β +ₙ 1))
    x0 : ∀ i → X i ≡ 0ℚ
    x0 = zero-target {a = a} {β = β} y0 bX NP.≤-refl (s≤s z≤n)
           (proj₂ (hyp 0 (a +ₙ β +ₙ 1)) (suc N) (NP.n≤1+n N))
    eq : ∀ i → direct z X Z i ≡ direct z Y Z i
    eq = direct-cong z (λ i → trans (x0 i) (sym (y0 i))) (λ i → refl)

  ----------------------------------------------------------------------
  -- The theorem

  dsum-⪯ : Σ (ℕ → ℕ → ℕ → ℕ) λ B′ → (Linear B → Linear B′) × direct z X Z ⪯[ B′ ] direct z Y Z
  dsum-⪯ with zero-or-nonzero Y
  ... | inj₁ nz = Nonzero.B′ nz , Nonzero.package-linear nz , Nonzero.package nz
  ... | inj₂ y0 with zero-case y0
  ...   | B′ , lin , r = B′ , (λ _ → lin) , r
