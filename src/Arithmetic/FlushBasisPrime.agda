{-# OPTIONS --safe --without-K #-}
-- Greedy flush with invertible transition matrix over the prime field 𝔽_p.
--
-- `Arithmetic.FlushBasis.flush-invertible-sharp` for K = 𝔽_p (`Arithmetic.FinPrimeField`, propositional equality on
-- `Fin p`), scalar set S = Fin p and ι = id. The distinct-scalar supply of `Arithmetic.GreedyFlushSharp` is the
-- list of the first c₊ + 1 elements of `Fin p`, which exists exactly when c₊ < p.
--
-- Hypothesis. c₊ < p, where c₊ is the number of blocks with rᵢ > 0 (`GreedyFlushSharp.c₊`). Since c₊ ≤ n and
-- c₊ ≤ R = Σ rᵢ, p > R suffices (|F| > R of Chen–Yuan, arXiv:2611.28474v2, Lemma 3.4 as reported); c₊ < p is weaker.
-- Over ℚ the supply is `Arithmetic.RationalScalarSupply.supply` and needs no hypothesis.
--
-- Result (`prime-flush-invertible`). If c₊ < p, a flush of t = rᵢ₀ = max rᵢ steps completed by coordinate vectors
-- gives d columns, independent and spanning 𝔽_p^d (so U is invertible), with every Mᵢ v in the span of their images.
open import Data.Nat.Base using (ℕ; suc; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (map; sum; filter; allFin; _∷_; [])
open import Data.Nat.Properties using (_<?_)
open import Relation.Nullary.Decidable using (Dec; yes; no)
import Data.List.Properties as ListP
import Relation.Binary.PropositionalEquality as ≡
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)

module Arithmetic.FlushBasisPrime (k : ℕ) (prime : Prime (modulus k)) where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Data.Fin.Base using (Fin; inject≤)
import Data.Fin.Properties as Fin
open import Data.List.Base using (List; _++_; length)
open import Data.Product.Base using (Σ; _×_; _,_)
import Data.Product.Base
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Arithmetic.FinPrimeField k prime as FP
open FP using (F; 𝟘; 𝟙)

p : ℕ
p = modulus k

-- 𝔽_p as a bundle.
𝔽 : CommutativeRing 0ℓ 0ℓ
𝔽 = record { Carrier = F ; _≈_ = _≡_ ; _+_ = FP._⊕_ ; _*_ = FP._⊗_ ; -_ = FP.⊖_ ; 0# = 𝟘 ; 1# = 𝟙
           ; isCommutativeRing = FP.isCommutativeRing }

open import Relation.Nullary.Negation using (¬_)
inv : ∀ {x : F} → ¬ (x ≡ 𝟘) → Σ F (λ y → x FP.⊗ y ≡ 𝟙)
inv {x} nz = FP.inverse x nz

-- The first c + 1 elements of 𝔽_p, for c < p, as a distinct-scalar list (ι = id).
module _ {ℓ} (d : ℕ) (A : LeftModule (CommutativeRing.ring 𝔽) 0ℓ ℓ) where
  import Arithmetic.FlushBasis 𝔽 d A Fin._≟_ inv FP.nontrivial (Fin p) (λ x → x) as FB
  import Arithmetic.GreedyFlushSharp 𝔽 (FB.V) A Fin._≟_ inv FP.nontrivial (Fin p) (λ x → x) as GFS
  import Arithmetic.GreedyStepList 𝔽 (FB.V) Fin._≟_ inv FP.nontrivial (Fin p) (λ x → x) as GS
  import Arithmetic.ColumnFlush 𝔽 Fin._≟_ inv as CF

  import Arithmetic.GreedyIterate 𝔽 FB.V Fin._≟_ inv FP.nontrivial (Fin p) (λ x → x) (LeftModule.Carrierᴹ A) as GI
  import Arithmetic.GreedyFlushSpan 𝔽 FB.V A Fin._≟_ inv FP.nontrivial (Fin p) (λ x → x) as GF
  import Arithmetic.GreedyFlush 𝔽 FB.V A Fin._≟_ inv FP.nontrivial (Fin p) (λ x → x) as GFl
  import Arithmetic.BasisCompletion 𝔽 Fin._≟_ inv FP.nontrivial as BC
  import Arithmetic.RankSeparation 𝔽 Fin._≟_ inv as RS
  import Arithmetic.FlushState 𝔽 A inv as FA
  open import Data.Fin.Base using (Fin)
  private
    module Am = LeftModule A
    Vec = LeftModule.Carrierᴹ FB.V

  prime-supply : ∀ {c} → c < p → ∀ (ray : Vec → Fin p → Vec → Vec) → Σ (Fin (suc c) → Fin p) (CF.Distinct {V = Vec} (λ x → x) ray)
  prime-supply {c} c<p ray = (λ i → inject≤ i c<p) , λ i j e → Fin.inject≤-injective c<p c<p i j e

  module _ (B : GI.Blocks) (let open GI.Blocks B) (c₊<p : GFS.c₊ B < p)
    (i₀ : Fin n) (max : ∀ i → r i ≤ r i₀)
    (M : Fin n → LeftModule.Carrierᴹ FB.V → Am.Carrierᴹ) (LM : ∀ i → GF.LinMap (M i)) where

    private σ = prime-supply c₊<p GS.ray

    prime-flush-invertible :
      GF.Factorization B (λ j → Data.Product.Base.proj₁ (GFl.columns B (GFS.uniform-scal B σ) (r i₀) max j)) M LM →
      Σ (List (LeftModule.Carrierᴹ FB.V)) λ ds →
        (Σ (List (LeftModule.Carrierᴹ FB.V)) λ es → ds ≡ es ++ GI.Run.us (GI.run B (GFS.uniform-scal B σ) (r i₀))) ×
        BC.Indep ds × length ds ≡ d × (∀ v → RS.Comb ds v) ×
        (∀ i v → FA.Span (FB.Images B (GFS.uniform-scal B σ) (r i₀) max M LM ds) (M i v))
    prime-flush-invertible = FB.flush-invertible-sharp B σ i₀ max M LM

  -- |F| > R form. R = Σ rᵢ bounds c₊, so p > R suffices.
  module _ (B : GI.Blocks) (let open GI.Blocks B) where
    private
      Σr : ℕ
      Σr = sum (map r (allFin n))

      active≤sum : ∀ xs → length (filter (λ i → 0 <? r i) xs) ≤ sum (map r xs)
      active≤sum [] = z≤n
      active≤sum (x ∷ xs) = step (0 <? r x)
        where
          step : Dec (0 < r x) → length (filter (λ i → 0 <? r i) (x ∷ xs)) ≤ sum (map r (x ∷ xs))
          step (yes 0<r) = ≡.subst (λ l → length l ≤ sum (map r (x ∷ xs))) (≡.sym (ListP.filter-accept (λ i → 0 <? r i) 0<r))
            (ℕP.+-mono-≤ 0<r (active≤sum xs))
          step (no ¬0<r) = ≡.subst (λ l → length l ≤ sum (map r (x ∷ xs))) (≡.sym (ListP.filter-reject (λ i → 0 <? r i) ¬0<r))
            (ℕP.≤-trans (active≤sum xs) (ℕP.m≤n+m _ (r x)))

    c₊≤Σr : GFS.c₊ B ≤ Σr
    c₊≤Σr = active≤sum (allFin n)

    Σr<p⇒c₊<p : Σr < p → GFS.c₊ B < p
    Σr<p⇒c₊<p = ℕP.≤-trans (s≤s c₊≤Σr)
