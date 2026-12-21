{-# OPTIONS --safe --without-K #-}
-- The leading coefficient of the expanded matched polynomial, at the paired output entry.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- Fix q = suc n. An output letter (h, v) is `combine h v`, outer index first, as in
-- `Arithmetic.SquareAlphabet` and `Arithmetic.SquareVertexMaps`. The output in question
-- has letters (h, v₁), (h, v₂) on the a-pair and (k, u₁), (k, u₂) on the b-pair, so the
-- two primary labels agree. `SquareNodePolynomial.Expanded.leading` gives leading value
-- δ(v₁, v₂) · δ(u₁, u₂) at degree 6n². `SquarePairedTarget.decoded` splits the entry `U`
-- into the four component identities. Each shared primary is 1# by `SquareStar.I-diag`,
-- and `SquareDeltaFin.δ≈I` replaces the two secondary identities by the ℕ deltas. The
-- leading coefficient is therefore this `U` entry. The bounds h ≤ n, v₁ ≤ n, v₂ ≤ n,
-- k ≤ n, u₁ ≤ n and u₂ ≤ n are `toℕ i ≤ pred q`. The node-count hypothesis
-- 4n < length as and the centre index `toℕ centre ≡ 2n` are separate arguments.
-- `SquarePairedTarget.one` already gives 1# when the secondaries agree as well; that
-- proof is not repeated. This carries a coefficient to an output entry. It is not the
-- five-leg contraction.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareTargetLead {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
  using (Carrier; _≈_; _*_; 1#; sym; trans; *-cong; *-identityˡ; semiring
        ; commutativeSemiring; setoid)
  renaming (refl to ≈-refl)
open import Data.Fin.Base using (Fin; toℕ; combine)
open import Data.Fin.Properties using (remQuot-combine; toℕ≤pred[n])
open import Data.List.Base using (List; length)
open import Data.Nat.Base using (ℕ; suc; _<_) renaming (_*_ to _ℕ*_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; cong)
  renaming (sym to ≡-sym; refl to ≡-refl)
open import Tensor.Index using (Index)
open import Matrix.Base semiring using (I)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Arithmetic.SquareWeights R using (Weight)
open import Arithmetic.SquareLeadingTerm using (module Leading)
open Leading R using (δ)
open import Arithmetic.SquareDeltaFin R using (δ≈I)
open import Arithmetic.SquareStar semiring using (I-diag)
open import Arithmetic.SquarePairedTarget semiring
  using (U; decoded; primary; secondary; output)
open import Polynomial.ListRing R using (polyRing)
open import Arithmetic.ListMapDegeneration R using (laws)
import Tensor.Coefficients as Coefficients
open Coefficients.Leading commutativeSemiring
  (CommutativeRing.commutativeSemiring polyRing) laws using (Lead)
open import Arithmetic.SquareNodePolynomial R using (module Expanded)

private
  -- `combine` puts the outer index first, and `remQuot` reads it back.
  prim : ∀ {q} (a b : Fin q) → primary {q} (combine {q} {q} a b) ≡ a
  prim {q} a b = cong proj₁ (remQuot-combine {q} {q} a b)

  sec : ∀ {q} (a b : Fin q) → secondary {q} (combine {q} {q} a b) ≡ b
  sec {q} a b = cong proj₂ (remQuot-combine {q} {q} a b)

  same-I : ∀ {m} {i i′ j j′ : Fin m} → i ≡ i′ → j ≡ j′ → I i j ≈ I i′ j′
  same-I ≡-refl ≡-refl = ≈-refl

-- Node list, centre index and output labels. `q = suc n`.
module At (as : List Carrier) (sep : Sep as) (n : ℕ)
          (centre : Fin (length as)) (centre≡ : toℕ centre ≡ 2 ℕ* n)
          (enough : 4 ℕ* n < length as) (w : Weight (ℕ × ℕ))
          (h v₁ v₂ k u₁ u₂ : Fin (suc n)) (o : Fin 1) where

  q : ℕ
  q = suc n

  xa xa′ xb xb′ : Fin (q ℕ* q)
  xa  = combine {q} {q} h v₁
  xa′ = combine {q} {q} h v₂
  xb  = combine {q} {q} k u₁
  xb′ = combine {q} {q} k u₂

  -- The output entry whose decoded primaries are h and k.
  ix : Index (output q)
  ix = xa , xa′ , xb , xb′ , o , tt

  private
    module E = Expanded as sep n centre centre≡ enough w
      (toℕ h) (toℕ v₁) (toℕ v₂) (toℕ k) (toℕ u₁) (toℕ u₂)
      (toℕ≤pred[n] h) (toℕ≤pred[n] v₁) (toℕ≤pred[n] v₂)
      (toℕ≤pred[n] k) (toℕ≤pred[n] u₁) (toℕ≤pred[n] u₂)
  open E public using (expanded)
  open E using (leading)

  -- δ(v₁, v₂) · δ(u₁, u₂) is the decoded entry with matching primaries.
  value : δ (toℕ v₁) (toℕ v₂) * δ (toℕ u₁) (toℕ u₂) ≈ U {q} ix
  value = begin
      δ (toℕ v₁) (toℕ v₂) * δ (toℕ u₁) (toℕ u₂)  ≈⟨ *-cong (δ≈I v₁ v₂) (δ≈I u₁ u₂) ⟩
      I v₁ v₂ * I u₁ u₂                          ≈⟨ *-cong (sym (*-identityˡ (I v₁ v₂)))
                                                               (sym (*-identityˡ (I u₁ u₂))) ⟩
      (1# * I v₁ v₂) * (1# * I u₁ u₂)            ≈⟨ *-cong (*-cong (sym (I-diag h)) ≈-refl)
                                                               (*-cong (sym (I-diag k)) ≈-refl) ⟩
      (I h h * I v₁ v₂) * (I k k * I u₁ u₂)      ≈⟨ components ⟩
      (I (primary {q} xa) (primary {q} xa′) * I (secondary {q} xa) (secondary {q} xa′)) *
      (I (primary {q} xb) (primary {q} xb′) * I (secondary {q} xb) (secondary {q} xb′))
                                                 ≈⟨ sym (decoded {q} xa xa′ xb xb′ o) ⟩
      U {q} ix                                   ∎
    where
    open import Relation.Binary.Reasoning.Setoid setoid
    components =
      *-cong (*-cong (same-I (≡-sym (prim h v₁)) (≡-sym (prim h v₂)))
                     (same-I (≡-sym (sec h v₁)) (≡-sym (sec h v₂))))
             (*-cong (same-I (≡-sym (prim k u₁)) (≡-sym (prim k u₂)))
                     (same-I (≡-sym (sec k u₁)) (≡-sym (sec k u₂))))

  -- `Expanded.leading`, moved from the ℕ deltas onto this entry.
  lead : Lead (6 ℕ* n ℕ* n) expanded (U {q} ix)
  lead = proj₁ leading , trans (proj₂ leading) value
