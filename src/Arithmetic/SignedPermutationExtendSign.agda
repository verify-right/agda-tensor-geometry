{-# OPTIONS --safe --without-K #-}

-- Extension by the identity preserves the sign of the underlying permutation.
--
-- `sgnB (ext f) = sgnB f` for a permutation f of Fin m and an embedding Fin m ↪ Fin n, so
-- `extend` preserves `Honest` (the stored sign is the sign of the underlying map).
-- Proof: sort f by transpositions.  If f fixes every j < k, then either f k = k, or
-- g = (k  f k) ∘ f fixes every j ≤ k and f = (f k  k) ∘ g.  Both `sgnB` and `sgnB ∘ ext` are
-- multiplicative (`sgnB-∘`, `ext-∘`) and send a transposition to `true`
-- (`sgnB-transpose`, `extend-transposition`).
-- Reference: Lang, Algebra, Ch. I §5 (every permutation is a product of transpositions).

module Arithmetic.SignedPermutationExtendSign where

open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Maybe.Base using (just; nothing)
import Data.Fin.Permutation as FP
import Data.Fin.Permutation.Components as PC
open import Data.Fin.Properties using (_≟_; toℕ-injective; toℕ<n; toℕ-fromℕ<)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (Inverse)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality
open import Data.Bool.Base using (_xor_; true; false)

open import Arithmetic.SignedPermutationAction using (SPerm; _∘ₚ_; transposition)
open SPerm
open import Arithmetic.SignedPermutationList using (_≈ₛ_; Honest)
open import Arithmetic.SignedPermutationExtend using (Emb; module Emb; extend; ext; ext-cong; ext-∘; ext-just; ext-nothing; ι-inj; extend-transposition)
open import Arithmetic.PermutationSign using (sgnB; sgnB-id; sgnB-cong; sgnB-∘; sgnB-transpose)
open import Arithmetic.MonotonePermutation using (perm-inj)

private
  to : ∀ {k} → SPerm (Fin k) → Fin k → Fin k
  to p = Inverse.to (π p)

  transpose-other : ∀ {k} (i j x : Fin k) → ¬ x ≡ i → ¬ x ≡ j → PC.transpose i j x ≡ x
  transpose-other i j x xi xj with x ≟ i
  ... | yes e = ⊥-elim (xi e)
  ... | no _ with x ≟ j
  ...   | yes e = ⊥-elim (xj e)
  ...   | no _ = refl

module _ {m n : ℕ} (E : Emb m n) where
  open Emb E

  ext-id : ∀ x → ext E (λ a → a) x ≡ x
  ext-id x = go (pre x) refl
    where
    go : ∀ p → pre x ≡ p → ext E (λ a → a) x ≡ x
    go (just a) q = trans (ext-just E (λ a → a) q) (ι-pre q)
    go nothing  q = ext-nothing E (λ a → a) q

  -- p fixes every j < k
  Fixes : ℕ → SPerm (Fin m) → Set
  Fixes k p = ∀ j → toℕ j < k → to p j ≡ j

  all-fixed : ∀ p → (∀ j → to p j ≡ j) → sgnB (to (extend E p)) ≡ sgnB (to p)
  all-fixed p fx =
    trans (sgnB-cong (λ x → trans (ext-cong E fx x) (ext-id x)))
      (trans (sgnB-id n) (sym (trans (sgnB-cong fx) (sgnB-id m))))

  -- the step: k is the first position not yet known to be fixed
  step : ∀ k (p : SPerm (Fin m)) → Fixes k p → ∀ (i : Fin m) → toℕ i ≡ k →
    (∀ g → Fixes (suc k) g → sgnB (to (extend E g)) ≡ sgnB (to g)) →
    sgnB (to (extend E p)) ≡ sgnB (to p)
  step k p fx i ik ih with to p i ≟ i
  ... | yes e = ih p fx′
    where
    fx′ : Fixes (suc k) p
    fx′ j lt with ℕP.m≤n⇒m<n∨m≡n (ℕP.≤-pred lt)
    ... | inj₁ lt′ = fx j lt′
    ... | inj₂ jk = trans (cong (to p) (toℕ-injective (trans jk (sym ik)))) (trans e (sym (toℕ-injective (trans jk (sym ik)))))
  ... | no ne = result
    where
    i′ = to p i
    τ  = transposition i i′ (λ e → ne (sym e))
    q  = transposition i′ i ne
    g  = τ ∘ₚ p

    fg : Fixes (suc k) g
    fg j lt with ℕP.m≤n⇒m<n∨m≡n (ℕP.≤-pred lt)
    ... | inj₂ jk = trans (cong (λ z → PC.transpose i i′ (to p z)) ji) (trans (PC.transpose[i,j,j]≡i i i′) (sym ji))
      where
      ji : j ≡ i
      ji = toℕ-injective (trans jk (sym ik))
    ... | inj₁ lt′ = trans (cong (PC.transpose i i′) (fx j lt′)) (transpose-other i i′ j j≢i j≢i′)
      where
      j≢i : ¬ j ≡ i
      j≢i e = ℕP.<-irrefl (trans (cong toℕ e) ik) lt′
      j≢i′ : ¬ j ≡ i′
      j≢i′ e = j≢i (perm-inj (π p) (trans (fx j lt′) e))

    pq : ∀ x → to p x ≡ to q (to g x)
    pq x = sym (PC.transpose-transpose {i = i} {j = i′} {k = to p x} {l = to g x} refl)

    inj : ∀ {k} (r : SPerm (Fin k)) {x y} → to r x ≡ to r y → x ≡ y
    inj r = perm-inj (π r)

    sg-q : sgnB (to q) ≡ true
    sg-q = sgnB-transpose m i′ i ne

    sg-p : sgnB (to p) ≡ true xor sgnB (to g)
    sg-p = trans (sgnB-cong pq) (trans (sgnB-∘ {g = to q} {h = to g} (λ _ _ → inj q) (λ _ _ → inj g)) (cong (_xor sgnB (to g)) sg-q))

    ι≢ : ¬ ι i′ ≡ ι i
    ι≢ e = ne (ι-inj E e)
    
    sg-ext-q : sgnB (to (extend E q)) ≡ true
    sg-ext-q = trans (sgnB-cong (_≈ₛ_.fun≈ (extend-transposition E i′ i ne))) (sgnB-transpose n (ι i′) (ι i) ι≢)

    sg-ext-p : sgnB (to (extend E p)) ≡ true xor sgnB (to (extend E g))
    sg-ext-p = trans (sgnB-cong (λ x → trans (ext-cong E pq x) (ext-∘ E (to q) (to g) x)))
      (trans (sgnB-∘ {g = to (extend E q)} {h = to (extend E g)} (λ _ _ → inj (extend E q)) (λ _ _ → inj (extend E g)))
        (cong (_xor sgnB (to (extend E g))) sg-ext-q))

    result : sgnB (to (extend E p)) ≡ sgnB (to p)
    result = trans sg-ext-p (trans (cong (true xor_) (ih g fg)) (sym sg-p))

  sgnB-extend-go : ∀ d k (p : SPerm (Fin m)) → m ≤ k + d → Fixes k p → sgnB (to (extend E p)) ≡ sgnB (to p)
  sgnB-extend-go d k p le fx with k ℕP.<? m
  ... | no k≮m = all-fixed p (λ j → fx j (ℕP.<-≤-trans (toℕ<n j) (ℕP.≮⇒≥ k≮m)))
  sgnB-extend-go zero k p le fx | yes k<m = ⊥-elim (ℕP.<⇒≱ k<m (subst (m ≤_) (ℕP.+-identityʳ k) le))
  sgnB-extend-go (suc d) k p le fx | yes k<m =
    step k p fx (fromℕ< k<m) (toℕ-fromℕ< k<m)
      (λ g fg → sgnB-extend-go d (suc k) g (subst (m ≤_) (ℕP.+-suc k d) le) fg)

  sgnB-extend : ∀ p → sgnB (to (extend E p)) ≡ sgnB (to p)
  sgnB-extend p = sgnB-extend-go m zero p ℕP.≤-refl (λ j ())

  honest-extend : ∀ p → Honest p → Honest (extend E p)
  honest-extend p h = trans h (sym (sgnB-extend p))
