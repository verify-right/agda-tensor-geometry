{-# OPTIONS --safe --without-K #-}
-- A finite progression-free family for Eto, Lemma A.5.
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
-- Instead of selecting a large sphere, append the squared norm as a
-- high digit. In base 2q, adding two q-ary words produces no carries.
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s)
module Arithmetic.Paraboloid (n : ℕ) where

import Data.Nat.Properties as N
open import Data.Nat.DivMod using (_%_; m<n⇒m%n≡m; [m+kn]%n≡m%n)
open import Data.Fin.Base using (Fin; combine; remQuot; toℕ)
import Data.Fin.Properties as F
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst; subst₂)
open import Data.Empty using (⊥-elim)
open import Arithmetic.DigitConvexity using (convex)
open import Arithmetic.TriangleSupport using (ProgressionFree; double)
open import Algebra.Properties.CommutativeSemigroup N.+-commutativeSemigroup using (medial)

q = suc n
radix = q + q
Word : ℕ → Set
Word k = Fin (q ^ k)

private
  head : ∀ k → Word (suc k) → ℕ
  head k x = toℕ (proj₁ (remQuot {q} (q ^ k) x))
  tail : ∀ k → Word (suc k) → Word k
  tail k x = proj₂ (remQuot {q} (q ^ k) x)

  rebuild : ∀ k x y → head k x ≡ head k y → tail k x ≡ tail k y → x ≡ y
  rebuild k x y h t = trans (sym (F.combine-remQuot {q} (q ^ k) x))
    (trans (cong₂ combine (F.toℕ-injective h) t) (F.combine-remQuot {q} (q ^ k) y))

  small : ∀ k x → head k x < q
  small k x = F.toℕ<n (proj₁ (remQuot {q} (q ^ k) x))

energy : ∀ k → Word k → ℕ
energy zero _ = 0
energy (suc k) x = head k x * head k x + energy k (tail k x)

pack : ∀ k → Word k → ℕ → ℕ
pack zero _ a = a
pack (suc k) x a = head k x + pack k (tail k x) a * radix

code : ∀ k → Word k → ℕ
code k x = pack k x (energy k x)

private
  low : ∀ i j → i < radix → (i + j * radix) % radix ≡ i
  low i j lt = trans ([m+kn]%n≡m%n i j radix) (m<n⇒m%n≡m lt)

  arrange : ∀ i j a b → (i + a * radix) + (j + b * radix) ≡ i + j + (a + b) * radix
  arrange i j a b = trans (medial i (a * radix) j (b * radix))
    (cong (i + j +_) (sym (N.*-distribʳ-+ radix a b)))

  separate : ∀ i j l a b c → i < q → j < q → l < q →
    (i + a * radix) + (j + b * radix) ≡ (l + c * radix) + (l + c * radix) →
    (i + j ≡ l + l) × (a + b ≡ c + c)
  separate i j l a b c hi hj hl eq = h , N.*-cancelʳ-≡ (a + b) (c + c) radix
    (N.+-cancelˡ-≡ (l + l) _ _ (trans (cong (_+ (a + b) * radix) (sym h)) full))
    where
    full = trans (sym (arrange i j a b)) (trans eq (arrange l l c c))
    h = trans (sym (low (i + j) (a + b) (N.+-mono-< hi hj)))
      (trans (cong (_% radix) full) (low (l + l) (c + c) (N.+-mono-< hl hl)))

  Test : ∀ k → Word k → Word k → Word k → Set
  Test k x y z = ((x ≡ z) × (y ≡ z)) ⊎
    (energy k z + energy k z < energy k x + energy k y)

  sq : ℕ → ℕ
  sq a = a * a

  join : ∀ k x y z →
    (sq (head k z) + sq (head k z)) + (energy k (tail k z) + energy k (tail k z)) <
    (sq (head k x) + sq (head k y)) + (energy k (tail k x) + energy k (tail k y)) →
    energy (suc k) z + energy (suc k) z < energy (suc k) x + energy (suc k) y
  join k x y z = subst₂ _<_ (medial (h z) (h z) (e z) (e z)) (medial (h x) (h y) (e x) (e y))
    where
    h = λ u → sq (head k u)
    e = λ u → energy k (tail k u)

  lift : ∀ k x y z → head k x + head k y ≡ head k z + head k z →
    Test k (tail k x) (tail k y) (tail k z) → Test (suc k) x y z
  lift k x y z eq result with convex (head k x) (head k y) (head k z) eq | result
  ... | inj₁ (h , j) | inj₁ (p , r) = inj₁ (rebuild k x z h p , rebuild k y z j r)
  ... | inj₁ (h , j) | inj₂ lt = inj₂ (join k x y z (N.+-mono-≤-<
    (N.≤-reflexive (cong₂ _+_ (cong sq (sym h)) (cong sq (sym j)))) lt))
  ... | inj₂ lt | inj₁ (p , r) = inj₂ (join k x y z
    (N.+-mono-<-≤ lt (N.≤-reflexive (cong₂ _+_ (cong (energy k) (sym p)) (cong (energy k) (sym r))))))
  ... | inj₂ lt | inj₂ lt′ = inj₂ (join k x y z (N.+-mono-< lt lt′))

  check : ∀ k x y z a b c → pack k x a + pack k y b ≡ pack k z c + pack k z c →
    (a + b ≡ c + c) × Test k x y z
  check zero Data.Fin.Base.zero Data.Fin.Base.zero Data.Fin.Base.zero a b c eq = eq , inj₁ (refl , refl)
  check (suc k) x y z a b c eq = proj₁ rec , lift k x y z (proj₁ parts) (proj₂ rec)
    where
    parts = separate (head k x) (head k y) (head k z)
      (pack k (tail k x) a) (pack k (tail k y) b) (pack k (tail k z) c)
      (small k x) (small k y) (small k z) eq
    rec = check k (tail k x) (tail k y) (tail k z) a b c (proj₂ parts)

rigid : ∀ k x y z → code k x + code k y ≡ code k z + code k z → (x ≡ z) × (y ≡ z)
rigid k x y z eq with check k x y z (energy k x) (energy k y) (energy k z) eq
... | _ , inj₁ same = same
... | e , inj₂ lt = ⊥-elim (N.<-irrefl (sym e) lt)

image : ℕ → ℕ → Set
image k a = Σ (Word k) (λ x → code k x ≡ a)

free : ∀ k → ProgressionFree (image k)
free k (x , refl) (y , refl) (z , refl) eq with rigid k x y z (trans eq (double (code k z)))
... | refl , refl = refl , refl

injective : ∀ k x y → code k x ≡ code k y → x ≡ y
injective k x y e = proj₁ (rigid k x y y (cong (_+ code k y) e))

capacity : ℕ → ℕ
capacity k = suc (k * (q * q)) * radix ^ k

private
  energy-bound : ∀ k x → energy k x ≤ k * (q * q)
  energy-bound zero x = z≤n
  energy-bound (suc k) x = N.+-mono-≤ (N.*-mono-≤ h h) (energy-bound k (tail k x))
    where h = N.<⇒≤ (small k x)

  pack-bound : ∀ k x a d → a < d → pack k x a < d * radix ^ k
  pack-bound zero x a d lt rewrite N.*-identityʳ d = lt
  pack-bound (suc k) x a d lt = N.<-≤-trans
    (N.+-mono-<-≤ (N.<-≤-trans (small k x) (N.m≤m+n q q)) N.≤-refl)
    (N.≤-trans (N.*-monoˡ-≤ radix (pack-bound k (tail k x) a d lt))
      (N.≤-reflexive (trans (N.*-assoc d (radix ^ k) radix)
        (cong (d *_) (N.*-comm (radix ^ k) radix)))))

bounded : ∀ k x → code k x < capacity k
bounded k x = pack-bound k x (energy k x) (suc (k * (q * q))) (s≤s (energy-bound k x))

fits : ∀ k → q ^ k ≤ capacity k
fits k = N.≤-trans (N.^-monoˡ-≤ k (N.m≤m+n q q))
  (N.m≤m+n (radix ^ k) (k * (q * q) * radix ^ k))
