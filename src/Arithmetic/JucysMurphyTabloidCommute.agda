{-# OPTIONS --safe --without-K #-}

-- The Jucys-Murphy elements on the permutation module on tabloids are ℤ-linear and commute.
--
-- X_m = Σ_{j < m} (j m) acts on integer functions of tabloids by
-- (X_m f)(r) = Σ_{j < m} f (r ∘ (j m)) (`Arithmetic.JucysMurphyTabloid.jucysMurphy-coordinate`).
-- Results:
--   * `jucysMurphy-cong`, `jucysMurphy-⊕`, `jucysMurphy-∙`: X_m is a ℤ-linear map;
--   * `jucysMurphy-commute`: X_i (X_m f) = X_m (X_i f).
--
-- Proof of the second.  Let i < m.  For a < i the transposition σ = (a i) fixes m and permutes the
-- entries below m, and σ (j m) = (σ j  m) σ (`conjugate`).  Hence Σ_{j < m} f (r ∘ (a i) ∘ (j m)) =
-- Σ_{j < m} f (r ∘ (j m) ∘ (a i)) by the substitution j ↦ σ j.  Sum over a < i.
--
-- References: A. Jucys, Symmetric polynomials and the center of the symmetric group ring,
-- Rep. Math. Phys. 5 (1974), 107-112; G. E. Murphy, J. Algebra 69 (1981), 287-297.

module Arithmetic.JucysMurphyTabloidCommute where

open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.CommutativeMonoid.Sum as Sum
import Algebra.Properties.Semiring.Sum as SemiringSum
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
import Data.Fin.Permutation as Perm
import Data.Fin.Permutation.Components as PC
import Data.Fin.Properties as FinP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no)

open import Arithmetic.DecidableCount using (when; when-yes; when-no)
open import Arithmetic.JucysMurphyTabloid using (jucysMurphy; jucysMurphy-coordinate)
open import Arithmetic.TabloidDominance using (Tabloid)
open import Arithmetic.TabloidDominanceGeneral using (module Swap)
import Arithmetic.TabloidModule as TM

private
  module Z = Sum ZP.+-0-commutativeMonoid
  module ZS = SemiringSum (CommutativeRing.semiring ZP.+-*-commutativeRing)

  when-+ : ∀ {A : Set} (d : Dec A) x y → when d (x ℤ.+ y) ≡ when d x ℤ.+ when d y
  when-+ (yes _) x y = refl
  when-+ (no _)  x y = refl

  when-* : ∀ {A : Set} (d : Dec A) c x → when d (c ℤ.* x) ≡ c ℤ.* when d x
  when-* (yes _) c x = refl
  when-* (no _)  c x = sym (ZP.*-zeroʳ c)

  when-sum : ∀ {A : Set} (d : Dec A) {k} (g : Fin k → ℤ) → when d (Z.sum g) ≡ Z.sum (λ j → when d (g j))
  when-sum (yes _) g = refl
  when-sum (no _)  {k} g = sym (Z.sum-replicate-zero k)

  when-swap : ∀ {A B : Set} (d : Dec A) (e : Dec B) x → when d (when e x) ≡ when e (when d x)
  when-swap (yes _) e       x = refl
  when-swap (no _)  (yes _) x = refl
  when-swap (no _)  (no _)  x = refl

  when-iff : ∀ {A B : Set} (d : Dec A) (e : Dec B) → (A → B) → (B → A) → ∀ x → when d x ≡ when e x
  when-iff (yes a) e f g x = sym (when-yes e (f a) x)
  when-iff (no ¬a) e f g x = sym (when-no e (¬a ∘ g) x)

  -- the same value under the guard is enough
  when-value : ∀ {A : Set} (d : Dec A) {x y} → (A → x ≡ y) → when d x ≡ when d y
  when-value (yes a) h = h a
  when-value (no _)  h = refl

------------------------------------------------------------------------
-- Conjugation of a transposition

module _ {n : ℕ} where

  -- σ (j m) = (σ j  m) σ if σ is injective and fixes m
  conjugate : ∀ (σ : Fin n → Fin n) → (∀ {x y} → σ x ≡ σ y → x ≡ y) → ∀ m → σ m ≡ m → ∀ j x →
    σ (PC.transpose j m x) ≡ PC.transpose (σ j) m (σ x)
  conjugate σ inj m fix j x = go (Swap.T-case {n} {n} j m x)
    where
    go : (x ≡ j × PC.transpose j m x ≡ m) ⊎ (x ≡ m × PC.transpose j m x ≡ j) ⊎
         (x ≢ j × x ≢ m × PC.transpose j m x ≡ x) → σ (PC.transpose j m x) ≡ PC.transpose (σ j) m (σ x)
    go (inj₁ (x≡j , e)) = trans (cong σ e) (trans fix
      (sym (trans (cong (PC.transpose (σ j) m ∘ σ) x≡j) (PC.transpose[i,j,i]≡j (σ j) m))))
    go (inj₂ (inj₁ (x≡m , e))) = trans (cong σ e)
      (sym (trans (cong (PC.transpose (σ j) m) (trans (cong σ x≡m) fix)) (PC.transpose[i,j,j]≡i (σ j) m)))
    go (inj₂ (inj₂ (x≢j , x≢m , e))) = trans (cong σ e)
      (sym (Swap.T-other {n} {n} (σ j) m (x≢j ∘ inj) (λ q → x≢m (inj (trans q (sym fix))))))

private
  module _ {n : ℕ} where
    module _ (a i m : Fin n) (a<i : a Fin.< i) (i<m : i Fin.< m) where
      σ : Fin n → Fin n
      σ = PC.transpose a i

      σ-involutive : ∀ x → σ (σ x) ≡ x
      σ-involutive x = go (Swap.T-case {n} {n} a i x)
        where
        go : (x ≡ a × σ x ≡ i) ⊎ (x ≡ i × σ x ≡ a) ⊎ (x ≢ a × x ≢ i × σ x ≡ x) → σ (σ x) ≡ x
        go (inj₁ (x≡a , e))            = trans (cong σ e) (trans (PC.transpose[i,j,j]≡i a i) (sym x≡a))
        go (inj₂ (inj₁ (x≡i , e)))     = trans (cong σ e) (trans (PC.transpose[i,j,i]≡j a i) (sym x≡i))
        go (inj₂ (inj₂ (_ , _ , e)))   = trans (cong σ e) e

      σ-injective : ∀ {x y} → σ x ≡ σ y → x ≡ y
      σ-injective {x} {y} e = trans (sym (σ-involutive x)) (trans (cong σ e) (σ-involutive y))

      σ-fixes : σ m ≡ m
      σ-fixes = Swap.T-other {n} {n} a i (λ e → FinP.<⇒≢ (FinP.<-trans a<i i<m) (sym e)) (λ e → FinP.<⇒≢ i<m (sym e))

      σ-below : ∀ j → j Fin.< m → σ j Fin.< m
      σ-below j j<m = go (Swap.T-case {n} {n} a i j)
        where
        go : (j ≡ a × σ j ≡ i) ⊎ (j ≡ i × σ j ≡ a) ⊎ (j ≢ a × j ≢ i × σ j ≡ j) → σ j Fin.< m
        go (inj₁ (_ , e))            = subst (Fin._< m) (sym e) i<m
        go (inj₂ (inj₁ (_ , e)))     = subst (Fin._< m) (sym e) (FinP.<-trans a<i i<m)
        go (inj₂ (inj₂ (_ , _ , e))) = subst (Fin._< m) (sym e) j<m

      -- Σ_{j < m} f (r ∘ (a i) ∘ (j m)) = Σ_{j < m} f (r ∘ (j m) ∘ (a i))
      reindex : ∀ {ℓ} (f : TM.Vector n ℓ) (r : Tabloid ℓ n) →
        Z.sum (λ j → when (j FinP.<? m) (proj₁ f (r ∘ σ ∘ PC.transpose j m))) ≡
        Z.sum (λ j → when (j FinP.<? m) (proj₁ f (r ∘ PC.transpose j m ∘ σ)))
      reindex f r = trans (Z.sum-cong-≗ term) (sym (Z.sum-permute {n} {n} after (Perm.transpose a i)))
        where
        after : Fin n → ℤ
        after j = when (j FinP.<? m) (proj₁ f (r ∘ PC.transpose j m ∘ σ))
        term : ∀ j → when (j FinP.<? m) (proj₁ f (r ∘ σ ∘ PC.transpose j m)) ≡ after (σ j)
        term j = trans
          (cong (when (j FinP.<? m)) (proj₂ f (λ x → cong r (conjugate σ σ-injective m σ-fixes j x))))
          (when-iff (j FinP.<? m) (σ j FinP.<? m) (σ-below j)
            (λ l → subst (Fin._< m) (σ-involutive j) (σ-below (σ j) l)) _)

------------------------------------------------------------------------
-- Linearity and commutation

module _ {n ℓ : ℕ} where
  private
    X : Fin n → TM.Vector n ℓ → TM.Vector n ℓ
    X = jucysMurphy (TM.tabloidModule n ℓ)

    -- (X_m f)(r)
    value : Fin n → (Tabloid ℓ n → ℤ) → Tabloid ℓ n → ℤ
    value m f r = Z.sum (λ j → when (j FinP.<? m) (f (r ∘ PC.transpose j m)))

    X-value : ∀ m f r → proj₁ (X m f) r ≡ value m (proj₁ f) r
    X-value = jucysMurphy-coordinate

    value-cong : ∀ m {f g : Tabloid ℓ n → ℤ} → (∀ r → f r ≡ g r) → ∀ r → value m f r ≡ value m g r
    value-cong m e r = Z.sum-cong-≗ (λ j → cong (when (j FinP.<? m)) (e (r ∘ PC.transpose j m)))

  open import Algebra.Bundles using (AbelianGroup)
  open AbelianGroup (TM.group n ℓ) using (_≈_) renaming (_∙_ to _⊕_)
  open import Arithmetic.ZActionModule using (module ZAction)
  open ZAction (TM.scalars n ℓ) using (_·_)

  jucysMurphy-cong : ∀ m {f g} → f ≈ g → X m f ≈ X m g
  jucysMurphy-cong m {f} {g} e r =
    trans (X-value m f r) (trans (value-cong m e r) (sym (X-value m g r)))

  jucysMurphy-⊕ : ∀ m f g → X m (f ⊕ g) ≈ (X m f ⊕ X m g)
  jucysMurphy-⊕ m f g r = trans (X-value m (f ⊕ g) r)
    (trans (Z.sum-cong-≗ (λ j → when-+ (j FinP.<? m) (at f j) (at g j)))
      (trans (Z.∑-distrib-+ (λ j → when (j FinP.<? m) (at f j)) (λ j → when (j FinP.<? m) (at g j)))
        (sym (cong₂ ℤ._+_ (X-value m f r) (X-value m g r)))))
    where
    at : TM.Vector n ℓ → Fin n → ℤ
    at h j = proj₁ h (r ∘ PC.transpose j m)

  jucysMurphy-∙ : ∀ m c f → X m (c · f) ≈ (c · X m f)
  jucysMurphy-∙ m c f r = trans (X-value m (c · f) r)
    (trans (Z.sum-cong-≗ (λ j → when-* (j FinP.<? m) c (at j)))
      (trans (sym (ZS.*-distribˡ-sum c (λ j → when (j FinP.<? m) (at j))))
        (cong (c ℤ.*_) (sym (X-value m f r)))))
    where
    at : Fin n → ℤ
    at j = proj₁ f (r ∘ PC.transpose j m)

  private
    commute-< : ∀ i m → i Fin.< m → ∀ f → X i (X m f) ≈ X m (X i f)
    commute-< i m i<m f r = trans (twice i m)
      (trans (Z.sum-cong-≗ (λ a → when-value (a FinP.<? i) (λ a<i → reindex a i m a<i i<m f r)))
        (trans (Z.sum-cong-≗ (λ a → trans (when-sum (a FinP.<? i) (λ j → when (j FinP.<? m) (F a j)))
            (Z.sum-cong-≗ (λ j → when-swap (a FinP.<? i) (j FinP.<? m) (F a j)))))
          (trans (Z.∑-comm (λ a j → when (j FinP.<? m) (when (a FinP.<? i) (F a j))))
            (trans (Z.sum-cong-≗ (λ j → sym (when-sum (j FinP.<? m) (λ a → when (a FinP.<? i) (F a j)))))
              (sym (twice m i))))))
      where
      F : Fin n → Fin n → ℤ
      F a j = proj₁ f (r ∘ PC.transpose j m ∘ PC.transpose a i)
      twice : ∀ p q → proj₁ (X p (X q f)) r ≡ value p (value q (proj₁ f)) r
      twice p q = trans (X-value p (X q f) r) (value-cong p (X-value q f) r)

  jucysMurphy-commute : ∀ i m f → X i (X m f) ≈ X m (X i f)
  jucysMurphy-commute i m f = go (FinP.<-cmp i m)
    where
    go : Tri (i Fin.< m) (i ≡ m) (m Fin.< i) → X i (X m f) ≈ X m (X i f)
    go (tri< lt _ _)   = commute-< i m lt f
    go (tri≈ _ refl _) = λ r → refl
    go (tri> _ _ gt)   = λ r → sym (commute-< m i gt f r)
