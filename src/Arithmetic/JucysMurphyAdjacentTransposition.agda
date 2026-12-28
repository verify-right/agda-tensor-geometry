{-# OPTIONS --safe --without-K #-}

-- The relations between the Jucys-Murphy elements and an adjacent transposition on tabloids.
--
-- Let y = x + 1 be entries, σ = (x y), and X_m = Σ_{j < m} (j m) (sum over entries j).  On rational
-- functions of tabloids, with (σ f)(r) = f (r ∘ (x y)):
--   * `adjacent-raise`:   X_y (σ f) = f + σ (X_x f);
--   * `adjacent-lower`:   X_x (σ f) + f = σ (X_y f);
--   * `adjacent-commute`: X_m (σ f) = σ (X_m f) for m ≠ x, y.
-- On the integral tabloid module `jucysMurphy-adjacent` is the identity σ X_x σ + σ = X_y, and
-- `jucysMurphy-adjacent-commute` the commutation.
--
-- Proof.  σ (j m) = (σj σm) σ.  For j < x this gives σ (j x) = (j y) σ, and the term j = x of X_y σ is
-- σσ = 1.  For m ≠ x, y the map j ↦ σj permutes the entries below m.
--
-- The functions f are required to take equal values on pointwise equal tabloids, which replaces
-- function extensionality.
--
-- References: A. Okounkov, A. Vershik, A new approach to representation theory of symmetric groups,
-- Selecta Math. 2 (1996), 581-605, §4 (the relation s_i X_i s_i + s_i = X_{i+1});
-- G. E. Murphy, J. Algebra 69 (1981), 287-297.

module Arithmetic.JucysMurphyAdjacentTransposition where

import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as Fin
import Data.Fin.Permutation as Perm
import Data.Fin.Permutation.Components as PC
import Data.Fin.Properties as FinP
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.Nat.Base using (ℕ; suc; s≤s⁻¹) renaming (_<_ to _<ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_; Dec; yes; no)

open import Algebra.FinSumSupport QP.+-0-monoid using (sum-single)
open import Arithmetic.IntegerRational using (ι; +-homo; injective)
open import Arithmetic.JucysMurphyTabloid using (jucysMurphy)
open import Arithmetic.SeminormalVector using (rationalJucysMurphy; rationalJucysMurphy-ι; rationalJucysMurphy-cong)
open import Arithmetic.SignedPermutationAction using (transposition)
open import Arithmetic.SignedRepresentation using (module Representation)
open import Arithmetic.TabloidDominance using (Tabloid)
open import Arithmetic.TabloidDominanceGeneral using (module Swap)
import Arithmetic.TabloidModule as TM

private
  module Q = Sum QP.+-0-commutativeMonoid

  guard : ∀ {A : Set} → Dec A → ℚ → ℚ
  guard (yes _) x = x
  guard (no _)  x = 0ℚ

  guard-yes : ∀ {A : Set} (d : Dec A) → A → ∀ x → guard d x ≡ x
  guard-yes (yes _) _ x = refl
  guard-yes (no ¬a) a x = ⊥-elim (¬a a)

  guard-no : ∀ {A : Set} (d : Dec A) → ¬ A → ∀ x → guard d x ≡ 0ℚ
  guard-no (yes a) ¬a x = ⊥-elim (¬a a)
  guard-no (no _)  _  x = refl

  guard-iff : ∀ {A B : Set} (d : Dec A) (e : Dec B) → (A → B) → (B → A) → ∀ x → guard d x ≡ guard e x
  guard-iff (yes a) e f g x = sym (guard-yes e (f a) x)
  guard-iff (no ¬a) e f g x = sym (guard-no e (¬a ∘ g) x)

  -- the terms of a sum
  terms : ∀ {k} {f : Fin k → ℚ} (x : ℚ) → x ≡ Q.sum f → Fin k → ℚ
  terms {f = f} _ _ = f

-- σ (j m) = (σj σm) σ for injective σ
conjugate-transpose : ∀ {n} (σ : Fin n → Fin n) → (∀ {x y} → σ x ≡ σ y → x ≡ y) → ∀ j m z →
  σ (PC.transpose j m z) ≡ PC.transpose (σ j) (σ m) (σ z)
conjugate-transpose {n} σ inj j m z = go (Swap.T-case {n} {n} j m z)
  where
  go : (z ≡ j × PC.transpose j m z ≡ m) ⊎ (z ≡ m × PC.transpose j m z ≡ j) ⊎
       (z ≢ j × z ≢ m × PC.transpose j m z ≡ z) → σ (PC.transpose j m z) ≡ PC.transpose (σ j) (σ m) (σ z)
  go (inj₁ (p , e)) = trans (cong σ e)
    (sym (trans (cong (PC.transpose (σ j) (σ m) ∘ σ) p) (PC.transpose[i,j,i]≡j (σ j) (σ m))))
  go (inj₂ (inj₁ (p , e))) = trans (cong σ e)
    (sym (trans (cong (PC.transpose (σ j) (σ m) ∘ σ) p) (PC.transpose[i,j,j]≡i (σ j) (σ m))))
  go (inj₂ (inj₂ (nj , nm , e))) = trans (cong σ e)
    (sym (Swap.T-other {n} {n} (σ j) (σ m) (nj ∘ inj) (nm ∘ inj)))

module _ {ℓ n : ℕ} where

  -- equal values on pointwise equal tabloids
  Extensional : (Tabloid ℓ n → ℚ) → Set
  Extensional f = ∀ {r s} → (∀ x → r x ≡ s x) → f r ≡ f s

  private
    X : Fin n → (Tabloid ℓ n → ℚ) → Tabloid ℓ n → ℚ
    X = rationalJucysMurphy

    expand : ∀ m (f : Tabloid ℓ n → ℚ) r →
      X m f r ≡ Q.sum (λ j → guard (j FinP.<? m) (f (r ∘ PC.transpose j m)))
    expand m f r = Q.sum-cong-≗ term
      where
      term : ∀ j → terms (X m f r) refl j ≡ guard (j FinP.<? m) (f (r ∘ PC.transpose j m))
      term j with j FinP.<? m
      ... | yes _ = refl
      ... | no _  = refl

  jucysMurphy-extensional : ∀ m {f} → Extensional f → Extensional (X m f)
  jucysMurphy-extensional m {f} ext {r} {s} e = trans (expand m f r)
    (trans (Q.sum-cong-≗ (λ j → cong (guard (j FinP.<? m)) (ext (λ x → e (PC.transpose j m x)))))
      (sym (expand m f s)))

  module _ {x y : Fin n} (xy : toℕ y ≡ suc (toℕ x)) where
    private
      σ : Fin n → Fin n
      σ = PC.transpose x y

      σσ : ∀ z → σ (σ z) ≡ z
      σσ = Swap.T-invol {n} {n} x y

      σ-injective : ∀ {a b} → σ a ≡ σ b → a ≡ b
      σ-injective = Swap.T-inj {n} {n} x y

      x<y : x Fin.< y
      x<y = subst (toℕ x <ℕ_) (sym xy) (ℕP.n<1+n (toℕ x))

    -- X_y σ = 1 + σ X_x
    adjacent-raise : ∀ {f} → Extensional f → ∀ r →
      rationalJucysMurphy y (λ s → f (s ∘ PC.transpose x y)) r ≡
      f r ℚ.+ rationalJucysMurphy x f (r ∘ PC.transpose x y)
    adjacent-raise {f} ext r = trans (expand y (λ s → f (s ∘ σ)) r)
      (trans (Q.sum-cong-≗ (λ j → term j (FinP.<-cmp j x)))
        (trans (Q.∑-distrib-+ at-x below)
          (cong₂ ℚ._+_
            (trans (sum-single at-x x (λ j ne → guard-no (j FinP.≟ x) ne (f r))) (guard-yes (x FinP.≟ x) refl (f r)))
            (sym (expand x f (r ∘ σ))))))
      where
      at-x below : Fin n → ℚ
      at-x j  = guard (j FinP.≟ x) (f r)
      below j = guard (j FinP.<? x) (f (r ∘ σ ∘ PC.transpose j x))

      term : ∀ j → Tri (j Fin.< x) (j ≡ x) (x Fin.< j) →
        guard (j FinP.<? y) (f (r ∘ PC.transpose j y ∘ σ)) ≡ at-x j ℚ.+ below j
      term j (tri< lt ne _) = trans (guard-yes (j FinP.<? y) (FinP.<-trans lt x<y) _)
        (trans (ext (λ z → cong r (sym (conjugated z))))
          (sym (trans (cong₂ ℚ._+_ (guard-no (j FinP.≟ x) ne (f r)) (guard-yes (j FinP.<? x) lt _))
            (QP.+-identityˡ _))))
        where
        σj : σ j ≡ j
        σj = Swap.T-other {n} {n} x y ne (FinP.<⇒≢ (FinP.<-trans lt x<y))
        conjugated : ∀ z → σ (PC.transpose j x z) ≡ PC.transpose j y (σ z)
        conjugated z = trans (conjugate-transpose σ σ-injective j x z)
          (cong₂ (λ a b → PC.transpose a b (σ z)) σj (PC.transpose[i,j,i]≡j x y))
      term j (tri≈ nlt e _) = trans (guard-yes (j FinP.<? y) (subst (Fin._< y) (sym e) x<y) _)
        (trans (ext (λ z → cong r (trans (cong (λ a → PC.transpose a y (σ z)) e) (σσ z))))
          (sym (trans (cong₂ ℚ._+_ (guard-yes (j FinP.≟ x) e (f r)) (guard-no (j FinP.<? x) nlt _))
            (QP.+-identityʳ _))))
      term j (tri> nlt ne gt) = trans
        (guard-no (j FinP.<? y) (λ j<y → ℕP.<⇒≱ gt (s≤s⁻¹ (subst (toℕ j <ℕ_) xy j<y))) _)
        (sym (cong₂ ℚ._+_ (guard-no (j FinP.≟ x) ne (f r)) (guard-no (j FinP.<? x) nlt _)))

    -- X_x σ + 1 = σ X_y
    adjacent-lower : ∀ {f} → Extensional f → ∀ r →
      f r ℚ.+ rationalJucysMurphy x (λ s → f (s ∘ PC.transpose x y)) r ≡
      rationalJucysMurphy y f (r ∘ PC.transpose x y)
    adjacent-lower {f} ext r = sym (trans
      (rationalJucysMurphy-cong y (λ s → ext (λ z → cong s (sym (σσ z)))) (r ∘ σ))
      (trans (adjacent-raise {λ s → f (s ∘ σ)} (λ e → ext (e ∘ σ)) (r ∘ σ))
        (cong₂ ℚ._+_ (ext (λ z → cong r (σσ z)))
          (jucysMurphy-extensional x {λ s → f (s ∘ σ)} (λ e → ext (e ∘ σ)) (λ z → cong r (σσ z))))))

    -- X_m σ = σ X_m for m ≠ x, y
    adjacent-commute : ∀ {f} → Extensional f → ∀ m → m ≢ x → m ≢ y → ∀ r →
      rationalJucysMurphy m (λ s → f (s ∘ PC.transpose x y)) r ≡
      rationalJucysMurphy m f (r ∘ PC.transpose x y)
    adjacent-commute {f} ext m m≢x m≢y r = trans (expand m (λ s → f (s ∘ σ)) r)
      (trans (Q.sum-permute {n} {n} before (Perm.transpose x y))
        (trans (Q.sum-cong-≗ term) (sym (expand m f (r ∘ σ)))))
      where
      before : Fin n → ℚ
      before j = guard (j FinP.<? m) (f (r ∘ PC.transpose j m ∘ σ))

      σm : σ m ≡ m
      σm = Swap.T-other {n} {n} x y m≢x m≢y

      x<m→y<m : x Fin.< m → y Fin.< m
      x<m→y<m lt = FinP.≤∧≢⇒< (subst (_≤ℕ toℕ m) (sym xy) lt) (m≢y ∘ sym)

      σ-below : ∀ j → j Fin.< m → σ j Fin.< m
      σ-below j j<m = go (Swap.T-case {n} {n} x y j)
        where
        go : (j ≡ x × σ j ≡ y) ⊎ (j ≡ y × σ j ≡ x) ⊎ (j ≢ x × j ≢ y × σ j ≡ j) → σ j Fin.< m
        go (inj₁ (p , e))            = subst (Fin._< m) (sym e) (x<m→y<m (subst (Fin._< m) p j<m))
        go (inj₂ (inj₁ (p , e)))     = subst (Fin._< m) (sym e) (FinP.<-trans x<y (subst (Fin._< m) p j<m))
        go (inj₂ (inj₂ (_ , _ , e))) = subst (Fin._< m) (sym e) j<m

      term : ∀ j → before (σ j) ≡ guard (j FinP.<? m) (f (r ∘ σ ∘ PC.transpose j m))
      term j = trans
        (cong (guard (σ j FinP.<? m)) (ext (λ z → cong r (sym (conjugated z)))))
        (guard-iff (σ j FinP.<? m) (j FinP.<? m) (λ l → subst (Fin._< m) (σσ j) (σ-below (σ j) l)) (σ-below j) _)
        where
        conjugated : ∀ z → σ (PC.transpose j m z) ≡ PC.transpose (σ j) m (σ z)
        conjugated z = trans (conjugate-transpose σ σ-injective j m z)
          (cong (λ b → PC.transpose (σ j) b (σ z)) σm)

------------------------------------------------------------------------
-- The integral tabloid module

module _ {ℓ n : ℕ} {x y : Fin n} (xy : toℕ y ≡ suc (toℕ x)) (x≢y : x ≢ y) where
  open Representation (TM.tabloidModule n ℓ) using (_·_)

  private
    s = transposition x y x≢y
    X = jucysMurphy (TM.tabloidModule n ℓ)

    ιf-extensional : ∀ (f : TM.Vector n ℓ) → Extensional (ι ∘ proj₁ f)
    ιf-extensional f e = cong ι (proj₂ f e)

  -- σ X_x σ + σ = X_y
  jucysMurphy-adjacent : ∀ (f : TM.Vector n ℓ) r →
    proj₁ (s · X x (s · f)) r ℤ.+ proj₁ (s · f) r ≡ proj₁ (X y f) r
  jucysMurphy-adjacent f r = injective (trans (+-homo (proj₁ (s · X x (s · f)) r) (proj₁ (s · f) r))
    (trans (QP.+-comm (ι (proj₁ (s · X x (s · f)) r)) (ι (proj₁ (s · f) r)))
      (trans (cong (λ z → ι (proj₁ (s · f) r) ℚ.+ z) (rationalJucysMurphy-ι x (s · f) (r ∘ PC.transpose x y)))
        (trans (adjacent-lower xy (ιf-extensional f) (r ∘ PC.transpose x y))
          (trans (jucysMurphy-extensional y (ιf-extensional f) (λ z → cong r (Swap.T-invol {n} {n} x y z)))
            (sym (rationalJucysMurphy-ι y f r)))))))

  -- σ X_m = X_m σ for m ≠ x, y
  jucysMurphy-adjacent-commute : ∀ m → m ≢ x → m ≢ y → ∀ (f : TM.Vector n ℓ) r →
    proj₁ (X m (s · f)) r ≡ proj₁ (s · X m f) r
  jucysMurphy-adjacent-commute m m≢x m≢y f r = injective (trans (rationalJucysMurphy-ι m (s · f) r)
    (trans (adjacent-commute xy (ιf-extensional f) m m≢x m≢y r)
      (sym (rationalJucysMurphy-ι m f (r ∘ PC.transpose x y)))))
