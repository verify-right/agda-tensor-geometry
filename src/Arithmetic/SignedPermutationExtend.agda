{-# OPTIONS --safe --without-K #-}

-- Extension of signed permutations of Fin m to Fin n by the identity off an embedding.
--
-- An embedding ι : Fin m ↪ Fin n with decidable image (a partial left inverse `pre`) lets a
-- bijection ρ of Fin m act on Fin n by ι a ↦ ι (ρ a) and x ↦ x for x outside the image.
-- `extend` is a homomorphism for ∘ₚ up to `_≈ₛ_` (`extend-∘`), preserves `_≈ₛ_`, keeps the
-- sign, and sends a transposition (a b) to the transposition (ι a  ι b) (`extend-transposition`).
-- Hence the permutations of Fin n fixing the complement of the image of ι are the
-- extensions of the permutations of Fin m.
-- Reference: James, LNM 682, §7 (the Young subgroup S_X ≤ S_n of a subset X).

module Arithmetic.SignedPermutationExtend where

open import Data.Fin.Base using (Fin)
import Data.Fin.Permutation as FP
import Data.Fin.Permutation.Components as PC
open import Data.Fin.Properties using (_≟_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Base using (ℕ)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Bundles using (Inverse; mk↔ₛ′)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality
open import Arithmetic.SignedPermutationAction using (SPerm; _∘ₚ_; transposition)
open SPerm
open import Arithmetic.SignedPermutationList using (_≈ₛ_; mk≈)

record Emb (m n : ℕ) : Set where
  field
    ι      : Fin m → Fin n
    pre    : Fin n → Maybe (Fin m)
    pre-ι  : ∀ a → pre (ι a) ≡ just a
    ι-pre  : ∀ {x a} → pre x ≡ just a → ι a ≡ x

module _ {m n} (E : Emb m n) where
  open Emb E

  ι-inj : ∀ {a b} → ι a ≡ ι b → a ≡ b
  ι-inj {a} {b} e = just-injective (trans (sym (pre-ι a)) (trans (cong pre e) (pre-ι b)))

  private
    step : (Fin m → Fin m) → Fin n → Maybe (Fin m) → Fin n
    step f x = maybe (λ a → ι (f a)) x

  ext : (Fin m → Fin m) → Fin n → Fin n
  ext f x = step f x (pre x)

  ext-just : ∀ f {x a} → pre x ≡ just a → ext f x ≡ ι (f a)
  ext-just f {x} e = cong (step f x) e

  ext-nothing : ∀ f {x} → pre x ≡ nothing → ext f x ≡ x
  ext-nothing f {x} e = cong (step f x) e

  ext-ι : ∀ f a → ext f (ι a) ≡ ι (f a)
  ext-ι f a = ext-just f (pre-ι a)

  ext-cong : ∀ {f g} → (∀ a → f a ≡ g a) → ∀ x → ext f x ≡ ext g x
  ext-cong {f} {g} e x = go (pre x) refl
    where
    go : ∀ p → pre x ≡ p → ext f x ≡ ext g x
    go (just a) q = trans (ext-just f q) (trans (cong ι (e a)) (sym (ext-just g q)))
    go nothing  q = trans (ext-nothing f q) (sym (ext-nothing g q))

  ext-∘ : ∀ f g x → ext (λ a → f (g a)) x ≡ ext f (ext g x)
  ext-∘ f g x = go (pre x) refl
    where
    go : ∀ p → pre x ≡ p → ext (λ a → f (g a)) x ≡ ext f (ext g x)
    go (just a) q = trans (ext-just (λ a → f (g a)) q)
                          (sym (trans (cong (ext f) (ext-just g q)) (ext-ι f (g a))))
    go nothing  q = trans (ext-nothing (λ a → f (g a)) q)
                          (sym (trans (cong (ext f) (ext-nothing g q)) (ext-nothing f q)))

  ext-inv : ∀ {f g} → (∀ a → f (g a) ≡ a) → ∀ x → ext f (ext g x) ≡ x
  ext-inv {f} {g} e x = go (pre x) refl
    where
    go : ∀ p → pre x ≡ p → ext f (ext g x) ≡ x
    go (just a) q = trans (cong (ext f) (ext-just g q))
                      (trans (ext-ι f (g a)) (trans (cong ι (e a)) (ι-pre q)))
    go nothing  q = trans (cong (ext f) (ext-nothing g q)) (ext-nothing f q)

  extend : SPerm (Fin m) → SPerm (Fin n)
  π    (extend p) = mk↔ₛ′ (ext (Inverse.to (π p))) (ext (Inverse.from (π p)))
                     (ext-inv (Inverse.strictlyInverseˡ (π p)))
                     (ext-inv (Inverse.strictlyInverseʳ (π p)))
  sign (extend p) = sign p

  extend-cong : ∀ {p q} → p ≈ₛ q → extend p ≈ₛ extend q
  extend-cong e = mk≈ (ext-cong (_≈ₛ_.fun≈ e)) (_≈ₛ_.sign≈ e)

  extend-∘ : ∀ p q → extend (p ∘ₚ q) ≈ₛ (extend p ∘ₚ extend q)
  extend-∘ p q = mk≈ (ext-∘ (Inverse.to (π p)) (Inverse.to (π q))) refl

  -- off the two swapped points a transposition is the identity
  transpose-other : ∀ {k} (i j x : Fin k) → ¬ x ≡ i → ¬ x ≡ j → PC.transpose i j x ≡ x
  transpose-other i j x xi xj with x ≟ i
  ... | yes e = ⊥-elim (xi e)
  ... | no _ with x ≟ j
  ...   | yes e = ⊥-elim (xj e)
  ...   | no _ = refl

  transpose-ι : ∀ a b c → PC.transpose (ι a) (ι b) (ι c) ≡ ι (PC.transpose a b c)
  transpose-ι a b c = go (c ≟ a) (c ≟ b)
    where
    go : Dec (c ≡ a) → Dec (c ≡ b) →
         PC.transpose (ι a) (ι b) (ι c) ≡ ι (PC.transpose a b c)
    go (yes ca) _ = trans (cong (PC.transpose (ι a) (ι b) ∘ ι) ca)
                      (trans (PC.transpose[i,j,i]≡j (ι a) (ι b))
                        (cong ι (sym (trans (cong (PC.transpose a b) ca) (PC.transpose[i,j,i]≡j a b)))))
    go (no ca) (yes cb) = trans (cong (PC.transpose (ι a) (ι b) ∘ ι) cb)
                      (trans (PC.transpose[i,j,j]≡i (ι a) (ι b))
                        (cong ι (sym (trans (cong (PC.transpose a b) cb) (PC.transpose[i,j,j]≡i a b)))))
    go (no ca) (no cb) = trans (transpose-other (ι a) (ι b) (ι c) (λ e → ca (ι-inj e)) (λ e → cb (ι-inj e)))
                               (cong ι (sym (transpose-other a b c ca cb)))

  extend-transposition : ∀ a b (ne : ¬ a ≡ b) → extend (transposition a b ne) ≈ₛ transposition (ι a) (ι b) (λ e → ne (ι-inj e))
  extend-transposition a b ne = mk≈ pt refl
    where
    pt : ∀ x → ext (PC.transpose a b) x ≡ PC.transpose (ι a) (ι b) x
    pt x = go (pre x) refl
      where
      go : ∀ p → pre x ≡ p → ext (PC.transpose a b) x ≡ PC.transpose (ι a) (ι b) x
      go (just c) q = trans (ext-just (PC.transpose a b) q)
                        (trans (sym (transpose-ι a b c)) (cong (PC.transpose (ι a) (ι b)) (ι-pre q)))
      go nothing  q = trans (ext-nothing (PC.transpose a b) q)
                        (sym (transpose-other (ι a) (ι b) x
                               (λ e → nothing≢just (trans (sym q) (cong pre e)) (pre-ι a))
                               (λ e → nothing≢just (trans (sym q) (cong pre e)) (pre-ι b))))
        where
        nothing≢just : ∀ {A : Set} {y : A} {p : Maybe A} → nothing ≡ p → p ≡ just y → ⊥
        nothing≢just refl ()
