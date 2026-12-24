{-# OPTIONS --safe --without-K #-}
-- Enumeration of the elements of `Fin b` selected by a Boolean predicate, and the complement of an injective image.
--
-- `cnt p` counts the elements x with p x = true and `enum p : Fin (cnt p) → Fin b` lists them (injectively, onto).
-- For an injection ι : Fin r → Fin b the predicate "x is in the image of ι" has exactly r solutions,
-- hence its negation has b - r (`cnt-complement`): the complement of an image is enumerated by `enum (not ∘ inImg ι)`.
-- Both counts are by induction on b: the pigeonhole step is `Data.Fin.Properties.injective⇒≤` in both directions.
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FP
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; sym; trans)
module Algebra.FinComplement where

cntB : Bool → ℕ → ℕ
cntB true c = suc c
cntB false c = c

cnt : ∀ {b} → (Fin b → Bool) → ℕ
cnt {zero} p = 0
cnt {suc b} p = cntB (p Fin.zero) (cnt (λ x → p (Fin.suc x)))

enumS : ∀ t {b c} → (Fin c → Fin b) → Fin (cntB t c) → Fin (suc b)
enumS true e Fin.zero = Fin.zero
enumS true e (Fin.suc k) = Fin.suc (e k)
enumS false e k = Fin.suc (e k)

enum : ∀ {b} (p : Fin b → Bool) → Fin (cnt p) → Fin b
enum {zero} p ()
enum {suc b} p = enumS (p Fin.zero) (enum (λ x → p (Fin.suc x)))

private
  suc≢zero : ∀ {n} {x : Fin n} → Fin.suc x ≡ Fin.zero → ∀ {A : Set} → A
  suc≢zero ()

  enumS-p : ∀ t {b c} (e : Fin c → Fin b) (p : Fin (suc b) → Bool) → p Fin.zero ≡ t →
    (∀ k → p (Fin.suc (e k)) ≡ true) → ∀ k → p (enumS t e k) ≡ true
  enumS-p true e p z h Fin.zero = z
  enumS-p true e p z h (Fin.suc k) = h k
  enumS-p false e p z h k = h k

  enumS-inj : ∀ t {b c} (e : Fin c → Fin b) → (∀ {k l} → e k ≡ e l → k ≡ l) →
    ∀ {k l} → enumS t e k ≡ enumS t e l → k ≡ l
  enumS-inj true e inj {Fin.zero} {Fin.zero} _ = refl
  enumS-inj true e inj {Fin.zero} {Fin.suc l} ()
  enumS-inj true e inj {Fin.suc k} {Fin.zero} ()
  enumS-inj true e inj {Fin.suc k} {Fin.suc l} q = cong Fin.suc (inj (FP.suc-injective q))
  enumS-inj false e inj q = inj (FP.suc-injective q)

  enumS-surj : ∀ t {b c} (e : Fin c → Fin b) (p : Fin (suc b) → Bool) → p Fin.zero ≡ t →
    (∀ y → p (Fin.suc y) ≡ true → ∃ λ k → e k ≡ y) →
    ∀ x → p x ≡ true → ∃ λ k → enumS t e k ≡ x
  enumS-surj true e p z h Fin.zero _ = Fin.zero , refl
  enumS-surj false e p z h Fin.zero q with trans (sym q) z
  ... | ()
  enumS-surj true e p z h (Fin.suc y) q with h y q
  ... | k , eq = Fin.suc k , cong Fin.suc eq
  enumS-surj false e p z h (Fin.suc y) q with h y q
  ... | k , eq = k , cong Fin.suc eq

enum-p : ∀ {b} (p : Fin b → Bool) k → p (enum p k) ≡ true
enum-p {zero} p ()
enum-p {suc b} p = enumS-p (p Fin.zero) (enum (λ x → p (Fin.suc x))) p refl (λ k → enum-p (λ x → p (Fin.suc x)) k)

enum-inj : ∀ {b} (p : Fin b → Bool) {k l} → enum p k ≡ enum p l → k ≡ l
enum-inj {zero} p {()}
enum-inj {suc b} p = enumS-inj (p Fin.zero) (enum (λ x → p (Fin.suc x))) (enum-inj (λ x → p (Fin.suc x)))

enum-surj : ∀ {b} (p : Fin b → Bool) x → p x ≡ true → ∃ λ k → enum p k ≡ x
enum-surj {zero} p ()
enum-surj {suc b} p = enumS-surj (p Fin.zero) (enum (λ x → p (Fin.suc x))) p refl (λ y → enum-surj (λ x → p (Fin.suc x)) y)

private
  cnt-split-B : ∀ t {b c d} → c + d ≡ b → cntB t c + cntB (not t) d ≡ suc b
  cnt-split-B true q = cong suc q
  cnt-split-B false q = trans (NP.+-suc _ _) (cong suc q)

cnt-split : ∀ {b} (p : Fin b → Bool) → cnt p + cnt (λ x → not (p x)) ≡ b
cnt-split {zero} p = refl
cnt-split {suc b} p = cnt-split-B (p Fin.zero) (cnt-split (λ x → p (Fin.suc x)))

-- the image of an injection
module _ {r b} (ι : Fin r → Fin b) (ι-inj : ∀ {a a′} → ι a ≡ ι a′ → a ≡ a′) where

  inImg : Fin b → Bool
  inImg x = does (FP.any? (λ a → ι a FP.≟ x))

  private
    from-dec : ∀ {P : Set} (d : Dec P) → does d ≡ true → P
    from-dec (yes p) _ = p
    from-dec (no _) ()

    to-dec : ∀ {P : Set} (d : Dec P) → P → does d ≡ true
    to-dec (yes _) _ = refl
    to-dec (no ¬p) p = ⊥-elim (¬p p)

  inImg⇒ : ∀ {x} → inImg x ≡ true → ∃ λ a → ι a ≡ x
  inImg⇒ {x} = from-dec (FP.any? (λ a → ι a FP.≟ x))

  ⇒inImg : ∀ a → inImg (ι a) ≡ true
  ⇒inImg a = to-dec (FP.any? (λ a′ → ι a′ FP.≟ ι a)) (a , refl)

  cnt-image : cnt inImg ≡ r
  cnt-image = NP.≤-antisym ≤r r≤
    where
    g : Fin r → Fin (cnt inImg)
    g a = proj₁ (enum-surj inImg (ι a) (⇒inImg a))
    g-ι : ∀ a → enum inImg (g a) ≡ ι a
    g-ι a = proj₂ (enum-surj inImg (ι a) (⇒inImg a))
    h : Fin (cnt inImg) → Fin r
    h k = proj₁ (inImg⇒ (enum-p inImg k))
    h-ι : ∀ k → ι (h k) ≡ enum inImg k
    h-ι k = proj₂ (inImg⇒ (enum-p inImg k))
    r≤ : r ℕ.≤ cnt inImg
    r≤ = FP.injective⇒≤ {f = g} (λ {a} {a′} q → ι-inj (trans (sym (g-ι a)) (trans (cong (enum inImg) q) (g-ι a′))))
    ≤r : cnt inImg ℕ.≤ r
    ≤r = FP.injective⇒≤ {f = h} (λ {k} {l} q → enum-inj inImg (trans (sym (h-ι k)) (trans (cong ι q) (h-ι l))))

  cnt-complement : cnt (λ x → not (inImg x)) + r ≡ b
  cnt-complement = trans (cong (cnt (λ x → not (inImg x)) +_) (sym cnt-image))
    (trans (NP.+-comm (cnt (λ x → not (inImg x))) (cnt inImg)) (cnt-split inImg))
