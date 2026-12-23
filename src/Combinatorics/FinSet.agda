{-# OPTIONS --safe --without-K #-}
-- Subsets of `Fin n` as Boolean masks, with the counting lemmas used for matroids.
--
-- `add S z`, `rem S y` and `swap S y z = add (rem S y) z` change one or two points.
-- All laws are pointwise, so no function extensionality is needed.
module Combinatorics.FinSet where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; <-irrefl; m≤n⇒m≤1+n; +-suc; <-≤-trans; ≤-<-trans; ≤-antisym; n<1+n; ≤-total)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Combinatorics.FinCount public using (cnt; cnt-cong; cnt-clear; clear; clear-self; clear-other; cnt-≤; ind)

Mask : ℕ → Set
Mask n = Fin n → Bool

infix 4 _⊆_
_⊆_ : ∀ {n} → Mask n → Mask n → Set
A ⊆ B = ∀ x → A x ≡ true → B x ≡ true

⊆-refl : ∀ {n} {A : Mask n} → A ⊆ A
⊆-refl x p = p

⊆-trans : ∀ {n} {A B C : Mask n} → A ⊆ B → B ⊆ C → A ⊆ C
⊆-trans f g x p = g x (f x p)

-- Pointwise equal masks.
infix 4 _≈_
_≈_ : ∀ {n} → Mask n → Mask n → Set
A ≈ B = ∀ x → A x ≡ B x

≈⇒⊆ : ∀ {n} {A B : Mask n} → A ≈ B → A ⊆ B
≈⇒⊆ e x p = trans (sym (e x)) p

≈-sym : ∀ {n} {A B : Mask n} → A ≈ B → B ≈ A
≈-sym e x = sym (e x)

≈-trans : ∀ {n} {A B C : Mask n} → A ≈ B → B ≈ C → A ≈ C
≈-trans e f x = trans (e x) (f x)

------------------------------------------------------------------------
-- Single point updates

upd : ∀ {n} → Mask n → Fin n → Bool → Mask n
upd S z b x = if does (x ≟ z) then b else S x
  where open import Relation.Nullary.Decidable using (does)

upd-self : ∀ {n} (S : Mask n) z b → upd S z b z ≡ b
upd-self S z b with z ≟ z
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

upd-other : ∀ {n} (S : Mask n) z b {x} → ¬ (x ≡ z) → upd S z b x ≡ S x
upd-other S z b {x} ne with x ≟ z
... | yes e = ⊥-elim (ne e)
... | no _ = refl

add rem : ∀ {n} → Mask n → Fin n → Mask n
add S z = upd S z true
rem S y = upd S y false

swap : ∀ {n} → Mask n → Fin n → Fin n → Mask n
swap S y z = add (rem S y) z

add-self : ∀ {n} (S : Mask n) z → add S z z ≡ true
add-self S z = upd-self S z true

rem-self : ∀ {n} (S : Mask n) y → rem S y y ≡ false
rem-self S y = upd-self S y false

add-other : ∀ {n} (S : Mask n) z {x} → ¬ (x ≡ z) → add S z x ≡ S x
add-other S z = upd-other S z true

rem-other : ∀ {n} (S : Mask n) y {x} → ¬ (x ≡ y) → rem S y x ≡ S x
rem-other S y = upd-other S y false

swap-self : ∀ {n} (S : Mask n) y z → swap S y z z ≡ true
swap-self S y z = add-self (rem S y) z

swap-other : ∀ {n} (S : Mask n) y z {x} → ¬ (x ≡ z) → swap S y z x ≡ rem S y x
swap-other S y z ne = add-other (rem S y) z ne

-- Membership in a swapped set, as an equation.
swap-y : ∀ {n} (S : Mask n) y z → ¬ (y ≡ z) → swap S y z y ≡ false
swap-y S y z ne = trans (swap-other S y z ne) (rem-self S y)

false≢true : false ≡ true → ⊥
false≢true ()

eq? : ∀ {n} (x z : Fin n) → (x ≡ z) ⊎ ¬ (x ≡ z)
eq? x z with x ≟ z
... | yes e = inj₁ e
... | no ne = inj₂ ne

add-⊆ : ∀ {n} (S : Mask n) z → S ⊆ add S z
add-⊆ S z x p with eq? x z
... | inj₁ refl = add-self S x
... | inj₂ ne = trans (add-other S z ne) p

rem-⊆ : ∀ {n} (S : Mask n) y → rem S y ⊆ S
rem-⊆ S y x p with eq? x y
... | inj₁ refl = ⊥-elim (false≢true (trans (sym (rem-self S x)) p))
... | inj₂ ne = trans (sym (rem-other S y ne)) p

add-mono : ∀ {n} {A B : Mask n} z → A ⊆ B → add A z ⊆ add B z
add-mono {A = A} {B} z h x p with eq? x z
... | inj₁ refl = add-self B x
... | inj₂ ne = trans (add-other B z ne) (h x (trans (sym (add-other A z ne)) p))

rem-mono : ∀ {n} {A B : Mask n} y → A ⊆ B → rem A y ⊆ rem B y
rem-mono {A = A} {B} y h x p with eq? x y
... | inj₁ refl = ⊥-elim (false≢true (trans (sym (rem-self A x)) p))
... | inj₂ ne = trans (rem-other B y ne) (h x (trans (sym (rem-other A y ne)) p))

------------------------------------------------------------------------
-- Counting

cnt-mono : ∀ {n} {A B : Mask n} → A ⊆ B → cnt A ≤ cnt B
cnt-mono {A = A} {B} h = cnt-≤ A B (λ x → x) h (λ x y _ _ e → e)

clear≈rem : ∀ {n} (S : Mask n) y → clear S y ≈ rem S y
clear≈rem S y x with eq? x y
... | inj₁ refl = trans (clear-self S x) (sym (rem-self S x))
... | inj₂ ne = trans (clear-other S y x (λ e → ne (sym e))) (sym (rem-other S y ne))

cnt-rem : ∀ {n} (S : Mask n) y → S y ≡ true → cnt S ≡ suc (cnt (rem S y))
cnt-rem S y e = trans (cnt-clear S y e) (cong suc (cnt-cong (clear≈rem S y)))

rem-add : ∀ {n} (S : Mask n) z → S z ≡ false → rem (add S z) z ≈ S
rem-add S z e x with eq? x z
... | inj₁ refl = trans (rem-self (add S x) x) (sym e)
... | inj₂ ne = trans (rem-other (add S z) z ne) (add-other S z ne)

cnt-add : ∀ {n} (S : Mask n) z → S z ≡ false → cnt (add S z) ≡ suc (cnt S)
cnt-add S z e = trans (cnt-rem (add S z) z (add-self S z)) (cong suc (cnt-cong (rem-add S z e)))

cnt-swap : ∀ {n} (S : Mask n) y z → S y ≡ true → S z ≡ false → cnt (swap S y z) ≡ cnt S
cnt-swap S y z ey ez with eq? y z
... | inj₁ refl = ⊥-elim (false≢true (trans (sym ez) ey))
... | inj₂ ne = trans (cnt-add (rem S y) z (trans (rem-other S y (λ e → ne (sym e))) ez))
                (sym (cnt-rem S y ey))

-- A point of B outside A makes the count strictly larger.
cnt-strict : ∀ {n} {A B : Mask n} → A ⊆ B → ∀ x → B x ≡ true → A x ≡ false → suc (cnt A) ≤ cnt B
cnt-strict {A = A} {B} h x bx ax =
  subst (λ k → suc (cnt A) ≤ k) (sym (cnt-rem B x bx)) (s≤s (cnt-mono h'))
  where
  h' : A ⊆ rem B x
  h' y p with eq? y x
  ... | inj₁ refl = ⊥-elim (false≢true (trans (sym ax) p))
  ... | inj₂ ne = trans (rem-other B x ne) (h y p)

-- A subset with at least as many points is everything.
cnt-eq⊆ : ∀ {n} {A B : Mask n} → A ⊆ B → cnt B ≤ cnt A → B ⊆ A
cnt-eq⊆ {A = A} {B} h c x bx = go (A x) refl
  where
  go : ∀ b → A x ≡ b → A x ≡ true
  go true e = e
  go false e = ⊥-elim (<-irrefl refl (≤-trans (cnt-strict h x bx e) c))

-- A strict inequality of counts for nested masks has a witness.
witness : ∀ {n} {A B : Mask n} → A ⊆ B → cnt A < cnt B → Σ (Fin n) λ x → B x ≡ true × A x ≡ false
witness {zero} h ()
witness {suc n} {A} {B} h lt = go (A fz) (B fz) refl refl lt
  where
  tA tB : Mask n
  tA i = A (fs i)
  tB i = B (fs i)
  rec : suc (cnt tA) ≤ cnt tB → Σ (Fin (suc n)) λ x → B x ≡ true × A x ≡ false
  rec l with witness {n} {tA} {tB} (λ x → h (fs x)) l
  ... | x , p , q = fs x , p , q
  go : ∀ a b → A fz ≡ a → B fz ≡ b → suc (ind a + cnt tA) ≤ ind b + cnt tB
     → Σ (Fin (suc n)) λ x → B x ≡ true × A x ≡ false
  go true true ea eb (s≤s l) = rec l
  go true false ea eb l = ⊥-elim (false≢true (trans (sym eb) (h fz ea)))
  go false true ea eb l = fz , eb , ea
  go false false ea eb l = rec l

-- Splitting the count along a predicate.
cnt-split : ∀ {n} (S P : Mask n) → cnt S ≡ cnt (λ x → S x ∧ P x) + cnt (λ x → S x ∧ not (P x))
cnt-split {zero} S P = refl
cnt-split {suc n} S P = trans (cong₂ _+_ (ind-split (S fz) (P fz)) (cnt-split (λ i → S (fs i)) (λ i → P (fs i)))) (shuffle (ind (S fz ∧ P fz)) (ind (S fz ∧ not (P fz))) (cnt (λ i → S (fs i) ∧ P (fs i))) (cnt (λ i → S (fs i) ∧ not (P (fs i)))))
  where
  ind-split : ∀ s p → ind s ≡ ind (s ∧ p) + ind (s ∧ not p)
  ind-split true true = refl
  ind-split true false = refl
  ind-split false p = refl
  shuffle : ∀ a c b d → (a + c) + (b + d) ≡ (a + b) + (c + d)
  shuffle a c b d = solve 4 (λ a c b d → (a :+ c) :+ (b :+ d) := (a :+ b) :+ (c :+ d)) refl a c b d
    where open import Data.Nat.Solver using (module +-*-Solver)
          open +-*-Solver

------------------------------------------------------------------------
-- Membership characterisations

bool-ext : ∀ {a b : Bool} → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
bool-ext {true} {true} f g = refl
bool-ext {true} {false} f g = ⊥-elim (false≢true (f refl))
bool-ext {false} {true} f g = ⊥-elim (false≢true (g refl))
bool-ext {false} {false} f g = refl

add-in : ∀ {n} (S : Mask n) z x → add S z x ≡ true → (x ≡ z) ⊎ S x ≡ true
add-in S z x p with eq? x z
... | inj₁ e = inj₁ e
... | inj₂ ne = inj₂ (trans (sym (add-other S z ne)) p)

add-in⁻ : ∀ {n} (S : Mask n) z {x} → (x ≡ z) ⊎ S x ≡ true → add S z x ≡ true
add-in⁻ S z (inj₁ refl) = add-self S _
add-in⁻ S z {x} (inj₂ p) with eq? x z
... | inj₁ refl = add-self S _
... | inj₂ ne = trans (add-other S z ne) p

rem-in : ∀ {n} (S : Mask n) y x → rem S y x ≡ true → ¬ (x ≡ y) × S x ≡ true
rem-in S y x p with eq? x y
... | inj₁ refl = ⊥-elim (false≢true (trans (sym (rem-self S x)) p))
... | inj₂ ne = ne , trans (sym (rem-other S y ne)) p

rem-in⁻ : ∀ {n} (S : Mask n) y {x} → ¬ (x ≡ y) → S x ≡ true → rem S y x ≡ true
rem-in⁻ S y ne p = trans (rem-other S y ne) p

swap-in : ∀ {n} (S : Mask n) y z x → swap S y z x ≡ true → (x ≡ z) ⊎ (¬ (x ≡ y) × S x ≡ true)
swap-in S y z x p with add-in (rem S y) z x p
... | inj₁ e = inj₁ e
... | inj₂ q = inj₂ (rem-in S y x q)

swap-in⁻ : ∀ {n} (S : Mask n) y z {x} → (x ≡ z) ⊎ (¬ (x ≡ y) × S x ≡ true) → swap S y z x ≡ true
swap-in⁻ S y z (inj₁ e) = add-in⁻ (rem S y) z (inj₁ e)
swap-in⁻ S y z (inj₂ (ne , p)) = add-in⁻ (rem S y) z (inj₂ (rem-in⁻ S y ne p))

add-comm : ∀ {n} (S : Mask n) z w → add (add S z) w ≈ add (add S w) z
add-comm S z w x = bool-ext f g
  where
  f : add (add S z) w x ≡ true → add (add S w) z x ≡ true
  f p with add-in (add S z) w x p
  ... | inj₁ e = add-in⁻ (add S w) z (inj₂ (add-in⁻ S w (inj₁ e)))
  ... | inj₂ q with add-in S z x q
  ...   | inj₁ e = add-in⁻ (add S w) z (inj₁ e)
  ...   | inj₂ r = add-in⁻ (add S w) z (inj₂ (add-in⁻ S w (inj₂ r)))
  g : add (add S w) z x ≡ true → add (add S z) w x ≡ true
  g p with add-in (add S w) z x p
  ... | inj₁ e = add-in⁻ (add S z) w (inj₂ (add-in⁻ S z (inj₁ e)))
  ... | inj₂ q with add-in S w x q
  ...   | inj₁ e = add-in⁻ (add S z) w (inj₁ e)
  ...   | inj₂ r = add-in⁻ (add S z) w (inj₂ (add-in⁻ S z (inj₂ r)))

add-cong : ∀ {n} {A B : Mask n} z → A ≈ B → add A z ≈ add B z
add-cong {A = A} {B} z e x = bool-ext f g
  where
  f : add A z x ≡ true → add B z x ≡ true
  f p with add-in A z x p
  ... | inj₁ q = add-in⁻ B z (inj₁ q)
  ... | inj₂ q = add-in⁻ B z (inj₂ (trans (sym (e x)) q))
  g : add B z x ≡ true → add A z x ≡ true
  g p with add-in B z x p
  ... | inj₁ q = add-in⁻ A z (inj₁ q)
  ... | inj₂ q = add-in⁻ A z (inj₂ (trans (e x) q))
