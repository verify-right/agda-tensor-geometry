{-# OPTIONS --safe --without-K #-}

-- The sign of a map Fin n → Fin n as ε of its word, and its values on transpositions.
--
-- For g : Fin n → Fin n let E g = ε (g 0 , …, g (n-1)) ∈ ℤ, with ε of `Matrix.Determinant.Sign`.
--   * `E-∘`:  E (g ∘ h) = E h · E g           (from `ε-compose`);
--   * `E-id`: E id = 1;   `E-square`: E g · E g = 1 when g is injective;
--   * `E-lift`: E (0 ↦ 0, k+1 ↦ g k + 1) = E g;
--   * `E-transpose`: E (i j) = −1 for i ≢ j;
--   * `sgnB g` = [E g < 0]: `sgnB-∘` (xor for injective g, h), `sgnB-id`, `sgnB-transpose`, `sgnB-cong`.
-- Proof of the last: lifting reduces (i+1, j+1) to (i, j); (0, 1) is the head exchange of
-- `ε-alternating`; and (0, k+2) = (0 1)∘(1 k+2)∘(0 1), so E is the product of three signs −1.
-- Hence the sign of a permutation is well defined on S_n, the input to the pairing p ↔ p∘τ of
-- Garnir's relations.  Reference: Lang, Algebra, Ch. XIII §4; Mathlib `Equiv.Perm.sign`.
module Arithmetic.PermutationSign where

open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n)
open import Data.Fin.Base using (Fin; zero; suc; _<_)
open import Data.Fin.Properties using (_≟_; <-cmp; suc-injective; 0≢1+n)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; tabulate; allFin)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate-cong; tabulate-∘)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _*_)
import Data.Integer.Properties as Z
import Data.Integer.Base as ZB
open import Data.Fin.Permutation.Components using (transpose[i,j,i]≡j; transpose[i,j,j]≡i) renaming (transpose to tr)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Product.Base using (_,_; proj₁)

open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (ε; ε-alternating; ε-identity; sgn; sgn-<; sgn->; sgn-self; Pr)
open import Matrix.Determinant.Transpose Z.+-*-commutativeRing using (ε-compose; ε-square)

private
  variable
    n : ℕ

E : (Fin n → Fin n) → ℤ
E g = ε (tabulate g)

E-cong : {g h : Fin n → Fin n} → (∀ x → g x ≡ h x) → E g ≡ E h
E-cong e = cong ε (tabulate-cong e)

E-∘ : (g h : Fin n → Fin n) → E (g ∘ h) ≡ E h * E g
E-∘ g h = trans (cong ε (trans (tabulate-cong (λ x → sym (lookup∘tabulate g (h x))))
                              (tabulate-∘ (lookup (tabulate g)) h)))
                (ε-compose (tabulate g) (tabulate h))

E-id : E {n} id ≡ + 1
E-id {n} = ε-identity n

E-square : {g : Fin n → Fin n} → (∀ x y → g x ≡ g y → x ≡ y) → E g * E g ≡ + 1
E-square {g = g} inj = ε-square (tabulate g) (λ i j e → inj i j (trans (sym (lookup∘tabulate g i)) (trans e (lookup∘tabulate g j))))

------------------------------------------------------------------------
-- Lifting g : Fin n → Fin n to Fin (suc n), fixing 0

lift : (Fin n → Fin n) → Fin (suc n) → Fin (suc n)
lift g zero    = zero
lift g (suc x) = suc (g x)

sgn-suc : ∀ {m} (a b : Fin m) → sgn (suc a) (suc b) ≡ sgn a b
sgn-suc a b = go (<-cmp a b)
  where
  go : Tri (a < b) (a ≡ b) (b < a) → sgn (suc a) (suc b) ≡ sgn a b
  go (tri< a<b _ _)  = trans (sgn-< (s≤s a<b)) (sym (sgn-< a<b))
  go (tri≈ _ refl _) = trans (sgn-self (suc a)) (sym (sgn-self a))
  go (tri> _ _ b<a)  = trans (sgn-> (s≤s b<a)) (sym (sgn-> b<a))

Pr-suc : ∀ {m d} (a : Fin m) (w : Vec (Fin m) d) → Pr (suc a) (map suc w) ≡ Pr a w
Pr-suc a []      = refl
Pr-suc a (b ∷ w) = cong₂ _*_ (sgn-suc a b) (Pr-suc a w)

sgn-zero-suc : ∀ {m} (b : Fin m) → sgn (zero {m}) (suc b) ≡ + 1
sgn-zero-suc b = sgn-< {a = zero} {b = suc b} (s≤s z≤n)

Pr-zero-suc : ∀ {m d} (w : Vec (Fin m) d) → Pr (zero {m}) (map suc w) ≡ + 1
Pr-zero-suc []      = refl
Pr-zero-suc (b ∷ w) = trans (cong₂ _*_ (sgn-zero-suc b) (Pr-zero-suc w)) refl

ε-suc : ∀ {m d} (w : Vec (Fin m) d) → ε (map suc w) ≡ ε w
ε-suc []      = refl
ε-suc (a ∷ w) = cong₂ _*_ (Pr-suc a w) (ε-suc w)

E-lift : (g : Fin n → Fin n) → E (lift g) ≡ E g
E-lift g = trans (cong ε (cong (zero ∷_) (tabulate-∘ suc g)))
                 (trans (cong₂ _*_ (Pr-zero-suc (tabulate g)) (ε-suc (tabulate g))) (Z.*-identityˡ _))

-- tr (i+1) (j+1) = lift (tr i j)
tr-lift : (i j : Fin n) (x : Fin (suc n)) → tr (suc i) (suc j) x ≡ lift (tr i j) x
tr-lift i j zero = refl
tr-lift i j (suc y) with y ≟ i
... | yes refl = refl
... | no y≢i with y ≟ j
...   | yes refl = refl
...   | no y≢j = refl

------------------------------------------------------------------------
-- Transpositions

tr-other : (i j x : Fin n) → ¬ x ≡ i → ¬ x ≡ j → tr i j x ≡ x
tr-other i j x x≢i x≢j with x ≟ i in e1
... | yes x≡i = ⊥-elim (x≢i x≡i)
... | no _ with x ≟ j in e2
...   | yes x≡j = ⊥-elim (x≢j x≡j)
...   | no _ rewrite e2 | e1 = refl

tr-sym : (i j x : Fin n) → tr i j x ≡ tr j i x
tr-sym i j x = go (x ≟ i) (x ≟ j)
  where
  go : Dec (x ≡ i) → Dec (x ≡ j) → tr i j x ≡ tr j i x
  go (yes e) _ = trans (trans (cong (tr i j) e) (transpose[i,j,i]≡j i j)) (sym (trans (cong (tr j i) e) (transpose[i,j,j]≡i j i)))
  go (no _) (yes e) = trans (trans (cong (tr i j) e) (transpose[i,j,j]≡i i j)) (sym (trans (cong (tr j i) e) (transpose[i,j,i]≡j j i)))
  go (no x≢i) (no x≢j) = trans (tr-other i j x x≢i x≢j) (sym (tr-other j i x x≢j x≢i))

-- the exchange of the first two letters
base01 : ∀ m → E (tr (zero {suc m}) (suc zero)) ≡ -[1+ 0 ]
base01 m = trans (cong ε word) (trans (proj₁ (proj₁ (ε-alternating (suc (suc m)))) (suc zero) zero rest)
             (cong ZB.-_ (ε-identity (suc (suc m)))))
  where
  rest : Vec (Fin (suc (suc m))) m
  rest = tabulate (λ z → suc (suc z))
  word : tabulate (tr (zero {suc m}) (suc zero)) ≡ suc zero ∷ zero ∷ rest
  word = cong₂ _∷_ (transpose[i,j,i]≡j zero (suc zero))
           (cong₂ _∷_ (transpose[i,j,j]≡i zero (suc zero))
             (tabulate-cong (λ z → tr-other zero (suc zero) (suc (suc z)) (λ ()) (λ ()))))

-- the conjugation (0 1)(1 k+2)(0 1) = (0 k+2)
conj : (k : Fin n) (x : Fin (suc (suc n))) →
       tr zero (suc (suc k)) x ≡ (tr zero (suc zero) ∘ tr (suc zero) (suc (suc k)) ∘ tr zero (suc zero)) x
conj {n} k x = go x
  where
  a b c : Fin (suc (suc n)) → Fin (suc (suc n))
  a = tr zero (suc zero)
  b = tr (suc zero) (suc (suc k))
  c = tr zero (suc (suc k))
  go : ∀ x → c x ≡ a (b (a x))
  go zero = trans (transpose[i,j,i]≡j zero (suc (suc k)))
              (sym (trans (cong (a ∘ b) (transpose[i,j,i]≡j zero (suc zero)))
                    (trans (cong a (transpose[i,j,i]≡j (suc zero) (suc (suc k))))
                           (tr-other zero (suc zero) (suc (suc k)) (λ ()) (λ ())))))
  go (suc zero) = trans (tr-other zero (suc (suc k)) (suc zero) (λ ()) (λ ()))
              (sym (trans (cong (a ∘ b) (transpose[i,j,j]≡i zero (suc zero)))
                    (trans (cong a (tr-other (suc zero) (suc (suc k)) zero (λ ()) (λ ())))
                           (transpose[i,j,i]≡j zero (suc zero)))))
  go (suc (suc y)) = goy (y ≟ k)
    where
    goy : Dec (y ≡ k) → c (suc (suc y)) ≡ a (b (a (suc (suc y))))
    goy (yes refl) = trans (transpose[i,j,j]≡i zero (suc (suc y)))
              (sym (trans (cong (a ∘ b) (tr-other zero (suc zero) (suc (suc y)) (λ ()) (λ ())))
                    (trans (cong a (transpose[i,j,j]≡i (suc zero) (suc (suc y))))
                           (transpose[i,j,j]≡i zero (suc zero)))))
    goy (no y≢k) = trans (tr-other zero (suc (suc k)) (suc (suc y)) (λ ()) (λ e → y≢k (suc-injective (suc-injective e))))
              (sym (trans (cong (a ∘ b) (tr-other zero (suc zero) (suc (suc y)) (λ ()) (λ ())))
                    (trans (cong a (tr-other (suc zero) (suc (suc k)) (suc (suc y)) (λ ()) (λ e → y≢k (suc-injective (suc-injective e)))))
                           (tr-other zero (suc zero) (suc (suc y)) (λ ()) (λ ())))))

-- (0 k+1) has sign −1
E-from0 : ∀ n (k : Fin n) → E (tr (zero {n}) (suc k)) ≡ -[1+ 0 ]
E-from0 (suc m) zero = base01 m
E-from0 (suc m) (suc k) =
  trans (E-cong (conj k))
    (trans (E-∘ a (b ∘ a)) (trans (cong (_* E a) (E-∘ b a)) (trans (cong₂ (λ p q → (p * q) * p) Ea Eb) refl)))
  where
  a b : Fin (suc (suc m)) → Fin (suc (suc m))
  a = tr zero (suc zero)
  b = tr (suc zero) (suc (suc k))
  Ea : E a ≡ -[1+ 0 ]
  Ea = base01 m
  Eb : E b ≡ -[1+ 0 ]
  Eb = trans (E-cong (tr-lift zero (suc k))) (trans (E-lift (tr zero (suc k))) (E-from0 m k))

E-transpose : ∀ n (i j : Fin n) → ¬ i ≡ j → E (tr i j) ≡ -[1+ 0 ]
E-transpose (suc n) zero zero ne = ⊥-elim (ne refl)
E-transpose (suc n) zero (suc j) ne = E-from0 n j
E-transpose (suc n) (suc i) zero ne = trans (E-cong (tr-sym (suc i) zero)) (E-from0 n i)
E-transpose (suc n) (suc i) (suc j) ne =
  trans (E-cong (tr-lift i j)) (trans (E-lift (tr i j)) (E-transpose n i j (λ e → ne (cong suc e))))

------------------------------------------------------------------------
-- The sign as a Boolean: true iff E = −1

open import Data.Bool.Base using (Bool; true; false; _xor_)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

unit-square : (z : ℤ) → z * z ≡ + 1 → z ≡ + 1 ⊎ z ≡ -[1+ 0 ]
unit-square (+ zero)        ()
unit-square (+ suc k)       eq with ℕP.m*n≡1⇒m≡1 (suc k) (suc k) (cong ZB.∣_∣ eq)
... | refl = inj₁ refl
unit-square -[1+ k ]        eq with ℕP.m*n≡1⇒m≡1 (suc k) (suc k) (cong ZB.∣_∣ eq)
... | refl = inj₂ refl

neg? : ℤ → Bool
neg? (+ _)      = false
neg? -[1+ _ ]   = true

-- sign of an injective map: true for odd
sgnB : (g : Fin n → Fin n) → Bool
sgnB g = neg? (E g)

module _ {g h : Fin n → Fin n} (gi : ∀ x y → g x ≡ g y → x ≡ y) (hi : ∀ x y → h x ≡ h y → x ≡ y) where
  sgnB-∘ : sgnB (g ∘ h) ≡ sgnB g xor sgnB h
  sgnB-∘ = go (unit-square (E g) (E-square {g = g} gi)) (unit-square (E h) (E-square {g = h} hi))
    where
    go : E g ≡ + 1 ⊎ E g ≡ -[1+ 0 ] → E h ≡ + 1 ⊎ E h ≡ -[1+ 0 ] → sgnB (g ∘ h) ≡ sgnB g xor sgnB h
    go (inj₁ eg) (inj₁ eh) = trans (cong neg? (trans (E-∘ g h) (cong₂ _*_ eh eg))) (sym (cong₂ (λ p q → neg? p xor neg? q) eg eh))
    go (inj₁ eg) (inj₂ eh) = trans (cong neg? (trans (E-∘ g h) (cong₂ _*_ eh eg))) (sym (cong₂ (λ p q → neg? p xor neg? q) eg eh))
    go (inj₂ eg) (inj₁ eh) = trans (cong neg? (trans (E-∘ g h) (cong₂ _*_ eh eg))) (sym (cong₂ (λ p q → neg? p xor neg? q) eg eh))
    go (inj₂ eg) (inj₂ eh) = trans (cong neg? (trans (E-∘ g h) (cong₂ _*_ eh eg))) (sym (cong₂ (λ p q → neg? p xor neg? q) eg eh))

sgnB-cong : {g h : Fin n → Fin n} → (∀ x → g x ≡ h x) → sgnB g ≡ sgnB h
sgnB-cong e = cong neg? (E-cong e)

sgnB-id : ∀ n → sgnB {n} id ≡ false
sgnB-id n = cong neg? (E-id {n})

sgnB-transpose : ∀ n (i j : Fin n) → ¬ i ≡ j → sgnB (tr i j) ≡ true
sgnB-transpose n i j ne = cong neg? (E-transpose n i j ne)
