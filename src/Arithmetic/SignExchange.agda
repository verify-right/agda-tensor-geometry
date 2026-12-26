{-# OPTIONS --safe --without-K #-}
-- Transpositions of letters, and the exchange identity, for the sign ε of a word.
--
-- A word of length n over the alphabet Fin m is a function f : Fin n → Fin m, and E f = ε(f 0, …, f (n−1)) ∈ ℤ, which
-- is 0 when a letter repeats and otherwise the sign of the sorting permutation (`Matrix.Determinant.Sign`).
-- `f [ i ≔ x ]` replaces the letter at position i by x.
--
-- Results.
--   * `alternating-swap`: an alternating function (`Algebra.Alternating`) changes sign when any two different
--                         positions are exchanged, not only adjacent ones.
--   * `E-swap`:           E (f ∘ (i j)) = − E f for i ≠ j.
--   * `E-repeat`:         E f = 0 if f i = f j for some i ≠ j.
--   * `E-exchange`:       if A has as many letters as the alphabet, then for every word B and position q of B
--                             E A · E B = Σ_r E(A [ r ≔ B q ]) · E(B [ q ≔ A r ]).
-- Proof of `E-exchange`. If A repeats no letter, it contains the letter B q exactly once, say at s: the term r = s
-- is E A · E B, and every other term has the letter B q twice in its first factor. If A i = A j with i ≠ j, the left
-- side is 0, the terms r ≠ i, j vanish, and the terms i and j cancel, because A [ j ≔ B q ] is A [ i ≔ B q ] with
-- the positions i and j exchanged.
-- `E-exchange` is the exchange identity for determinants (`Arithmetic.PluckerExchange.exchange`) on unit rows, with the
-- letters exchanged in place, so that no signs occur. The direct argument avoids determinants.
-- Reference: W. Fulton, Young Tableaux, Cambridge UP, 1997, §8.1 (Sylvester's lemma, exchange of one letter).
module Arithmetic.SignExchange where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; punchOut)
open import Data.Fin.Properties using (_≟_; any?; all?; suc-injective; injective⇒≤; punchOut-injective)
open import Data.Fin.Permutation.Components using (transpose)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; _[_]≔_)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate-cong)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ZB using (ℤ; +_; -_; _+_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:=_; _:*_; _:+_; :-_)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (_×?_; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Algebra.Alternating Z.+-*-commutativeRing using (Alternating)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (ε; ε-alternating)
open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.FinSumSupport R.+-monoid using (sum-zeros; sum-single)
open import Arithmetic.SpechtVector using (ε-injective)

private
  variable
    m n : ℕ

------------------------------------------------------------------------
-- Transpositions of positions: evaluation

transpose-left : ∀ (i j : Fin n) → transpose i j i ≡ j
transpose-left i j with i ≟ i
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

transpose-right : ∀ (i j : Fin n) → transpose i j j ≡ i
transpose-right i j with j ≟ i
... | yes e = e
... | no _ with j ≟ j
...   | yes _ = refl
...   | no ne = ⊥-elim (ne refl)

transpose-other : ∀ (i j : Fin n) {x} → x ≢ i → x ≢ j → transpose i j x ≡ x
transpose-other i j {x} x≢i x≢j with x ≟ i
... | yes e = ⊥-elim (x≢i e)
... | no _ with x ≟ j
...   | yes e = ⊥-elim (x≢j e)
...   | no _ = refl

------------------------------------------------------------------------
-- Alternating functions of vectors

private
  -- Exchange the first letter with the letter at position j of the tail.
  head-swap : ∀ {X : Set} {G : Vec X (suc n) → ℤ} → Alternating G → ∀ x (u : Vec X n) j →
    G (lookup u j ∷ (u [ j ]≔ x)) ≡ - G (x ∷ u)
  head-swap ((s , _) , _) x (y ∷ u) zero = s y x u
  head-swap {G = G} alt@((s , _) , tl) x (y ∷ u) (suc j) =
    trans (s (lookup u j) y (u [ j ]≔ x))
      (cong -_ (trans (head-swap (tl y) x u j) (sym (s x y u))))

  tabulate-update : ∀ {X : Set} (f g : Fin n → X) j x → g j ≡ x → (∀ i → i ≢ j → g i ≡ f i) →
    tabulate g ≡ tabulate f [ j ]≔ x
  tabulate-update f g zero x at off = cong₂ _∷_ at (tabulate-cong (λ i → off (suc i) (λ ())))
  tabulate-update f g (suc j) x at off = cong₂ _∷_ (off zero (λ ()))
    (tabulate-update (λ i → f (suc i)) (λ i → g (suc i)) j x at (λ i ne → off (suc i) (λ e → ne (suc-injective e))))

  swap-0 : ∀ {X : Set} {G : Vec X (suc n) → ℤ} → Alternating G → ∀ (f g : Fin (suc n) → X) j →
    g zero ≡ f (suc j) → g (suc j) ≡ f zero → (∀ i → i ≢ zero → i ≢ suc j → g i ≡ f i) →
    G (tabulate g) ≡ - G (tabulate f)
  swap-0 {G = G} alt f g j g0 gj off = trans
    (cong₂ (λ p q → G (p ∷ q)) (trans g0 (sym (lookup∘tabulate (λ i → f (suc i)) j)))
      (tabulate-update (λ i → f (suc i)) (λ i → g (suc i)) j (f zero) gj
        (λ i ne → off (suc i) (λ ()) (λ e → ne (suc-injective e)))))
    (head-swap alt (f zero) (tabulate (λ i → f (suc i))) j)

-- g is f with the letters at i and j exchanged.
alternating-swap : ∀ {X : Set} {G : Vec X n → ℤ} → Alternating G → ∀ (f g : Fin n → X) i j → i ≢ j →
  g i ≡ f j → g j ≡ f i → (∀ l → l ≢ i → l ≢ j → g l ≡ f l) → G (tabulate g) ≡ - G (tabulate f)
alternating-swap alt f g zero zero ne _ _ _ = ⊥-elim (ne refl)
alternating-swap alt f g zero (suc j) ne gi gj off = swap-0 alt f g j gi gj off
alternating-swap alt f g (suc i) zero ne gi gj off = swap-0 alt f g i gj gi (λ l p q → off l q p)
alternating-swap {G = G} alt f g (suc i) (suc j) ne gi gj off = trans
  (cong (λ x → G (x ∷ tabulate (λ l → g (suc l)))) (off zero (λ ()) (λ ())))
  (alternating-swap (proj₂ alt (f zero)) (λ l → f (suc l)) (λ l → g (suc l)) i j (λ e → ne (cong suc e)) gi gj
    (λ l p q → off (suc l) (λ e → p (suc-injective e)) (λ e → q (suc-injective e))))

------------------------------------------------------------------------
-- The sign of a word given as a function

E : (Fin n → Fin m) → ℤ
E f = ε (tabulate f)

E-cong : {f g : Fin n → Fin m} → (∀ i → f i ≡ g i) → E f ≡ E g
E-cong e = cong ε (tabulate-cong e)

E-exchanged : ∀ (f g : Fin n → Fin m) i j → i ≢ j → g i ≡ f j → g j ≡ f i →
  (∀ l → l ≢ i → l ≢ j → g l ≡ f l) → E g ≡ - E f
E-exchanged {n} = alternating-swap (ε-alternating n)

E-swap : ∀ (f : Fin n → Fin m) i j → i ≢ j → E (λ l → f (transpose i j l)) ≡ - E f
E-swap f i j ne = E-exchanged f (λ l → f (transpose i j l)) i j ne
  (cong f (transpose-left i j)) (cong f (transpose-right i j)) (λ l p q → cong f (transpose-other i j p q))

E-repeat : ∀ (f : Fin n → Fin m) {i j} → i ≢ j → f i ≡ f j → E f ≡ + 0
E-repeat f {i} {j} ne e = go (E f Z.≟ + 0)
  where
  go : Dec (E f ≡ + 0) → E f ≡ + 0
  go (yes z) = z
  go (no nz) = ⊥-elim (ne (ε-injective (tabulate f) nz i j
    (trans (lookup∘tabulate f i) (trans e (sym (lookup∘tabulate f j))))))

------------------------------------------------------------------------
-- Replacing one letter

_[_≔_] : {X : Set} → (Fin n → X) → Fin n → X → Fin n → X
(f [ i ≔ x ]) l with l ≟ i
... | yes _ = x
... | no _ = f l

≔-at : ∀ {X : Set} (f : Fin n → X) i x → (f [ i ≔ x ]) i ≡ x
≔-at f i x with i ≟ i
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

≔-off : ∀ {X : Set} (f : Fin n → X) i x {l} → l ≢ i → (f [ i ≔ x ]) l ≡ f l
≔-off f i x {l} ne with l ≟ i
... | yes e = ⊥-elim (ne e)
... | no _ = refl

≔-same : ∀ {X : Set} (f : Fin n → X) i x → f i ≡ x → ∀ l → (f [ i ≔ x ]) l ≡ f l
≔-same f i x e l with l ≟ i
... | yes refl = sym e
... | no _ = refl

------------------------------------------------------------------------
-- A word either repeats a letter or, at full length, contains every letter

Repeat : (Fin n → Fin m) → Set
Repeat {n} f = Σ (Fin n) (λ i → Σ (Fin n) (λ j → i ≢ j × f i ≡ f j))

repeat? : (f : Fin n → Fin m) → Dec (Repeat f)
repeat? f = any? (λ i → any? (λ j → ¬? (i ≟ j) ×? (f i ≟ f j)))

occurs : (f : Fin n → Fin n) → ¬ Repeat f → ∀ x → Σ (Fin n) (λ i → f i ≡ x)
occurs {suc n} f inj x = go (any? (λ i → f i ≟ x))
  where
  go : Dec (Σ (Fin (suc n)) (λ i → f i ≡ x)) → Σ (Fin (suc n)) (λ i → f i ≡ x)
  go (yes p) = p
  go (no none) = ⊥-elim (NP.1+n≰n (injective⇒≤ {f = g} g-injective))
    where
    miss : ∀ i → x ≢ f i
    miss i e = none (i , sym e)
    g : Fin (suc n) → Fin n
    g i = punchOut (miss i)
    g-injective : ∀ {i j} → g i ≡ g j → i ≡ j
    g-injective {i} {j} e = eq (i ≟ j)
      where
      eq : Dec (i ≡ j) → i ≡ j
      eq (yes i≡j) = i≡j
      eq (no i≢j) = ⊥-elim (inj (i , j , i≢j , punchOut-injective (miss i) (miss j) e))

------------------------------------------------------------------------
-- The exchange identity

private
  -- A sum with at most two nonzero terms, which cancel, is zero.
  sum-pair : ∀ (f : Fin n → ℤ) i j → i ≢ j → (∀ l → l ≢ i → l ≢ j → f l ≡ + 0) → f i + f j ≡ + 0 → sum f ≡ + 0
  sum-pair {n} f i j ne off cancel = trans (sum-cong-≋ {n} split)
    (trans (∑-distrib-+ (δ i) (δ j))
      (trans (cong₂ _+_ (trans (sum-single (δ i) i (λ l → δ-off i)) (δ-at i)) (trans (sum-single (δ j) j (λ l → δ-off j)) (δ-at j))) cancel))
    where
    δ : Fin n → Fin n → ℤ
    δ s l with l ≟ s
    ... | yes _ = f l
    ... | no _ = + 0
    δ-at : ∀ s → δ s s ≡ f s
    δ-at s with s ≟ s
    ... | yes _ = refl
    ... | no q = ⊥-elim (q refl)
    δ-off : ∀ s {l} → l ≢ s → δ s l ≡ + 0
    δ-off s {l} q with l ≟ s
    ... | yes e = ⊥-elim (q e)
    ... | no _ = refl
    split : ∀ l → f l ≡ δ i l + δ j l
    split l = go (l ≟ i) (l ≟ j)
      where
      go : Dec (l ≡ i) → Dec (l ≡ j) → f l ≡ δ i l + δ j l
      go (yes refl) _ = sym (trans (cong₂ _+_ (δ-at l) (δ-off j ne)) (Z.+-identityʳ (f l)))
      go (no l≢i) (yes refl) = sym (trans (cong₂ _+_ (δ-off i l≢i) (δ-at l)) (Z.+-identityˡ (f l)))
      go (no l≢i) (no l≢j) = trans (off l l≢i l≢j) (sym (cong₂ _+_ (δ-off i l≢i) (δ-off j l≢j)))

E-exchange : ∀ (A : Fin n → Fin n) (B : Fin m → Fin n) q →
  E A * E B ≡ sum (λ r → E (A [ r ≔ B q ]) * E (B [ q ≔ A r ]))
E-exchange {n} A B q = go (repeat? A)
  where
  b = B q
  F : Fin n → ℤ
  F r = E (A [ r ≔ b ]) * E (B [ q ≔ A r ])

  -- the letter b occurs in A at a position s ≠ r
  vanish : ∀ {r i j} → i ≢ j → (A [ r ≔ b ]) i ≡ (A [ r ≔ b ]) j → F r ≡ + 0
  vanish {r} ne e = trans (cong (_* E (B [ q ≔ A r ])) (E-repeat (A [ r ≔ b ]) ne e)) refl

  go : Dec (Repeat A) → E A * E B ≡ sum F
  go (no inj) = sym (trans (sum-single F s other) (cong₂ _*_ (E-cong (≔-same A s b As)) (E-cong (≔-same B q (A s) (sym As)))))
    where
    s = proj₁ (occurs A inj b)
    As : A s ≡ b
    As = proj₂ (occurs A inj b)
    other : ∀ r → r ≢ s → F r ≡ + 0
    other r r≢s = vanish {r} r≢s (trans (≔-at A r b) (sym (trans (≔-off A r b (λ e → r≢s (sym e))) As)))
  go (yes (i , j , i≢j , Aij)) = trans (cong (_* E B) (E-repeat A i≢j Aij)) (sym (sum-pair F i j i≢j other cancel))
    where
    other : ∀ r → r ≢ i → r ≢ j → F r ≡ + 0
    other r r≢i r≢j = vanish {r} i≢j
      (trans (≔-off A r b (λ e → r≢i (sym e))) (trans Aij (sym (≔-off A r b (λ e → r≢j (sym e))))))
    j-from-i : E (A [ j ≔ b ]) ≡ - E (A [ i ≔ b ])
    j-from-i = E-exchanged (A [ i ≔ b ]) (A [ j ≔ b ]) i j i≢j
      (trans (≔-off A j b i≢j) (trans Aij (sym (≔-off A i b (λ e → i≢j (sym e))))))
      (trans (≔-at A j b) (sym (≔-at A i b)))
      (λ l l≢i l≢j → trans (≔-off A j b l≢j) (sym (≔-off A i b l≢i)))
    cancel : F i + F j ≡ + 0
    cancel = trans (cong₂ (λ p x → F i + p * E (B [ q ≔ x ])) j-from-i (sym Aij))
      (trans (cong (_+_ (F i)) (sym (Z.neg-distribˡ-* (E (A [ i ≔ b ])) (E (B [ q ≔ A i ])))))
        (Z.+-inverseʳ (F i)))
