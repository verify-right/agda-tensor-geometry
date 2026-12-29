{-# OPTIONS --safe --without-K #-}
-- Coefficient tables of term-list polynomials (`Algebra.PolyCertSyntax`).
-- `coef p m` is the total coefficient of the monomial m in p.  Two polynomials with equal tables
-- have equal evaluations in every commutative semiring (`coef-ev-eq`): the evaluation is regrouped
-- over a duplicate-free list of monomials covering both supports.  No subtraction or additive
-- cancellation is used; a signed identity is first rearranged into an identity of natural polynomials.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, "P3 extension" (certificate calculus, rearrangement step).
module Algebra.PolyCertCoef where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (natCast)
open import Algebra.AsymptoticComparison using (natCast-+)
open import Algebra.PolyCertSyntax
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Unary.Any using (here; there; any?)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Nat.Properties using (_≟_) renaming (+-assoc to ℕ-+-assoc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base using (Vec)
open import Data.Vec.Properties using (≡-dec)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; cong) renaming (refl to ≡refl)
import Relation.Binary.PropositionalEquality.Core as Eq

_≟ₘ_ : ∀ {n} (e f : Mon n) → Dec (e ≡ f)
_≟ₘ_ = ≡-dec _≟_

mem? : ∀ {n} (e : Mon n) (S : List (Mon n)) → Dec (e ∈ S)
mem? e S = any? (λ x → e ≟ₘ x) S

pickD : ∀ {A : Set} → ℕ → Dec A → ℕ
pickD c (yes _) = c
pickD c (no _) = 0

-- c if e = m, otherwise 0
pick : ∀ {n} → Mon n → Mon n → ℕ → ℕ
pick e m c = pickD c (e ≟ₘ m)

pick-eq : ∀ {n} {e m : Mon n} c → e ≡ m → pick e m c ≡ c
pick-eq {e = e} {m} c h = go (e ≟ₘ m)
  where
    go : (d : Dec (e ≡ m)) → pickD c d ≡ c
    go (yes _) = ≡refl
    go (no ¬p) = ⊥-elim (¬p h)

pick-neq : ∀ {n} {e m : Mon n} c → ¬ (e ≡ m) → pick e m c ≡ 0
pick-neq {e = e} {m} c h = go (e ≟ₘ m)
  where
    go : (d : Dec (e ≡ m)) → pickD c d ≡ 0
    go (yes p) = ⊥-elim (h p)
    go (no _) = ≡refl

coef : ∀ {n} → Poly n → Mon n → ℕ
coef [] m = 0
coef ((c , e) ∷ p) m = pick e m c ℕ.+ coef p m

coef-++ : ∀ {n} (p q : Poly n) m → coef (p ++ q) m ≡ coef p m ℕ.+ coef q m
coef-++ [] q m = ≡refl
coef-++ ((c , e) ∷ p) q m = Eq.trans (cong (pick e m c ℕ.+_) (coef-++ p q m)) (Eq.sym (ℕ-+-assoc (pick e m c) (coef p m) (coef q m)))

-- duplicate-free lists and supports
Nodup : ∀ {A : Set} → List A → Set
Nodup [] = ⊤
Nodup (m ∷ S) = m ∉ S × Nodup S

Supp : ∀ {n} → List (Mon n) → Poly n → Set
Supp S [] = ⊤
Supp S ((c , e) ∷ p) = e ∈ S × Supp S p

Supp-++ : ∀ {n} {S : List (Mon n)} (p q : Poly n) → Supp S (p ++ q) → Supp S p × Supp S q
Supp-++ [] q h = tt , h
Supp-++ ((c , e) ∷ p) q (he , h) with Supp-++ p q h
... | hp , hq = (he , hp) , hq

Supp-mono : ∀ {n} {S T : List (Mon n)} → (∀ {x} → x ∈ S → x ∈ T) → ∀ p → Supp S p → Supp T p
Supp-mono f [] h = tt
Supp-mono f ((c , e) ∷ p) (he , h) = f he , Supp-mono f p h

-- a duplicate-free cover of the support
addD : ∀ {n} (e : Mon n) (S : List (Mon n)) → Dec (e ∈ S) → List (Mon n)
addD e S (yes _) = S
addD e S (no _) = e ∷ S

add : ∀ {n} → Mon n → List (Mon n) → List (Mon n)
add e S = addD e S (mem? e S)

private
  addD-nodup : ∀ {n} (e : Mon n) S → Nodup S → (d : Dec (e ∈ S)) → Nodup (addD e S d)
  addD-nodup e S nd (yes _) = nd
  addD-nodup e S nd (no ¬p) = ¬p , nd

  addD-here : ∀ {n} (e : Mon n) S (d : Dec (e ∈ S)) → e ∈ addD e S d
  addD-here e S (yes p) = p
  addD-here e S (no _) = here ≡refl

  addD-there : ∀ {n} (e x : Mon n) S (d : Dec (e ∈ S)) → x ∈ S → x ∈ addD e S d
  addD-there e x S (yes _) h = h
  addD-there e x S (no _) h = there h

add-nodup : ∀ {n} (e : Mon n) S → Nodup S → Nodup (add e S)
add-nodup e S nd = addD-nodup e S nd (mem? e S)

add-here : ∀ {n} (e : Mon n) S → e ∈ add e S
add-here e S = addD-here e S (mem? e S)

add-there : ∀ {n} (e x : Mon n) S → x ∈ S → x ∈ add e S
add-there e x S = addD-there e x S (mem? e S)

cover : ∀ {n} → Poly n → List (Mon n)
cover [] = []
cover ((c , e) ∷ p) = add e (cover p)

cover-nodup : ∀ {n} (p : Poly n) → Nodup (cover p)
cover-nodup [] = tt
cover-nodup ((c , e) ∷ p) = add-nodup e (cover p) (cover-nodup p)

cover-supp : ∀ {n} (p : Poly n) → Supp (cover p) p
cover-supp [] = tt
cover-supp ((c , e) ∷ p) = add-here e (cover p) , Supp-mono (add-there e _ (cover p)) p (cover-supp p)

module _ {c ℓ} (R : CommutativeSemiring c ℓ) where
  open CommutativeSemiring R
  private
    nat = natCast R
    mon = monEv R
  open import Relation.Binary.Reasoning.Setoid setoid

  -- Σ_{m ∈ S} f(m)·m(ρ)
  sumOver : ∀ {n} → List (Mon n) → (Mon n → ℕ) → Vec Carrier n → Carrier
  sumOver [] f ρ = 0#
  sumOver (m ∷ S) f ρ = nat (f m) * mon m ρ + sumOver S f ρ

  ≡⇒≈ : ∀ {a b} → a ≡ b → a ≈ b
  ≡⇒≈ ≡refl = refl

  sumOver-cong : ∀ {n} (S : List (Mon n)) {f g} → (∀ m → f m ≡ g m) → ∀ ρ → sumOver S f ρ ≈ sumOver S g ρ
  sumOver-cong [] h ρ = refl
  sumOver-cong (m ∷ S) {f} {g} h ρ =
    +-cong (*-cong (≡⇒≈ (cong nat (h m))) refl) (sumOver-cong S h ρ)

  sumOver-zero : ∀ {n} (S : List (Mon n)) ρ → sumOver S (λ _ → 0) ρ ≈ 0#
  sumOver-zero [] ρ = refl
  sumOver-zero (m ∷ S) ρ = trans (+-cong (zeroˡ (mon m ρ)) (sumOver-zero S ρ)) (+-identityˡ 0#)

  private
    swap : ∀ a b x y → ((a + b) + (x + y)) ≈ ((a + x) + (b + y))
    swap a b x y = begin
      (a + b) + (x + y) ≈⟨ +-assoc a b (x + y) ⟩
      a + (b + (x + y)) ≈⟨ +-congˡ (sym (+-assoc b x y)) ⟩
      a + ((b + x) + y) ≈⟨ +-congˡ (+-congʳ (+-comm b x)) ⟩
      a + ((x + b) + y) ≈⟨ +-congˡ (+-assoc x b y) ⟩
      a + (x + (b + y)) ≈⟨ sym (+-assoc a x (b + y)) ⟩
      (a + x) + (b + y) ∎

  sumOver-+ : ∀ {n} (S : List (Mon n)) (f g : Mon n → ℕ) ρ →
    sumOver S (λ m → f m ℕ.+ g m) ρ ≈ (sumOver S f ρ + sumOver S g ρ)
  sumOver-+ [] f g ρ = sym (+-identityˡ 0#)
  sumOver-+ (m ∷ S) f g ρ = begin
    nat (f m ℕ.+ g m) * mon m ρ + sumOver S (λ k → f k ℕ.+ g k) ρ
      ≈⟨ +-cong (*-congʳ (natCast-+ R (f m) (g m))) (sumOver-+ S f g ρ) ⟩
    (nat (f m) + nat (g m)) * mon m ρ + (sumOver S f ρ + sumOver S g ρ)
      ≈⟨ +-congʳ (distribʳ (mon m ρ) (nat (f m)) (nat (g m))) ⟩
    (nat (f m) * mon m ρ + nat (g m) * mon m ρ) + (sumOver S f ρ + sumOver S g ρ)
      ≈⟨ swap _ _ _ _ ⟩
    (nat (f m) * mon m ρ + sumOver S f ρ) + (nat (g m) * mon m ρ + sumOver S g ρ) ∎

  -- a single monomial outside S contributes nothing
  sumOver-off : ∀ {n} (S : List (Mon n)) (e : Mon n) c → e ∉ S → ∀ ρ → sumOver S (λ m → pick e m c) ρ ≈ 0#
  sumOver-off [] e c h ρ = refl
  sumOver-off (k ∷ S) e c h ρ = begin
    nat (pick e k c) * mon k ρ + sumOver S (λ m → pick e m c) ρ
      ≈⟨ +-cong (*-congʳ (≡⇒≈ (cong nat (pick-neq c (λ eq → h (here eq)))))) (sumOver-off S e c (λ i → h (there i)) ρ) ⟩
    0# * mon k ρ + 0#   ≈⟨ +-cong (zeroˡ _) refl ⟩
    0# + 0#             ≈⟨ +-identityˡ 0# ⟩
    0#                  ∎

  sumOver-single : ∀ {n} (S : List (Mon n)) (e : Mon n) c → Nodup S → e ∈ S → ∀ ρ →
    sumOver S (λ m → pick e m c) ρ ≈ (nat c * mon e ρ)
  sumOver-single (k ∷ S) e c (k∉ , nd) (here eq) ρ = begin
    nat (pick e k c) * mon k ρ + sumOver S (λ m → pick e m c) ρ
      ≈⟨ +-cong (*-cong (≡⇒≈ (cong nat (pick-eq c eq))) (≡⇒≈ (cong (λ z → mon z ρ) (Eq.sym eq))))
                (sumOver-off S e c (λ i → k∉ (Eq.subst (_∈ S) eq i)) ρ) ⟩
    nat c * mon e ρ + 0#   ≈⟨ +-identityʳ _ ⟩
    nat c * mon e ρ        ∎
  sumOver-single (k ∷ S) e c (k∉ , nd) (there h) ρ = begin
    nat (pick e k c) * mon k ρ + sumOver S (λ m → pick e m c) ρ
      ≈⟨ +-cong (*-congʳ (≡⇒≈ (cong nat (pick-neq c (λ eq → k∉ (Eq.subst (_∈ S) eq h)))))) (sumOver-single S e c nd h ρ) ⟩
    0# * mon k ρ + nat c * mon e ρ  ≈⟨ +-congʳ (zeroˡ _) ⟩
    0# + nat c * mon e ρ            ≈⟨ +-identityˡ _ ⟩
    nat c * mon e ρ                 ∎

  -- evaluation is the sum over a covering list of coefficient times monomial
  ev-coef : ∀ {n} (S : List (Mon n)) → Nodup S → (p : Poly n) → Supp S p → ∀ ρ →
    ev R p ρ ≈ sumOver S (coef p) ρ
  ev-coef S nd [] sp ρ = sym (sumOver-zero S ρ)
  ev-coef S nd ((c , e) ∷ p) (he , sp) ρ = begin
    nat c * mon e ρ + ev R p ρ
      ≈⟨ +-cong (sym (sumOver-single S e c nd he ρ)) (ev-coef S nd p sp ρ) ⟩
    sumOver S (λ m → pick e m c) ρ + sumOver S (coef p) ρ
      ≈⟨ sym (sumOver-+ S (λ m → pick e m c) (coef p) ρ) ⟩
    sumOver S (λ m → pick e m c ℕ.+ coef p m) ρ ∎

  -- equal coefficient tables give equal evaluations
  coef-ev-eq : ∀ {n} (p q : Poly n) → (∀ m → coef p m ≡ coef q m) → ∀ ρ → ev R p ρ ≈ ev R q ρ
  coef-ev-eq p q h ρ = begin
    ev R p ρ                    ≈⟨ ev-coef S nd p (proj₁ sp) ρ ⟩
    sumOver S (coef p) ρ        ≈⟨ sumOver-cong S h ρ ⟩
    sumOver S (coef q) ρ        ≈⟨ sym (ev-coef S nd q (proj₂ sp) ρ) ⟩
    ev R q ρ ∎
    where
      S = cover (p ++ q)
      nd = cover-nodup (p ++ q)
      sp = Supp-++ p q (cover-supp (p ++ q))
