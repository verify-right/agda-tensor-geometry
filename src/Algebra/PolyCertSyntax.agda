{-# OPTIONS --safe --without-K #-}
-- Polynomials with natural coefficients as lists of terms, kept apart from their evaluation.
-- A term (c , e) stands for c·x^e; a polynomial is a list of terms, so addition is concatenation.
-- Evaluation into any commutative semiring (no subtraction, no cancellation) is a homomorphism:
-- `ev-++`, `ev-scale`, `ev-mul`, `ev-const`.  Certificates (differences of such polynomials) are
-- evaluated only after their coefficientwise identity has been rearranged to an identity of
-- natural polynomials, as in `Algebra.PolyCertRoot`.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, "P3 extension" (certificate calculus).
module Algebra.PolyCertSyntax where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (natCast; pow)
open import Algebra.AsymptoticComparison using (natCast-+; natCast-*)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; zipWith; replicate)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; foldr)
open import Data.Product.Base using (_×_; _,_)

Mon : ℕ → Set
Mon n = Vec ℕ n

Poly : ℕ → Set
Poly n = List (ℕ × Mon n)

-- operations on syntax
_+ₚ_ : ∀ {n} → Poly n → Poly n → Poly n
_+ₚ_ = _++_

scaleₚ : ∀ {n} → ℕ → Poly n → Poly n
scaleₚ k = map (λ { (c , e) → (k ℕ.* c , e) })

constₚ : ∀ {n} → ℕ → Poly n
constₚ c = (c , replicate _ 0) ∷ []

mulₚ : ∀ {n} → Poly n → Poly n → Poly n
mulₚ p q = concatMap (λ { (c , e) → map (λ { (c′ , e′) → (c ℕ.* c′ , zipWith ℕ._+_ e e′) }) q }) p

module _ {c ℓ} (R : CommutativeSemiring c ℓ) where
  open CommutativeSemiring R
  private
    nat = natCast R
    pw = pow R
  open import Relation.Binary.Reasoning.Setoid setoid

  monEv : ∀ {n} → Mon n → Vec Carrier n → Carrier
  monEv [] [] = 1#
  monEv (e ∷ es) (x ∷ xs) = pw x e * monEv es xs

  ev : ∀ {n} → Poly n → Vec Carrier n → Carrier
  ev p ρ = foldr (λ { (k , e) s → nat k * monEv e ρ + s }) 0# p

  pow-+ : ∀ x a b → pw x (a ℕ.+ b) ≈ (pw x a * pw x b)
  pow-+ x zero b = sym (*-identityˡ (pw x b))
  pow-+ x (suc a) b = trans (*-congˡ (pow-+ x a b)) (sym (*-assoc x (pw x a) (pw x b)))

  monEv-+ : ∀ {n} (e f : Mon n) (ρ : Vec Carrier n) → monEv (zipWith ℕ._+_ e f) ρ ≈ (monEv e ρ * monEv f ρ)
  monEv-+ [] [] [] = sym (*-identityˡ 1#)
  monEv-+ (a ∷ e) (b ∷ f) (x ∷ ρ) = begin
    pw x (a ℕ.+ b) * monEv (zipWith ℕ._+_ e f) ρ          ≈⟨ *-cong (pow-+ x a b) (monEv-+ e f ρ) ⟩
    (pw x a * pw x b) * (monEv e ρ * monEv f ρ)            ≈⟨ *-assoc (pw x a) (pw x b) _ ⟩
    pw x a * (pw x b * (monEv e ρ * monEv f ρ))            ≈⟨ *-congˡ (sym (*-assoc (pw x b) (monEv e ρ) (monEv f ρ))) ⟩
    pw x a * ((pw x b * monEv e ρ) * monEv f ρ)            ≈⟨ *-congˡ (*-congʳ (*-comm (pw x b) (monEv e ρ))) ⟩
    pw x a * ((monEv e ρ * pw x b) * monEv f ρ)            ≈⟨ *-congˡ (*-assoc (monEv e ρ) (pw x b) (monEv f ρ)) ⟩
    pw x a * (monEv e ρ * (pw x b * monEv f ρ))            ≈⟨ sym (*-assoc (pw x a) (monEv e ρ) _) ⟩
    (pw x a * monEv e ρ) * (pw x b * monEv f ρ)            ∎

  monEv-zero : ∀ {n} (ρ : Vec Carrier n) → monEv (replicate n 0) ρ ≈ 1#
  monEv-zero [] = refl
  monEv-zero (x ∷ ρ) = trans (*-cong refl (monEv-zero ρ)) (*-identityʳ 1#)

  ev-++ : ∀ {n} (p q : Poly n) ρ → ev (p ++ q) ρ ≈ (ev p ρ + ev q ρ)
  ev-++ [] q ρ = sym (+-identityˡ (ev q ρ))
  ev-++ ((k , e) ∷ p) q ρ = trans (+-congʳ′ (ev-++ p q ρ)) (sym (+-assoc _ _ _))
    where +-congʳ′ = +-cong refl

  ev-scale : ∀ {n} k (p : Poly n) ρ → ev (scaleₚ k p) ρ ≈ (nat k * ev p ρ)
  ev-scale k [] ρ = sym (zeroʳ (nat k))
  ev-scale k ((m , e) ∷ p) ρ = begin
    nat (k ℕ.* m) * monEv e ρ + ev (scaleₚ k p) ρ            ≈⟨ +-cong (*-congʳ (natCast-* R k m)) (ev-scale k p ρ) ⟩
    (nat k * nat m) * monEv e ρ + nat k * ev p ρ             ≈⟨ +-cong (*-assoc (nat k) (nat m) _) refl ⟩
    nat k * (nat m * monEv e ρ) + nat k * ev p ρ             ≈⟨ sym (distribˡ (nat k) _ _) ⟩
    nat k * (nat m * monEv e ρ + ev p ρ)                     ∎

  ev-const : ∀ {n} k (ρ : Vec Carrier n) → ev (constₚ {n} k) ρ ≈ nat k
  ev-const k ρ = trans (+-identityʳ _) (trans (*-congˡ (monEv-zero ρ)) (*-identityʳ (nat k)))

  -- multiplying by one term
  ev-map-term : ∀ {n} k (e : Mon n) (q : Poly n) ρ →
    ev (map (λ { (c′ , e′) → (k ℕ.* c′ , zipWith ℕ._+_ e e′) }) q) ρ ≈ ((nat k * monEv e ρ) * ev q ρ)
  ev-map-term k e [] ρ = sym (zeroʳ _)
  ev-map-term k e ((m , f) ∷ q) ρ = begin
    nat (k ℕ.* m) * monEv (zipWith ℕ._+_ e f) ρ + ev (map _ q) ρ
      ≈⟨ +-cong (*-cong (natCast-* R k m) (monEv-+ e f ρ)) (ev-map-term k e q ρ) ⟩
    (nat k * nat m) * (monEv e ρ * monEv f ρ) + (nat k * monEv e ρ) * ev q ρ
      ≈⟨ +-cong (swap4 (nat k) (nat m) (monEv e ρ) (monEv f ρ)) refl ⟩
    (nat k * monEv e ρ) * (nat m * monEv f ρ) + (nat k * monEv e ρ) * ev q ρ
      ≈⟨ sym (distribˡ _ _ _) ⟩
    (nat k * monEv e ρ) * (nat m * monEv f ρ + ev q ρ)  ∎
    where
      swap4 : ∀ a b x y → ((a * b) * (x * y)) ≈ ((a * x) * (b * y))
      swap4 a b x y = begin
        (a * b) * (x * y) ≈⟨ *-assoc a b (x * y) ⟩
        a * (b * (x * y)) ≈⟨ *-congˡ (sym (*-assoc b x y)) ⟩
        a * ((b * x) * y) ≈⟨ *-congˡ (*-congʳ (*-comm b x)) ⟩
        a * ((x * b) * y) ≈⟨ *-congˡ (*-assoc x b y) ⟩
        a * (x * (b * y)) ≈⟨ sym (*-assoc a x (b * y)) ⟩
        (a * x) * (b * y) ∎

  ev-mul : ∀ {n} (p q : Poly n) ρ → ev (mulₚ p q) ρ ≈ (ev p ρ * ev q ρ)
  ev-mul [] q ρ = sym (zeroˡ (ev q ρ))
  ev-mul ((k , e) ∷ p) q ρ = begin
    ev (map _ q ++ mulₚ p q) ρ                  ≈⟨ ev-++ (map _ q) (mulₚ p q) ρ ⟩
    ev (map _ q) ρ + ev (mulₚ p q) ρ            ≈⟨ +-cong (ev-map-term k e q ρ) (ev-mul p q ρ) ⟩
    (nat k * monEv e ρ) * ev q ρ + ev p ρ * ev q ρ  ≈⟨ sym (distribʳ (ev q ρ) _ _) ⟩
    (nat k * monEv e ρ + ev p ρ) * ev q ρ      ∎
