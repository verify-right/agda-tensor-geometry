{-# OPTIONS --safe --without-K #-}
-- Dwork's criterion over ℤ: a sequence z is a sequence of ghost components of integer Witt coordinates iff
--     p^(h+1) ∣ z_(h+1) − z_h   for every h,
-- and the coordinates are unique.   (p prime; ghost components as in `Arithmetic.GhostLift`.)
--
--   w_m(x) = Σ_{i≤m} p^i x_i^(p^(m−i)).
-- This is `Polynomial.Dwork` for the ring ℤ with σ = id. Its two hypotheses are Fermat's congruence p ∣ a − a^p
-- (`Arithmetic.IntegerFermat.fermat`) and cancellation of p in ℤ, which fails in torsion rings.
-- `Arithmetic.WittGhostBridge` identifies the two definitions of ghost components.
-- Reference: M. Hazewinkel, Witt vectors. Part 1, arXiv:0804.3888, §5 (Dwork's lemma); J. Dwork, "On the
-- Artin–Hasse exponential"; here an elementary integer instance.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.IntegerDwork (q : ℕ) (pp : Prime (suc (suc q))) where

import Algebra.Morphism.Construct.Identity as Id
import Polynomial.Dwork
open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ; +_; -_; _*_; _-_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst₂)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.GhostLift using (ghost)
open import Arithmetic.IntegerFermat q pp using (p; fermat)
open import Arithmetic.WittGhostBridge using (ℤR; ^-zpow; N-eq; N-pw; ghost-bridge)
open import Polynomial.GhostLift ℤR using (_∣ᴬ_; N)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring ℤR) using (_^_)
private module D = Polynomial.Dwork ℤR (suc q) (λ a → a)
                     (Id.isRingHomomorphism (CommutativeRing.rawRing ℤR) refl)

private
  -- The two notations for divisibility.
  to : ∀ {d d′ x} → d ≡ d′ → d ∣ᴬ x → d′ ∣ x
  to {d} refl (k , e) = divides k (trans e (ZP.*-comm d k))

  from : ∀ {d d′ x} → d ≡ d′ → d′ ∣ x → d ∣ᴬ x
  from {d} refl (divides k e) = k , trans e (ZP.*-comm k d)

  frobenius : ∀ a → N (suc q) ∣ᴬ (a - a ^ p)
  frobenius a with fermat a
  ... | divides k e = from (N-eq (suc q) p) (divides (- k) (trans (cong (λ t → a - t) (^-zpow (suc q) a p))
          (trans (flip a _) (trans (cong (λ t → - t) e) (ZP.neg-distribˡ-* k (+ p))))))
    where flip : ∀ a b → a - b ≡ - (b - a)
          flip = solve-∀

  bridge = ghost-bridge (suc q)

open D.WithFrobenius frobenius using () renaming (module Construct to DConstruct; module Unique to DUnique;
  Dwork to Dworkᴬ; dwork-necessary to necessaryᴬ)

-- Dwork's congruences.
Dwork : (ℕ → ℤ) → Set
Dwork z = ∀ h → pw p (suc h) ∣ (z (suc h) - z h)

private
  Dwork⇒ : ∀ {z} → Dwork z → Dworkᴬ z
  Dwork⇒ dz h = from (N-pw (suc q) (suc h)) (dz h)

-- Ghost components satisfy them.
dwork-necessary : ∀ x g → pw p (suc g) ∣ (ghost p (suc g) x - ghost p g x)
dwork-necessary x g = subst₂ (λ a b → pw p (suc g) ∣ (a - b)) (bridge (suc g) x) (bridge g x)
  (to (N-pw (suc q) (suc g)) (necessaryᴬ x g))

ghost-Dwork : ∀ x → Dwork (λ m → ghost p m x)
ghost-Dwork = dwork-necessary

-- Sufficiency: coordinates with ghost components z, constructed by exact division.
module Construct (z : ℕ → ℤ) (dz : Dwork z) where
  private module C = DConstruct z (Dwork⇒ {z} dz)

  abstract
    coordinate : ℕ → ℤ
    coordinate = C.coordinate

    dwork-construct : ∀ m → ghost p m coordinate ≡ z m
    dwork-construct m = trans (sym (bridge m C.coordinate)) (C.dwork-construct m)

-- Ghost components determine integer coordinates.
ghost-injective : ∀ x y → (∀ m → ghost p m x ≡ ghost p m y) → ∀ i → x i ≡ y i
ghost-injective x y h = DUnique.ghost-injective cancel x y (λ m → trans (bridge m x) (trans (h m) (sym (bridge m y))))
  where
  cancel : ∀ a b → N (suc q) * a ≡ N (suc q) * b → a ≡ b
  cancel a b e = ZP.*-cancelˡ-≡ (+ p) a b (subst₂ (λ s t → s * a ≡ t * b) (N-eq (suc q) p) (N-eq (suc q) p) e)

-- The criterion: z is a sequence of ghost components of integer coordinates iff Dwork z.
dwork-iff : ∀ z → (Σ (ℕ → ℤ) (λ x → ∀ m → ghost p m x ≡ z m)) → Dwork z
dwork-iff z (x , hx) g = subst₂ (λ a b → pw p (suc g) ∣ (a - b)) (hx (suc g)) (hx g) (dwork-necessary x g)

dwork-complete : ∀ z → Dwork z → Σ (ℕ → ℤ) (λ x → ∀ m → ghost p m x ≡ z m)
dwork-complete z dz = Construct.coordinate z dz , Construct.dwork-construct z dz

-- Round trip: the coordinates recovered from the ghost components of x are x.
round-trip : ∀ x i → Construct.coordinate (λ m → ghost p m x) (ghost-Dwork x) i ≡ x i
round-trip x = ghost-injective _ x (Construct.dwork-construct (λ m → ghost p m x) (ghost-Dwork x))
