{-# OPTIONS --safe --without-K #-}
-- Continuity of the type-class size under unit moves of counts.
--
-- Let pp m = ∏ₓ m x ^ m x (so N^N / pp m ≈ exp(N · H(m/N))).  A unit move shifts one count from a letter x
-- to a letter y.  Statement (`move-bound`): pp m′ ≤ (m y + 1)² · pp m.  By `moves-bound`, t moves each at a letter
-- with count below B give pp m″ ≤ (B²)^t · pp m.  Hence |N·H(m/N) − N·H(m″/N)| ≤ 2 t log B (nats), the elementary
-- modulus needed to replace a marginal by a nearby rational grid point.
--
-- Proof idea.  Only the factors at x and y change.  At x, p^p ≤ (p+1)^(p+1).  At y, (n+1)^(n+1) ≤ (n+1)²·n^n,
-- which follows from (n+2)^n ≤ (n+1)^(n+1) (`pow-ineq`): integer AM–GM for one 1 and n copies of n+2, whose
-- sum is (n+1)².  The inequality (1+1/n)^n ≤ n+1 used here is weaker than the classical (1+1/n)^n < e.
module Arithmetic.EntropyMoves where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n; s≤s; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; replicate)
open import Function.Base using (_∘_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Data.Empty using (⊥-elim)
open import Arithmetic.EntropyGibbs
open import Arithmetic.EntropyDual using (Π-single; Π-mono)

------------------------------------------------------------------------
-- Two one-variable inequalities

sq : ∀ x → 1 + x * (2 + x) ≡ (1 + x) * (1 + x)
sq = solve-∀

two : ∀ x → 2 * (1 + x) ≡ (1 + x) + (1 + x)
two = solve-∀

-- (n+2)^n ≤ (n+1)^(n+1): AM–GM for one 1 and n copies of n+2, whose sum is (n+1)².
pow-ineq : ∀ p → suc (suc p) ^ p ≤ suc p ^ suc p
pow-ineq p = NP.*-cancelˡ-≤ (suc p ^ suc p) {{NP.m^n≢0 (suc p) (suc p)}}
  (NP.≤-trans (NP.≤-reflexive (cong (suc p ^ suc p *_) (sym pv))) (NP.≤-trans am (NP.≤-reflexive rhs)))
  where
  v : Vec ℕ (suc p)
  v = 1 ∷ replicate p (suc (suc p))
  am : suc p ^ suc p * PV (λ x → x) v ≤ SV (λ x → x) v ^ suc p
  am = amgm-V (λ x → x) v
  pv : PV (λ x → x) v ≡ suc (suc p) ^ p
  pv = trans (NP.*-identityˡ _) (PV-replicate (λ x → x) p (suc (suc p)))
  sv : SV (λ x → x) v ≡ suc p ^ 2
  sv = trans (cong (1 +_) (SV-replicate (λ x → x) p (suc (suc p)))) (trans (sq p) (cong (suc p *_) (sym (NP.*-identityʳ (suc p)))))
  rhs : SV (λ x → x) v ^ suc p ≡ suc p ^ suc p * suc p ^ suc p
  rhs = trans (cong (_^ suc p) sv) (trans (NP.^-*-assoc (suc p) 2 (suc p))
          (trans (cong (suc p ^_) (two p)) (NP.^-distribˡ-+-* (suc p) (suc p) (suc p))))

-- (n+1)^(n+1) ≤ (n+1)² · n^n
up-ineq : ∀ n → suc n ^ suc n ≤ suc n * suc n * n ^ n
up-ineq zero = NP.≤-refl
up-ineq (suc p) = NP.≤-trans (NP.*-monoʳ-≤ (suc (suc p)) (NP.*-monoʳ-≤ (suc (suc p)) (pow-ineq p)))
  (NP.≤-reflexive (sym (NP.*-assoc (suc (suc p)) (suc (suc p)) (suc p ^ suc p))))

-- (n)^n ≤ (n+1)^(n+1)·… : decreasing a count never increases n^n beyond the old value
down-ineq : ∀ p → p ^ p ≤ suc p ^ suc p
down-ineq p = NP.≤-trans (NP.^-monoˡ-≤ p (NP.n≤1+n p)) (NP.m≤n*m (suc p ^ p) (suc p))

------------------------------------------------------------------------
-- Splitting off one factor of a product over Fin

open import Relation.Nullary.Decidable using (⌊_⌋)
open import Data.Bool.Base using (if_then_else_)

rest : ∀ {a} → (Fin a → ℕ) → Fin a → Fin a → ℕ
rest f x z = if ⌊ z ≟ x ⌋ then 1 else f z

only : ∀ {a} → (Fin a → ℕ) → Fin a → Fin a → ℕ
only f x z = if ⌊ z ≟ x ⌋ then f x else 1

only-self : ∀ {a} (f : Fin a → ℕ) (x : Fin a) → only f x x ≡ f x
only-self f x with x ≟ x
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

only-other : ∀ {a} (f : Fin a → ℕ) (x z : Fin a) → z ≢ x → only f x z ≡ 1
only-other f x z ne with z ≟ x
... | yes e = ⊥-elim (ne e)
... | no _ = refl

rest-other : ∀ {a} (f : Fin a → ℕ) (x z : Fin a) → z ≢ x → rest f x z ≡ f z
rest-other f x z ne with z ≟ x
... | yes e = ⊥-elim (ne e)
... | no _ = refl

rest-self : ∀ {a} (f : Fin a → ℕ) (x z : Fin a) → z ≡ x → rest f x z ≡ 1
rest-self f x z e with z ≟ x
... | yes _ = refl
... | no ne = ⊥-elim (ne e)

Π-split : ∀ {a} (f : Fin a → ℕ) (x : Fin a) → Π f ≡ f x * Π (rest f x)
Π-split f x = trans (Π-cong pt)
  (trans (Π-mul (only f x) (rest f x))
    (cong₂ _*_ (trans (Π-single (only f x) x (λ z ne → only-other f x z ne)) (only-self f x)) refl))
  where
  pt : ∀ z → f z ≡ only f x z * rest f x z
  pt z with z ≟ x
  ... | yes e = trans (cong f e) (sym (NP.*-identityʳ (f x)))
  ... | no _ = sym (NP.*-identityˡ (f z))

------------------------------------------------------------------------
-- One unit move

pp : ∀ {d} → (Fin d → ℕ) → ℕ
pp m = Π (λ z → m z ^ m z)

record Move {d} (m m′ : Fin d → ℕ) : Set where
  field
    x y : Fin d
    x≢y : x ≢ y
    p : ℕ
    mx : m x ≡ suc p
    mx′ : m′ x ≡ p
    my′ : m′ y ≡ suc (m y)
    same : ∀ z → z ≢ x → z ≢ y → m′ z ≡ m z

combine : ∀ a a′ b b′ s R → a′ ≤ a → b′ ≤ s * b → a′ * (b′ * R) ≤ s * (a * (b * R))
combine a a′ b b′ s R ha hb = NP.≤-trans (NP.*-mono-≤ ha (NP.*-monoˡ-≤ R hb)) (NP.≤-reflexive (arr a s b R))
  where
  arr : ∀ a s b R → a * (s * b * R) ≡ s * (a * (b * R))
  arr = solve-∀

rest-cong : ∀ {d} (f g : Fin d → ℕ) (x z : Fin d) → (z ≢ x → f z ≡ g z) → rest f x z ≡ rest g x z
rest-cong f g x z h with z ≟ x
... | yes _ = refl
... | no ne = h ne

rest2 : ∀ {d} (f g : Fin d → ℕ) (x y : Fin d) → (∀ z → z ≢ x → z ≢ y → f z ≡ g z)
  → ∀ z → rest (rest f x) y z ≡ rest (rest g x) y z
rest2 f g x y h z = rest-cong (rest f x) (rest g x) y z (λ ney →
  rest-cong f g x z (λ nex → h z nex ney))

-- Moving one unit changes ∏ m^m by at most the factor (m y + 1)².
move-bound : ∀ {d} {m m′ : Fin d → ℕ} (mv : Move m m′)
  → pp m′ ≤ (suc (m (Move.y mv)) * suc (m (Move.y mv))) * pp m
move-bound {d} {m} {m′} mv = NP.≤-trans (NP.≤-reflexive e′)
  (NP.≤-trans (combine (f x) (f′ x) (f y) (f′ y) (suc (m y) * suc (m y)) R ha hb) (NP.≤-reflexive (cong (suc (m y) * suc (m y) *_) (sym e))))
  where
  open Move mv
  f f′ : Fin d → ℕ
  f z = m z ^ m z
  f′ z = m′ z ^ m′ z
  y≢x : y ≢ x
  y≢x e = x≢y (sym e)
  R : ℕ
  R = Π (rest (rest f x) y)
  split : ∀ g → Π g ≡ g x * (g y * Π (rest (rest g x) y))
  split g = trans (Π-split g x) (cong (g x *_) (trans (Π-split (rest g x) y) (cong (_* Π (rest (rest g x) y)) (rest-other g x y y≢x))))
  e : pp m ≡ f x * (f y * R)
  e = split f
  e′ : pp m′ ≡ f′ x * (f′ y * R)
  e′ = trans (split f′) (cong (λ r → f′ x * (f′ y * r))
         (sym (Π-cong (rest2 f f′ x y (λ z a b → cong₂ _^_ (sym (same z a b)) (sym (same z a b)))))))
  ha : f′ x ≤ f x
  ha = NP.≤-trans (NP.≤-reflexive (cong₂ _^_ mx′ mx′))
         (NP.≤-trans (down-ineq p) (NP.≤-reflexive (sym (cong₂ _^_ mx mx))))
  hb : f′ y ≤ suc (m y) * suc (m y) * f y
  hb = NP.≤-trans (NP.≤-reflexive (cong₂ _^_ my′ my′)) (up-ineq (m y))

-- A chain of t unit moves, each at a letter whose count is below B.
data Moves (B : ℕ) {d : ℕ} : ℕ → (Fin d → ℕ) → (Fin d → ℕ) → Set where
  done : ∀ {m} → Moves B 0 m m
  step : ∀ {t} {m m′ m″} (mv : Move m m′) → suc (m (Move.y mv)) ≤ B → Moves B t m′ m″ → Moves B (suc t) m m″

-- t unit moves change ∏ m^m by at most the factor (B²)^t.
moves-bound : ∀ {B d t} {m m″ : Fin d → ℕ} → Moves B t m m″ → pp m″ ≤ (B * B) ^ t * pp m
moves-bound done = NP.≤-reflexive (sym (NP.*-identityˡ _))
moves-bound {B} {d} (step {t} {m} {m′} {m″} mv h rest-moves) =
  NP.≤-trans (moves-bound rest-moves)
    (NP.≤-trans (NP.*-monoʳ-≤ ((B * B) ^ t) (NP.≤-trans (move-bound mv) (NP.*-monoˡ-≤ (pp m) (NP.*-mono-≤ h h))))
      (NP.≤-reflexive (arr ((B * B) ^ t) (B * B) (pp m))))
  where
  arr : ∀ u v w → u * (v * w) ≡ v * u * w
  arr = solve-∀
