{-# OPTIONS --safe --without-K #-}
-- Regression model for `Arithmetic.IrreducibleSemistable`: S₃ acting on the A₂ lattice.
--
-- A₂ has Gram matrix [[2,-1],[-1,2]], covolume² 3. S₃ = W(A₂) acts by isometries and permutes the three root lines
-- (D = 2 each). The model family `Sub` is {0, E, three root lines}. The lines are permuted transitively, so the
-- only invariant members are 0 and E: the action is irreducible on the model. Slopes (multiplicative order):
-- a root line has 3¹ ≤ 2² false in the direction "E ≼ line", so E is the first HN step and E is semistable.
-- The model is a finite regression test, not a classification of all saturated sublattices of A₂.
--
-- The second model is the lattice ℤ² with Gram matrix diag(4,1) (covolume² 4) and the shear e₁ ↦ e₁ + e₂, which is
-- not an isometry. The invariant line ℤe₂ has D = 1 and 4¹ ≤ 1² fails, so it destabilises: the lattice is not
-- semistable, and the irreducibility hypothesis fails (the line is invariant and proper). Isometry cannot be dropped:
-- the family sees the shear only through its invariant members.
module Arithmetic.IrreducibleSemistableExample where

open import Data.Nat.Base using (ℕ; zero; suc; _^_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (_≤?_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Decidable using (True; False; toWitness; toWitnessFalse)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst₂)
open import Arithmetic.EuclideanSlope using (module Semistability)
open import Arithmetic.IrreducibleSemistable

dec : ∀ {m n} {p : True (m ≤? n)} → m ≤ n
dec {p = p} = toWitness p

¬dec : ∀ {m n} {p : False (m ≤? n)} → ¬ (m ≤ n)
¬dec {p = p} = toWitnessFalse p

data S₃ : Set where e r r² s₀ s₁ s₂ : S₃

data Sub : Set where bot top l₀ l₁ l₂ : Sub

rk D : Sub → ℕ
rk bot = 0
rk top = 2
rk _ = 1
D bot = 1
D top = 3
D _ = 2

act : S₃ → Sub → Sub
act e bot = bot
act e top = top
act e l₀ = l₀
act e l₁ = l₁
act e l₂ = l₂
act r bot = bot
act r top = top
act r l₀ = l₁
act r l₁ = l₂
act r l₂ = l₀
act r² bot = bot
act r² top = top
act r² l₀ = l₂
act r² l₁ = l₀
act r² l₂ = l₁
act s₀ bot = bot
act s₀ top = top
act s₀ l₀ = l₀
act s₀ l₁ = l₂
act s₀ l₂ = l₁
act s₁ bot = bot
act s₁ top = top
act s₁ l₀ = l₂
act s₁ l₁ = l₁
act s₁ l₂ = l₀
act s₂ bot = bot
act s₂ top = top
act s₂ l₀ = l₁
act s₂ l₁ = l₀
act s₂ l₂ = l₂

inv : S₃ → S₃
inv e = e
inv r = r²
inv r² = r
inv s₀ = s₀
inv s₁ = s₁
inv s₂ = s₂

act-inv : ∀ g F → act g (act (inv g) F) ≡ F
act-inv e bot = refl
act-inv e top = refl
act-inv e l₀ = refl
act-inv e l₁ = refl
act-inv e l₂ = refl
act-inv r bot = refl
act-inv r top = refl
act-inv r l₀ = refl
act-inv r l₁ = refl
act-inv r l₂ = refl
act-inv r² bot = refl
act-inv r² top = refl
act-inv r² l₀ = refl
act-inv r² l₁ = refl
act-inv r² l₂ = refl
act-inv s₀ bot = refl
act-inv s₀ top = refl
act-inv s₀ l₀ = refl
act-inv s₀ l₁ = refl
act-inv s₀ l₂ = refl
act-inv s₁ bot = refl
act-inv s₁ top = refl
act-inv s₁ l₀ = refl
act-inv s₁ l₁ = refl
act-inv s₁ l₂ = refl
act-inv s₂ bot = refl
act-inv s₂ top = refl
act-inv s₂ l₀ = refl
act-inv s₂ l₁ = refl
act-inv s₂ l₂ = refl

rk-act : ∀ g F → rk (act g F) ≡ rk F
rk-act e bot = refl
rk-act e top = refl
rk-act e l₀ = refl
rk-act e l₁ = refl
rk-act e l₂ = refl
rk-act r bot = refl
rk-act r top = refl
rk-act r l₀ = refl
rk-act r l₁ = refl
rk-act r l₂ = refl
rk-act r² bot = refl
rk-act r² top = refl
rk-act r² l₀ = refl
rk-act r² l₁ = refl
rk-act r² l₂ = refl
rk-act s₀ bot = refl
rk-act s₀ top = refl
rk-act s₀ l₀ = refl
rk-act s₀ l₁ = refl
rk-act s₀ l₂ = refl
rk-act s₁ bot = refl
rk-act s₁ top = refl
rk-act s₁ l₀ = refl
rk-act s₁ l₁ = refl
rk-act s₁ l₂ = refl
rk-act s₂ bot = refl
rk-act s₂ top = refl
rk-act s₂ l₀ = refl
rk-act s₂ l₁ = refl
rk-act s₂ l₂ = refl

D-act : ∀ g F → D (act g F) ≡ D F
D-act e bot = refl
D-act e top = refl
D-act e l₀ = refl
D-act e l₁ = refl
D-act e l₂ = refl
D-act r bot = refl
D-act r top = refl
D-act r l₀ = refl
D-act r l₁ = refl
D-act r l₂ = refl
D-act r² bot = refl
D-act r² top = refl
D-act r² l₀ = refl
D-act r² l₁ = refl
D-act r² l₂ = refl
D-act s₀ bot = refl
D-act s₀ top = refl
D-act s₀ l₀ = refl
D-act s₀ l₁ = refl
D-act s₀ l₂ = refl
D-act s₁ bot = refl
D-act s₁ top = refl
D-act s₁ l₀ = refl
D-act s₁ l₁ = refl
D-act s₁ l₂ = refl
D-act s₂ bot = refl
D-act s₂ top = refl
D-act s₂ l₀ = refl
D-act s₂ l₁ = refl
D-act s₂ l₂ = refl

A₂-action : IsometricAction S₃ rk D
A₂-action = record { act = act ; inv = inv ; act-inv = act-inv ; rk-act = rk-act ; D-act = D-act }

-- Only 0 and E are invariant.
irr : ∀ F → (∀ g → act g F ≡ F) → F ≡ bot ⊎ F ≡ top
irr bot _ = inj₁ refl
irr top _ = inj₂ refl
irr l₀ h with h r
... | ()
irr l₁ h with h r
... | ()
irr l₂ h with h r
... | ()

absurd : {A : Set} → ⊥ → A
absurd ()

-- E is the first HN step.
top-max : IsMax rk D top
top-max = dec , mx , rr
  where
  mx : ∀ F → 0 < rk F → _≼_ rk D F top
  mx bot ()
  mx top _ = dec
  mx l₀ _ = dec
  mx l₁ _ = dec
  mx l₂ _ = dec
  rr : ∀ F → 0 < rk F → _≼_ rk D top F → rk F ≤ rk top
  rr bot ()
  rr top _ _ = dec
  rr l₀ _ _ = dec
  rr l₁ _ _ = dec
  rr l₂ _ _ = dec

-- A root line is not maximal: E is strictly above it (4 ≤ 3 fails).
line-not-max : ∀ {F} → rk F ≡ 1 → D F ≡ 2 → ¬ IsMax rk D F
line-not-max {F} e1 d1 (_ , m , _) = ¬dec (subst₂ (λ a b → a ^ 2 ≤ 3 ^ b) d1 e1 (m top dec))

HN-unique : HNUnique rk D
HN-unique {bot} (() , _)
HN-unique {top} {top} _ _ = refl
HN-unique {top} {bot} _ (() , _)
HN-unique {top} {l₀} _ y = absurd (line-not-max {l₀} refl refl y)
HN-unique {top} {l₁} _ y = absurd (line-not-max {l₁} refl refl y)
HN-unique {top} {l₂} _ y = absurd (line-not-max {l₂} refl refl y)
HN-unique {l₀} x _ = absurd (line-not-max {l₀} refl refl x)
HN-unique {l₁} x _ = absurd (line-not-max {l₁} refl refl x)
HN-unique {l₂} x _ = absurd (line-not-max {l₂} refl refl x)

D-pos : ∀ F → 0 < D F
D-pos bot = dec
D-pos top = dec
D-pos l₀ = dec
D-pos l₁ = dec
D-pos l₂ = dec

-- Semistability of A₂ (relative to the model family) from the abstract theorem.
A₂-semistable : Semistability.Semistable 2 3 rk D
A₂-semistable = irreducible⇒semistable {G = S₃} {Sub} {rk} {D} A₂-action top bot 2 3 refl refl refl D-pos HN-unique irr {top} top-max

------------------------------------------------------------------------
-- Non-isometric model: diag(4,1) with the shear. Members: 0, E, the line ℤe₂.

data Sub′ : Set where bot′ top′ L : Sub′

rk′ D′ : Sub′ → ℕ
rk′ bot′ = 0
rk′ top′ = 2
rk′ L = 1
D′ bot′ = 1
D′ top′ = 4
D′ L = 1

-- the line ℤe₂ is invariant, proper, and destabilising
L-fixed : ∀ {G : Set} (act : G → Sub′ → Sub′) → (∀ g → act g L ≡ L) → ¬ (L ≡ bot′) × ¬ (L ≡ top′)
L-fixed _ _ = (λ ()) , (λ ())

not-semistable : ¬ Semistability.Semistable 2 4 rk′ D′
not-semistable ss = ¬dec (ss L)
