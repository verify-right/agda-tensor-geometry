{-# OPTIONS --safe --without-K #-}
-- Exact tensor ranks of the 2×2×2 XOR and diagonal tensors over F₂ (booleans with xor, ∧).
--
-- X(a,b,c) = 1 iff a ⊕ b ⊕ c = 0 (the multiplication tensor of the group algebra F₂[C₂]),
-- D(a,b,c) = 1 iff a = b = c (the unit tensor ⟨2⟩).
-- Results: rank X = 3 (`X-le-3`, `X-not-le-2`) and rank D = 2 (`D-le-2`, `D-not-le-1`).
-- The lower bound for X is a finite check over all 2¹² choices of two rank-one terms (`all-bool`, soundness by induction).
-- It is the finite form of the slice-pencil argument: the slices X(·,·,0) = I and X(·,·,1) = S would lie in a span of two
-- rank-one matrices, but span{I,S} = {0, I, S, I+S} contains only one nonzero rank-one matrix, I+S.
-- Definition of tensor rank: J. M. Landsberg, Tensors: Geometry and Applications, AMS 2012, §2.4.
-- An arithmetic certificate for one 2×2×2 tensor over one ring, not a statement about general tensors.
module Tensor.XorRankF2 where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _xor_; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (∃; _,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)

F2 : Set
F2 = Bool

Tensor : Set
Tensor = Bool → Bool → Bool → F2

X D : Tensor
X a b c = not (a xor (b xor c))
D a b c = (a ∧ b ∧ c) xor (not a ∧ not b ∧ not c)

Vec₂ : Set
Vec₂ = Bool → F2

term : Vec₂ → Vec₂ → Vec₂ → Tensor
term u v w a b c = u a ∧ v b ∧ w c

-- At most one, two, three rank-one terms (zero terms are allowed, so these are upper bounds on rank).
Dec1 Dec2 Dec3 : Tensor → Set
Dec1 T = ∃ λ u → ∃ λ v → ∃ λ w → ∀ a b c → T a b c ≡ term u v w a b c
Dec2 T = ∃ λ u₁ → ∃ λ v₁ → ∃ λ w₁ → ∃ λ u₂ → ∃ λ v₂ → ∃ λ w₂ →
  ∀ a b c → T a b c ≡ term u₁ v₁ w₁ a b c xor term u₂ v₂ w₂ a b c
Dec3 T = ∃ λ u₁ → ∃ λ v₁ → ∃ λ w₁ → ∃ λ u₂ → ∃ λ v₂ → ∃ λ w₂ → ∃ λ u₃ → ∃ λ v₃ → ∃ λ w₃ →
  ∀ a b c → T a b c ≡ (term u₁ v₁ w₁ a b c xor term u₂ v₂ w₂ a b c) xor term u₃ v₃ w₃ a b c

zero₂ : Vec₂
zero₂ _ = false

xor-false : ∀ x → x ≡ x xor false
xor-false true = refl
xor-false false = refl

Dec1⇒Dec2 : ∀ {T} → Dec1 T → Dec2 T
Dec1⇒Dec2 (u , v , w , h) = u , v , w , zero₂ , zero₂ , zero₂ ,
  λ a b c → trans (h a b c) (xor-false (term u v w a b c))

e₀ e₁ ones : Vec₂
e₀ = not
e₁ x = x
ones _ = true

-- X = e₀⊗e₀⊗1 + e₁⊗e₁⊗1 + 1⊗1⊗e₁, in characteristic 2 (Karatsuba for F₂[C₂]).
X-le-3 : Dec3 X
X-le-3 = e₀ , e₀ , ones , e₁ , e₁ , ones , ones , ones , e₁ ,
  λ { false false false → refl ; false false true → refl ; false true false → refl ; false true true → refl
    ; true false false → refl ; true false true → refl ; true true false → refl ; true true true → refl }

D-le-2 : Dec2 D
D-le-2 = e₀ , e₀ , e₀ , e₁ , e₁ , e₁ ,
  λ { false false false → refl ; false false true → refl ; false true false → refl ; false true true → refl
    ; true false false → refl ; true false true → refl ; true true false → refl ; true true true → refl }

------------------------------------------------------------------------
-- Finite quantification over booleans

all-bool : ∀ k → (Vec Bool k → Bool) → Bool
all-bool zero f = f []
all-bool (suc k) f = all-bool k (λ v → f (true ∷ v)) ∧ all-bool k (λ v → f (false ∷ v))

∧-left : ∀ {x y} → x ∧ y ≡ true → x ≡ true
∧-left {true} _ = refl

∧-right : ∀ {x y} → x ∧ y ≡ true → y ≡ true
∧-right {true} h = h

all-sound : ∀ k (f : Vec Bool k → Bool) → all-bool k f ≡ true → ∀ v → f v ≡ true
all-sound zero f h [] = h
all-sound (suc k) f h (true ∷ v) = all-sound k _ (∧-left h) v
all-sound (suc k) f h (false ∷ v) = all-sound k _ (∧-right h) v

eqb : Bool → Bool → Bool
eqb true y = y
eqb false y = not y

eqb-≡ : ∀ {x y} → x ≡ y → eqb x y ≡ true
eqb-≡ {true} refl = refl
eqb-≡ {false} refl = refl

∧-intro : ∀ {x y} → x ≡ true → y ≡ true → x ∧ y ≡ true
∧-intro refl h = h

-- A vector of F₂² from its two coordinates.
pair : Bool → Bool → Vec₂
pair p q a = if a then q else p

-- All eight entries of a sum of two rank-one terms agree with X.
check : (p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ p₁₁ p₁₂ : Bool) → Bool
check p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ p₁₁ p₁₂ = all8 (λ a b c → eqb (X a b c) (t a b c))
  where
  t : Tensor
  t a b c = term (pair p₁ p₂) (pair p₃ p₄) (pair p₅ p₆) a b c xor term (pair p₇ p₈) (pair p₉ p₁₀) (pair p₁₁ p₁₂) a b c
  all8 : Tensor → Bool
  all8 f = f false false false ∧ f false false true ∧ f false true false ∧ f false true true
         ∧ f true false false ∧ f true false true ∧ f true true false ∧ f true true true

unpack : Vec Bool 12 → Bool
unpack (p₁ ∷ p₂ ∷ p₃ ∷ p₄ ∷ p₅ ∷ p₆ ∷ p₇ ∷ p₈ ∷ p₉ ∷ p₁₀ ∷ p₁₁ ∷ p₁₂ ∷ []) = not (check p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ p₁₁ p₁₂)

-- The check fails for every assignment: 4096 cases, by computation.
none-fits : all-bool 12 unpack ≡ true
none-fits = refl

not-true : ∀ {x} → not x ≡ true → x ≡ false
not-true {false} _ = refl

X-not-le-2 : Dec2 X → ⊥
X-not-le-2 (u₁ , v₁ , w₁ , u₂ , v₂ , w₂ , h) with
  all-sound 12 unpack none-fits (u₁ false ∷ u₁ true ∷ v₁ false ∷ v₁ true ∷ w₁ false ∷ w₁ true ∷ u₂ false ∷ u₂ true ∷ v₂ false ∷ v₂ true ∷ w₂ false ∷ w₂ true ∷ [])
... | bad = contradiction (not-true bad) good
  where
  open import Data.Empty using (⊥-elim)
  good : check (u₁ false) (u₁ true) (v₁ false) (v₁ true) (w₁ false) (w₁ true) (u₂ false) (u₂ true) (v₂ false) (v₂ true) (w₂ false) (w₂ true) ≡ true
  good = ∧-intro (eqb-≡ (h false false false)) (∧-intro (eqb-≡ (h false false true)) (∧-intro (eqb-≡ (h false true false))
    (∧-intro (eqb-≡ (h false true true)) (∧-intro (eqb-≡ (h true false false)) (∧-intro (eqb-≡ (h true false true))
      (∧-intro (eqb-≡ (h true true false)) (eqb-≡ (h true true true))))))))
  contradiction : ∀ {x} → x ≡ false → x ≡ true → ⊥
  contradiction refl ()

-- D is not a rank-one tensor: all 2⁶ choices of one rank-one term fail.
check₁ : Bool → Bool → Bool → Bool → Bool → Bool → Bool
check₁ p₁ p₂ p₃ p₄ p₅ p₆ = all8 (λ a b c → eqb (D a b c) (term (pair p₁ p₂) (pair p₃ p₄) (pair p₅ p₆) a b c))
  where
  all8 : Tensor → Bool
  all8 f = f false false false ∧ f false false true ∧ f false true false ∧ f false true true
         ∧ f true false false ∧ f true false true ∧ f true true false ∧ f true true true

unpack₁ : Vec Bool 6 → Bool
unpack₁ (p₁ ∷ p₂ ∷ p₃ ∷ p₄ ∷ p₅ ∷ p₆ ∷ []) = not (check₁ p₁ p₂ p₃ p₄ p₅ p₆)

none-fits₁ : all-bool 6 unpack₁ ≡ true
none-fits₁ = refl

D-not-le-1 : Dec1 D → ⊥
D-not-le-1 (u , v , w , h) = contradiction (not-true bad) good
  where
  bad = all-sound 6 unpack₁ none-fits₁ (u false ∷ u true ∷ v false ∷ v true ∷ w false ∷ w true ∷ [])
  good : check₁ (u false) (u true) (v false) (v true) (w false) (w true) ≡ true
  good = ∧-intro (eqb-≡ (h false false false)) (∧-intro (eqb-≡ (h false false true)) (∧-intro (eqb-≡ (h false true false))
    (∧-intro (eqb-≡ (h false true true)) (∧-intro (eqb-≡ (h true false false)) (∧-intro (eqb-≡ (h true false true))
      (∧-intro (eqb-≡ (h true true false)) (eqb-≡ (h true true true))))))))
  contradiction : ∀ {x} → x ≡ false → x ≡ true → ⊥
  contradiction refl ()
