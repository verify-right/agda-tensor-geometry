{-# OPTIONS --safe --without-K #-}
-- The monoid ring ℤ[Perm] of the endofunctions of ℕ (containing ℤ[S_n]) and its action on free ℤ-modules.
--
-- Setting. Perm = ℕ → ℕ is a monoid under composition, and permutations are compared pointwise (`_≈_`, no
-- function extensionality). An element of ℤ[Perm] is a finite formal sum Σ cᵢ·gᵢ, stored as a list of pairs
-- (cᵢ , gᵢ). Lists are not canonical: [(1,g),(1,g)] and [(2,g)] are different lists, and g, g' with g ≈ g' are
-- different list entries. Two sums are therefore compared by their values under every ℤ-valued function φ on
-- Perm that respects ≈:
--     x ≃ y  :⇔  ∀ φ respecting ≈,  Σ_{(c,g)∈x} c·φ(g) = Σ_{(c,g)∈y} c·φ(g).
-- This is the free abelian group on the setoid (Perm, ≈), without a quotient type: the formal sums that
-- have the same coefficient at every ≈-class are exactly those with equal values under all such φ.
--
-- Results (all constructive, no postulates; all laws are for ≃):
--   * `Eq-isAbelianGroup`: (ℤ[Perm], ++, [], negation) is an abelian group.
--   * `bil f x y`: the bilinear extension of f : A → B → C to formal sums; `eval-bil` is its defining formula
--       Σ φ(bil f x y) = Σ_{(c,a)∈x} c · Σ_{(d,b)∈y} d · φ(f a b).
--   * `isRing`: convolution product `x ⊛ y = bil _∙_ x y` and unit [(1,id)] make ℤ[Perm] a ring.
--   * module `Action`: if Perm acts on a set X (up to a relation RX), then ℤ[Perm] acts on ℤ[X] by
--     `x • m = bil act x m`, with `•-assoc : (x ⊛ y) • m ≃ x • (y • m)`, `•-id`, and both distributive laws.
--     The ring is the instance X = Perm, act = _∙_ (the regular module).
-- Sources: the group algebra and its modules as in James–Kerber, The Representation Theory of the Symmetric
-- Group (1981), §1.3; Sagan, The Symmetric Group (2nd ed., GTM 203), §1.4 and §2.1.
-- Not here: restriction to bijections of {0..n-1} (supports are not constrained to S_n), and the identification
-- with the Specht-module lattice of the library (`reports/S8-groupalg-blocker.md`).
module Arithmetic.PermGroupAlgebra where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_; -_; _+_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Solver
open +-*-Solver
open import Data.List.Base using (List; []; _∷_; _++_)
import Data.List.Properties as L
open import Data.Product.Base using (_×_; _,_)
open import Function.Base using (id)
open import Algebra.Structures using (IsMagma; IsSemigroup; IsMonoid; IsGroup; IsAbelianGroup; IsRing)
open import Algebra.Definitions using (Identity)
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Binary.PropositionalEquality

------------------------------------------------------------------------
-- Formal sums and their evaluation

Elt : Set → Set
Elt A = List (ℤ × A)

eval : {A : Set} → (A → ℤ) → Elt A → ℤ
eval φ [] = + 0
eval φ ((c , a) ∷ x) = c * φ a + eval φ x

-- φ respects the relation R
Inv : {A : Set} → (A → A → Set) → (A → ℤ) → Set
Inv R φ = ∀ {a b} → R a b → φ a ≡ φ b

-- equality of formal sums relative to the relation R on the basis
Eq : {A : Set} → (A → A → Set) → Elt A → Elt A → Set
Eq R x y = ∀ φ → Inv R φ → eval φ x ≡ eval φ y

negE : {A : Set} → Elt A → Elt A
negE [] = []
negE ((c , a) ∷ x) = (- c , a) ∷ negE x

-- c · (the sum with every basis element renamed by k)
scaleMap : {B C : Set} → ℤ → (B → C) → Elt B → Elt C
scaleMap c k [] = []
scaleMap c k ((d , b) ∷ y) = (c * d , k b) ∷ scaleMap c k y

-- bilinear extension of f
bil : {A B C : Set} → (A → B → C) → Elt A → Elt B → Elt C
bil f [] y = []
bil f ((c , a) ∷ x) y = scaleMap c (f a) y ++ bil f x y

------------------------------------------------------------------------
-- Evaluation is additive, linear in φ, and compatible with bil

module _ {A : Set} where

  eval-++ : (φ : A → ℤ) (x y : Elt A) → eval φ (x ++ y) ≡ eval φ x + eval φ y
  eval-++ φ [] y = sym (Z.+-identityˡ _)
  eval-++ φ ((c , a) ∷ x) y = trans (cong (λ z → c * φ a + z) (eval-++ φ x y)) (sym (Z.+-assoc (c * φ a) (eval φ x) (eval φ y)))

  eval-ext : {φ ψ : A → ℤ} → (∀ a → φ a ≡ ψ a) → ∀ x → eval φ x ≡ eval ψ x
  eval-ext e [] = refl
  eval-ext e ((c , a) ∷ x) = cong₂ _+_ (cong (c *_) (e a)) (eval-ext e x)

  eval-+ : (φ ψ : A → ℤ) (x : Elt A) → eval (λ a → φ a + ψ a) x ≡ eval φ x + eval ψ x
  eval-+ φ ψ [] = refl
  eval-+ φ ψ ((c , a) ∷ x) =
    trans (cong (λ z → c * (φ a + ψ a) + z) (eval-+ φ ψ x))
      (solve 5 (λ c p q e f → c :* (p :+ q) :+ (e :+ f) := (c :* p :+ e) :+ (c :* q :+ f))
        refl c (φ a) (ψ a) (eval φ x) (eval ψ x))

  eval-neg : (φ : A → ℤ) (x : Elt A) → eval φ (negE x) ≡ - eval φ x
  eval-neg φ [] = refl
  eval-neg φ ((c , a) ∷ x) =
    trans (cong (λ z → - c * φ a + z) (eval-neg φ x))
      (solve 3 (λ c p e → (:- c) :* p :+ (:- e) := :- (c :* p :+ e)) refl c (φ a) (eval φ x))

module _ {B C : Set} where

  eval-scaleMap : (φ : C → ℤ) (c : ℤ) (k : B → C) (y : Elt B) →
    eval φ (scaleMap c k y) ≡ c * eval (λ b → φ (k b)) y
  eval-scaleMap φ c k [] = sym (Z.*-zeroʳ c)
  eval-scaleMap φ c k ((d , b) ∷ y) =
    trans (cong (λ z → c * d * φ (k b) + z) (eval-scaleMap φ c k y))
      (solve 4 (λ c d p e → c :* d :* p :+ c :* e := c :* (d :* p :+ e)) refl c d (φ (k b)) (eval (λ b' → φ (k b')) y))

module _ {A B C : Set} where

  eval-bil : (f : A → B → C) (φ : C → ℤ) (x : Elt A) (y : Elt B) →
    eval φ (bil f x y) ≡ eval (λ a → eval (λ b → φ (f a b)) y) x
  eval-bil f φ [] y = refl
  eval-bil f φ ((c , a) ∷ x) y =
    trans (eval-++ φ (scaleMap c (f a) y) (bil f x y))
      (cong₂ _+_ (eval-scaleMap φ c (f a) y) (eval-bil f φ x y))

  bil-++ˡ : (f : A → B → C) (x x' : Elt A) (y : Elt B) → bil f (x ++ x') y ≡ bil f x y ++ bil f x' y
  bil-++ˡ f [] x' y = refl
  bil-++ˡ f ((c , a) ∷ x) x' y = trans (cong (λ z → scaleMap c (f a) y ++ z) (bil-++ˡ f x x' y)) (sym (L.++-assoc (scaleMap c (f a) y) (bil f x y) (bil f x' y)))

  bil-[]ʳ : (f : A → B → C) (x : Elt A) → bil f x [] ≡ []
  bil-[]ʳ f [] = refl
  bil-[]ʳ f (_ ∷ x) = bil-[]ʳ f x

------------------------------------------------------------------------
-- The additive group

module AdditiveGroup {A : Set} (R : A → A → Set) where

  _≃_ : Elt A → Elt A → Set
  _≃_ = Eq R

  ≃-isEquivalence : IsEquivalence _≃_
  ≃-isEquivalence = record
    { refl = λ _ _ → refl
    ; sym = λ p φ i → sym (p φ i)
    ; trans = λ p q φ i → trans (p φ i) (q φ i)
    }

  ++-cong : ∀ {x x' y y'} → x ≃ x' → y ≃ y' → (x ++ y) ≃ (x' ++ y')
  ++-cong {x} {x'} {y} {y'} ex ey φ i =
    trans (eval-++ φ x y) (trans (cong₂ _+_ (ex φ i) (ey φ i)) (sym (eval-++ φ x' y')))

  ++-assoc : ∀ x y z → ((x ++ y) ++ z) ≃ (x ++ (y ++ z))
  ++-assoc x y z φ i = trans (eval-++ φ (x ++ y) z)
    (trans (cong (λ w → w + eval φ z) (eval-++ φ x y))
      (trans (Z.+-assoc (eval φ x) (eval φ y) (eval φ z)) (trans (cong (λ w → eval φ x + w) (sym (eval-++ φ y z))) (sym (eval-++ φ x (y ++ z))))))

  ++-comm : ∀ x y → (x ++ y) ≃ (y ++ x)
  ++-comm x y φ i = trans (eval-++ φ x y) (trans (Z.+-comm (eval φ x) (eval φ y)) (sym (eval-++ φ y x)))

  ++-identity : Identity _≃_ [] _++_
  ++-identity = (λ x φ i → refl) , (λ x φ i → cong (eval φ) (L.++-identityʳ x))

  negE-cong : ∀ {x y} → x ≃ y → negE x ≃ negE y
  negE-cong {x} {y} e φ i = trans (eval-neg φ x) (trans (cong -_ (e φ i)) (sym (eval-neg φ y)))

  inverse : ∀ x → (negE x ++ x) ≃ [] × (x ++ negE x) ≃ []
  inverse x = (λ φ i → trans (eval-++ φ (negE x) x) (trans (cong (λ w → w + eval φ x) (eval-neg φ x)) (Z.+-inverseˡ (eval φ x))))
            , (λ φ i → trans (eval-++ φ x (negE x)) (trans (cong (λ w → eval φ x + w) (eval-neg φ x)) (Z.+-inverseʳ (eval φ x))))

  Eq-isAbelianGroup : IsAbelianGroup _≃_ _++_ [] negE
  Eq-isAbelianGroup = record
    { isGroup = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record { isEquivalence = ≃-isEquivalence ; ∙-cong = λ {x} {x'} {y} {y'} → ++-cong {x} {x'} {y} {y'} }
          ; assoc = ++-assoc }
        ; identity = ++-identity }
      ; inverse = (λ x → proj₁' (inverse x)) , (λ x → proj₂' (inverse x))
      ; ⁻¹-cong = λ {x} {y} → negE-cong {x} {y} }
    ; comm = ++-comm }
    where
    proj₁' : ∀ {P Q : Set} → P × Q → P
    proj₁' (p , _) = p
    proj₂' : ∀ {P Q : Set} → P × Q → Q
    proj₂' (_ , q) = q

------------------------------------------------------------------------
-- Endofunctions of ℕ, compared pointwise

Perm : Set
Perm = ℕ → ℕ

_≈_ : Perm → Perm → Set
f ≈ g = ∀ x → f x ≡ g x

infixr 9 _∙_
_∙_ : Perm → Perm → Perm
(g ∙ h) x = g (h x)

≈-refl : ∀ {g} → g ≈ g
≈-refl _ = refl

------------------------------------------------------------------------
-- Action of ℤ[Perm] on ℤ[X]

module Action {X : Set} (RX : X → X → Set) (reflX : ∀ t → RX t t)
  (act : Perm → X → X)
  (act-cong : ∀ {g g' t t'} → g ≈ g' → RX t t' → RX (act g t) (act g' t'))
  (act-id : ∀ t → RX (act id t) t)
  (act-∘ : ∀ g h t → RX (act (g ∙ h) t) (act g (act h t))) where

  infixr 7 _⊛_ _•_

  _⊛_ : Elt Perm → Elt Perm → Elt Perm
  _⊛_ = bil _∙_

  _•_ : Elt Perm → Elt X → Elt X
  _•_ = bil act

  one : Elt Perm
  one = (+ 1 , id) ∷ []

  •-cong : ∀ {x x' m m'} → Eq _≈_ x x' → Eq RX m m' → Eq RX (x • m) (x' • m')
  •-cong {x} {x'} {m} {m'} ex em φ i =
    trans (eval-bil act φ x m)
      (trans (ex (λ g → eval (λ t → φ (act g t)) m) (λ g≈g' → eval-ext (λ t → i (act-cong g≈g' (reflX t))) m))
        (trans (eval-ext (λ g → em (λ t → φ (act g t)) (λ r → i (act-cong ≈-refl r))) x')
          (sym (eval-bil act φ x' m'))))

  •-assoc : ∀ x y m → Eq RX ((x ⊛ y) • m) (x • (y • m))
  •-assoc x y m φ i =
    trans (eval-bil act φ (x ⊛ y) m)
      (trans (eval-bil _∙_ (λ k → eval (λ t → φ (act k t)) m) x y)
        (trans (eval-ext (λ g → eval-ext (λ h → eval-ext (λ t → i (act-∘ g h t)) m) y) x)
          (trans (eval-ext (λ g → sym (eval-bil act (λ u → φ (act g u)) y m)) x)
            (sym (eval-bil act φ x (y • m))))))

  •-id : ∀ m → Eq RX (one • m) m
  •-id m φ i =
    trans (eval-bil act φ one m)
      (trans (cong (λ w → w + + 0) (Z.*-identityˡ (eval (λ t → φ (act id t)) m)))
        (trans (Z.+-identityʳ (eval (λ t → φ (act id t)) m)) (eval-ext (λ t → i (act-id t)) m)))

  •-distribˡ : ∀ x m n → Eq RX (x • (m ++ n)) ((x • m) ++ (x • n))
  •-distribˡ x m n φ i =
    trans (eval-bil act φ x (m ++ n))
      (trans (eval-ext (λ g → eval-++ (λ t → φ (act g t)) m n) x)
        (trans (eval-+ (λ g → eval (λ t → φ (act g t)) m) (λ g → eval (λ t → φ (act g t)) n) x)
          (trans (sym (cong₂ _+_ (eval-bil act φ x m) (eval-bil act φ x n)))
            (sym (eval-++ φ (x • m) (x • n))))))

  •-distribʳ : ∀ x x' m → Eq RX ((x ++ x') • m) ((x • m) ++ (x' • m))
  •-distribʳ x x' m φ i = subst (λ z → eval φ (bil act (x ++ x') m) ≡ eval φ z) (bil-++ˡ act x x' m) refl

------------------------------------------------------------------------
-- The ring ℤ[Perm]

private
  module Reg = Action _≈_ (λ _ → ≈-refl) _∙_
    (λ {g} {g'} {t} {t'} e r x → trans (e (t x)) (cong g' (r x)))
    (λ _ _ → refl) (λ _ _ _ _ → refl)

open Reg public using (_⊛_; one)
open AdditiveGroup _≈_ public using (_≃_; ++-cong; negE-cong) renaming (Eq-isAbelianGroup to +-isAbelianGroup)

⊛-identityʳ : ∀ x → (x ⊛ one) ≃ x
⊛-identityʳ x φ i = trans (eval-bil _∙_ φ x one)
  (eval-ext (λ g → trans (cong (λ w → w + + 0) (Z.*-identityˡ (φ g))) (Z.+-identityʳ (φ g))) x)

isRing : IsRing _≃_ _++_ _⊛_ negE [] one
isRing = record
  { +-isAbelianGroup = +-isAbelianGroup
  ; *-cong = λ {x} {x'} {y} {y'} → Reg.•-cong {x} {x'} {y} {y'}
  ; *-assoc = Reg.•-assoc
  ; *-identity = Reg.•-id , ⊛-identityʳ
  ; distrib = Reg.•-distribˡ , (λ x y z → Reg.•-distribʳ y z x)
  }
