{-# OPTIONS --safe --without-K #-}
-- Typed resource observations: certificates of a bounded resource, and the laws their operations satisfy.
--
-- An observation assigns to each object x of a setoid and each grade g in a partially ordered monoid
-- (`Algebra.PoMonoid`) the type `W x g` of witnesses that x costs at most g. The witnesses are data: a
-- sum of r products, a sparse-plus-low-rank factorization, a presentation of a profile. Two kinds of
-- statements are kept apart.
--   * Witness-dependent: `W x g` for a particular g. Every law below is of this kind: a closed operation
--     builds a witness of the result from witnesses of the arguments (`Closed₂`), with a grade computed
--     from the argument grades alone.
--   * Canonical: `Minimal W x g`, a witness of grade g together with the fact that every witness has grade
--     ≥ g. By antisymmetry, minimal grades are unique (`minimal-unique`). The grade of a composite of
--     minimal witnesses is only an upper bound for the minimal grade of the composite (`minimal-≤-compose`);
--     equality is not claimed.
-- For an operation that is associative with unit up to the setoid equality, with grades in a monoid that is
-- associative, `Additive` collects the data; then identity (`unit-left`, `unit-right`), associativity
-- (`assoc-compose`) and the regrouping of folds (`fold-++`) hold with exact grades.
-- Not provided: interchange between two operations, which depends on the instance (Matrix.SparseFactorObservation).
module Algebra.ResourceObservation where

open import Level using (Level; _⊔_; suc)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Algebra.PoMonoid

-- Natural numbers under addition, the grade of a certificate length.
ℕ-po : PoMonoid _ _
ℕ-po = record
  { Carrier = ℕ ; _≤_ = ℕ._≤_ ; _+_ = ℕ._+_ ; ε = 0
  ; ≤-trans = ℕP.≤-trans ; antisym = ℕP.≤-antisym
  ; +-monoˡ = λ z p → ℕP.+-mono-≤ p (ℕP.≤-refl {z}) ; +-monoʳ = λ z p → ℕP.+-mono-≤ (ℕP.≤-refl {z}) p
  ; identityˡ = λ _ → PE.refl ; identityʳ = ℕP.+-identityʳ }

module _ {c ℓ γ ℓg} (X : Setoid c ℓ) (P : PoMonoid γ ℓg) where
  open Setoid X renaming (Carrier to Obj)
  open PoMonoid P renaming (Carrier to Grade)

  record Observation (w : Level) : Set (c ⊔ ℓ ⊔ γ ⊔ ℓg ⊔ suc w) where
    field
      W      : Obj → Grade → Set w
      W-cong : ∀ {x y g} → x ≈ y → W x g → W y g
      relax  : ∀ {x g h} → g ≤ h → W x g → W x h

module _ {c ℓ γ ℓg w} {X : Setoid c ℓ} {P : PoMonoid γ ℓg} (O : Observation X P w) where
  open Setoid X renaming (Carrier to Obj)
  open PoMonoid P renaming (Carrier to Grade)
  open Observation O

  -- Canonical grade: a witness of grade g such that every witness has grade ≥ g.
  record Minimal (x : Obj) (g : Grade) : Set (γ ⊔ ℓg ⊔ w) where
    field
      witness : W x g
      least   : ∀ {h} → W x h → g ≤ h

  minimal-unique : ∀ {x g h} → Minimal x g → Minimal x h → g ≡ h
  minimal-unique m n = antisym (Minimal.least m (Minimal.witness n)) (Minimal.least n (Minimal.witness m))

  -- A binary operation with a grade operation: witnesses compose. The grade of the result depends on the
  -- argument grades only.
  record Closed₂ (op : Obj → Obj → Obj) (_⊙_ : Grade → Grade → Grade) : Set (c ⊔ γ ⊔ w) where
    field compose : ∀ {x y g h} → W x g → W y h → W (op x y) (g ⊙ h)

  -- The minimal grade of a composite is at most the composite of the grades.
  minimal-≤-compose : ∀ {op _⊙_} → Closed₂ op _⊙_ → ∀ {x y k g h} →
    Minimal (op x y) k → W x g → W y h → k ≤ (g ⊙ h)
  minimal-≤-compose C m wx wy = Minimal.least m (Closed₂.compose C wx wy)

  -- Monotone grade operations give monotone composition.
  compose-mono : ∀ {op _⊙_} → Closed₂ op _⊙_ → (∀ {a a′ b b′} → a ≤ a′ → b ≤ b′ → (a ⊙ b) ≤ (a′ ⊙ b′)) →
    ∀ {x y g g′ h h′} → g ≤ g′ → h ≤ h′ → W x g → W y h → W (op x y) (g′ ⊙ h′)
  compose-mono C mono p q wx wy = relax (mono p q) (Closed₂.compose C wx wy)

  -- Grades add; the operation is associative with a unit up to ≈.
  record Additive : Set (c ⊔ ℓ ⊔ γ ⊔ ℓg ⊔ w) where
    field
      op        : Obj → Obj → Obj
      e         : Obj
      op-cong   : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → op x y ≈ op x′ y′
      op-assoc  : ∀ x y z → op (op x y) z ≈ op x (op y z)
      op-idˡ    : ∀ x → op e x ≈ x
      op-idʳ    : ∀ x → op x e ≈ x
      closed    : Closed₂ op _+_
      unit      : W e ε
      +-assoc   : ∀ a b c → (a + b) + c ≡ a + (b + c)

  module _ (A : Additive) where
    open Additive A
    open Closed₂ closed

    unit-left : ∀ {y h} → W y h → W y h
    unit-left {y} {h} wy = W-cong (op-idˡ y) (PE.subst (W (op e y)) (identityˡ h) (compose unit wy))

    unit-right : ∀ {y h} → W y h → W y h
    unit-right {y} {h} wy = W-cong (op-idʳ y) (PE.subst (W (op y e)) (identityʳ h) (compose wy unit))

    -- Both bracketings of a triple are witnessed at the same grade.
    assoc-compose : ∀ {x y z a b c} → W x a → W y b → W z c →
      W (op (op x y) z) ((a + b) + c) × W (op x (op y z)) (a + (b + c))
    assoc-compose wx wy wz = compose (compose wx wy) wz , compose wx (compose wy wz)

    assoc-transport : ∀ {x y z a b c} → W x a → W y b → W z c → W (op x (op y z)) ((a + b) + c)
    assoc-transport {x} {y} {z} {a} {b} {c} wx wy wz =
      W-cong (op-assoc x y z) (compose (compose wx wy) wz)

    -- A certified object: the object, a grade and a witness. Folding a list of them adds the grades.
    record Cert : Set (c ⊔ γ ⊔ w) where
      constructor cert
      field
        obj   : Obj
        grade : Grade
        wit   : W obj grade
    open Cert

    foldC : List Cert → Cert
    foldC []       = cert e ε unit
    foldC (c ∷ cs) = cert (op (obj c) (obj (foldC cs))) (grade c + grade (foldC cs)) (compose (wit c) (wit (foldC cs)))

    -- Regrouping: folding a concatenation is composing the folds, with the same grade and an equal object.
    fold-++-grade : ∀ xs ys → grade (foldC (xs ++ ys)) ≡ grade (foldC xs) + grade (foldC ys)
    fold-++-grade []       ys = PE.sym (identityˡ _)
    fold-++-grade (c ∷ xs) ys =
      PE.trans (PE.cong (grade c +_) (fold-++-grade xs ys)) (PE.sym (+-assoc _ _ _))

    fold-++-obj : ∀ xs ys → obj (foldC (xs ++ ys)) ≈ op (obj (foldC xs)) (obj (foldC ys))
    fold-++-obj []       ys = Setoid.sym X (op-idˡ _)
    fold-++-obj (c ∷ xs) ys = Setoid.trans X (op-cong (Setoid.refl X) (fold-++-obj xs ys)) (Setoid.sym X (op-assoc _ _ _))

    fold-++ : ∀ xs ys → W (op (obj (foldC xs)) (obj (foldC ys))) (grade (foldC (xs ++ ys)))
    fold-++ xs ys = PE.subst (W _) (PE.sym (fold-++-grade xs ys))
      (compose (wit (foldC xs)) (wit (foldC ys)))

-- A unary operation from one observation to another, with a grade map φ: restriction of a certificate.
-- With φ the identity the grade is non-increasing along f.
module _ {c ℓ γ ℓg w c′ ℓ′ w′} {X : Setoid c ℓ} {Y : Setoid c′ ℓ′} {P : PoMonoid γ ℓg}
         (O : Observation X P w) (O′ : Observation Y P w′) where
  open PoMonoid P renaming (Carrier to Grade)

  record Closed₁ (f : Setoid.Carrier X → Setoid.Carrier Y) (φ : Grade → Grade) : Set (c ⊔ γ ⊔ w ⊔ w′) where
    field map : ∀ {x g} → Observation.W O x g → Observation.W O′ (f x) (φ g)
