{-# OPTIONS --safe --without-K #-}
-- A concrete `Arithmetic.Preflat.TensorWorld`: finite tensors with k+1 legs over a field-like
-- commutative semiring, ordered by restriction.
--
--   T       tensors of any shape with exactly k+1 legs (a shape and a proof of its length);
--   X ≲ Y   X is a restriction of Y (`Tensor.Restriction.Restricts Y X`);
--   ⟨n⟩     the diagonal tensor `CopyRestriction.unit n` on k+1 legs;
--   X ⊗ Y   legwise Kronecker product (`Tensor.Legwise.Ops.kron`), shapes multiply leg by leg.
--
-- Assumptions on the coefficients R (a commutative semiring at level 0, since T : Set):
--   decidable equality, nonzero elements have inverses, and 1 ≠ 0.
-- The arity is fixed at k+1 ≥ 1: on zero legs ⟨m⟩ = m·1 is a scalar and `unit-mono` fails.
-- `⊗-mono` is `Arithmetic.KroneckerMaps.restricts-kron`; the diagonal laws are in
-- `Arithmetic.UnitReindex`. No preflat price is constructed here.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using (0ℓ)
open import Data.Nat.Base as N using (ℕ; suc)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_)

module Arithmetic.PreflatWorld (R : CommutativeSemiring 0ℓ 0ℓ)
  (let open CommutativeSemiring R hiding (zero))
  (_≟_ : Decidable _≈_)
  (inv : ∀ {x} → ¬ x ≈ 0# → ∃ λ y → x * y ≈ 1#)
  (1≉0 : ¬ 1# ≈ 0#)
  (k : ℕ) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (all?; ¬∀⇒∃¬)
open import Data.List.Base using (List; []; _∷_; map; replicate; length; zipWith)
open import Data.List.Properties using (length-map; length-replicate)
open import Data.Nat.Properties using (suc-injective)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no; map′)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Restriction R
open import Tensor.Zero R using (act-zero; Z) renaming (IsZero to IsZeroᵗ)
open import Tensor.Legwise using (Zip; end; leg)
open Tensor.Legwise.Ops R using (kron)
open import Arithmetic.Preflat using (TensorWorld)
open import Arithmetic.CopyRestriction R using (unit; labels; absorb-restricts)
open import Tensor.Reindex R using (Legs; []; _∷_; at; restricts-along)
open import Arithmetic.KroneckerMaps R using (restricts-kron)
open import Arithmetic.UnitReindex R

------------------------------------------------------------------------
-- Objects

record Obj : Set where
  constructor obj
  field
    shape  : Shape
    arity  : length shape ≡ suc k
    tensor : Tensor shape

open Obj

-- Shapes of ⟨n⟩.
shape₀ : Shape
shape₀ = replicate (suc k) 0

length-labels : ∀ n ds → length (labels n ds) ≡ length ds
length-labels n ds = length-map _ ds

zipLen : ∀ ds es → length ds ≡ length es → length (zipWith N._*_ ds es) ≡ length ds
zipLen []       []       _ = E.refl
zipLen (d ∷ ds) (e ∷ es) p = E.cong suc (zipLen ds es (suc-injective p))

zipOf : ∀ ds es → length ds ≡ length es → Zip N._*_ ds es (zipWith N._*_ ds es)
zipOf []       []       _ = end
zipOf (d ∷ ds) (e ∷ es) p = leg (zipOf ds es (suc-injective p))

zipP : (X Y : Obj) → Zip N._*_ (shape X) (shape Y) (zipWith N._*_ (shape X) (shape Y))
zipP X Y = zipOf (shape X) (shape Y) (E.trans (arity X) (E.sym (arity Y)))

_⊗ᵒ_ : Obj → Obj → Obj
X ⊗ᵒ Y = obj (zipWith N._*_ (shape X) (shape Y))
             (E.trans (zipLen (shape X) (shape Y) (E.trans (arity X) (E.sym (arity Y)))) (arity X))
             (kron (zipP X Y) (tensor X) (tensor Y))

⟨_⟩ᵒ : ℕ → Obj
⟨ n ⟩ᵒ = obj (labels n shape₀) (E.trans (length-labels n shape₀) (length-replicate (suc k))) (unit n shape₀)

-- X ≲ Y: X is a restriction of Y.
_≲ᵒ_ : Obj → Obj → Set
X ≲ᵒ Y = Restricts (tensor Y) (tensor X)

IsZeroᵒ : Obj → Set
IsZeroᵒ X = IsZeroᵗ (tensor X)

------------------------------------------------------------------------
-- Nonzero tensors have a nonzero entry

all0? : ∀ ds (X : Tensor ds) → Dec (∀ i → X i ≈ 0#)
all0? []       X = map′ (λ h _ → h) (λ g → g tt) (X tt ≟ 0#)
all0? (d ∷ ds) X = map′ (λ h (i , is) → h i is) (λ g i is → g (i , is))
                        (all? (λ i → all0? ds (tail-at X i)))

find-nz : ∀ ds (X : Tensor ds) → ¬ (∀ i → X i ≈ 0#) → ∃ λ i → ¬ X i ≈ 0#
find-nz []       X h = tt , λ e → h (λ { tt → e })
find-nz (d ∷ ds) X h with ¬∀⇒∃¬ d (λ i → ∀ is → X (i , is) ≈ 0#) (λ i → all0? ds (tail-at X i))
                                (λ g → h (λ { (i , is) → g i is }))
... | i , ¬g with find-nz ds (tail-at X i) ¬g
...   | is , n = (i , is) , n

-- Selecting one entry on every leg.
constFn : ∀ es ds → length es ≡ length ds → Index ds → Legs es ds
constFn []       []       _ tt       = []
constFn (e ∷ es) (d ∷ ds) p (i , is) = (λ _ → i) ∷ constFn es ds (suc-injective p) is

idx-const : ∀ es ds (p : length es ≡ length ds) (i₀ : Index ds) j → at (constFn es ds p i₀) j ≡ i₀
idx-const []       []       p tt         tt       = E.refl
idx-const (e ∷ es) (d ∷ ds) p (i , is₀) (j , js) = E.cong (i ,_) (idx-const es ds (suc-injective p) is₀ js)

-- A nonzero tensor with a leg restricts to ⟨1⟩ (scale one entry by its inverse).
unit-below′ : ∀ d ds (X : Tensor (d ∷ ds)) → length ds ≡ k → ¬ IsZeroᵗ X →
  Restricts X (unit 1 shape₀)
unit-below′ d ds X q nz with find-nz (d ∷ ds) X nz
... | i₀ , ne with inv ne
...   | y , xy = restricts-congʳ (λ j → trans (*-cong refl (refl)) (trans (*-comm y (X i₀)) (trans xy (sym (unit-one 0 (replicate k 0) j)))))
                                (absorb-restricts y (restricts-along F {X} {λ _ → X i₀} (λ j → reflexive (E.cong X (idx-const _ (d ∷ ds) lenp i₀ j)))))
  where
  lenp : length (labels 1 shape₀) ≡ length (d ∷ ds)
  lenp = E.cong suc (E.trans (E.trans (length-labels 1 (replicate k 0)) (length-replicate k)) (E.sym q))
  F : Legs (labels 1 shape₀) (d ∷ ds)
  F = constFn _ _ lenp i₀

------------------------------------------------------------------------
-- The world

world : TensorWorld
world = record
  { T = Obj
  ; _≲_ = _≲ᵒ_
  ; ≲-refl = λ {x} → restricts-refl (tensor x)
  ; ≲-trans = λ x≲y y≲z → restricts-trans y≲z x≲y
  ; IsZero = IsZeroᵒ
  ; ⟨_⟩ = ⟨_⟩ᵒ
  ; _⊗_ = _⊗ᵒ_
  ; unit-mono = λ p → restricts-unit-inject p 0 (replicate k 0)
  ; unit-mul = λ m n → restricts-unit-kron {m} {n} shape₀ (zipP ⟨ m ⟩ᵒ ⟨ n ⟩ᵒ)
  ; unit-mul⁻ = λ m n → restricts-unit-kron⁻ {m} {n} shape₀ (zipP ⟨ m ⟩ᵒ ⟨ n ⟩ᵒ)
  ; ⊗-mono = λ {x} {x′} {y} {y′} rx ry → restricts-kron (zipP x′ y′) (zipP x y) rx ry
  ; unit-nz = λ n h → 1≉0 (trans (sym (unit-zero {n} 0 (replicate k 0))) (h (zero , zeros (replicate k 0))))
  ; unit-below = λ {x} nz → below x nz
  ; nz-≲ = λ {x} {y} r nzx zy → nzx (zero-restr {x} {y} r zy)
  }
  where
  zero-restr : ∀ {x y} → x ≲ᵒ y → IsZeroᵒ y → IsZeroᵒ x
  zero-restr {x} {y} (restricts A e) zy i =
    trans (sym (e i)) (trans (act-cong {As = A} ≋ᵐ-refl zy i) (act-zero A i))
  below : ∀ x → ¬ IsZeroᵒ x → ⟨ 1 ⟩ᵒ ≲ᵒ x
  below (obj [] () X) nz
  below (obj (d ∷ ds) p X) nz = unit-below′ d ds X (suc-injective p) nz
