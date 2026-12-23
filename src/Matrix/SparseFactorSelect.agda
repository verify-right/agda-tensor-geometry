{-# OPTIONS --safe --without-K #-}
-- Selection of rows and columns keeps the per-row/column budget.
--
-- For maps f : Fin m′ → Fin m, g : Fin n′ → Fin n with partial inverses f⁻, g⁻ such that
--   f⁻ (f a) = just a   and   f⁻ i = just a ⇒ i = f a        (likewise for g),
-- the submatrix M(f a, g b) of an `SFτ r τ` matrix is `SFτ r τ` (`select-Per`).
-- Key lemma `cnt-catM-mono`: if every kept image satisfying q comes from an entry satisfying q′, then
-- cnt q (catM φ L) ≤ cnt q′ L. The second condition on f⁻ excludes duplication of entries: a
-- non-injective selection can grow the support (`Matrix.SparseFactorExample.dup-not-SF₀₁`).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.SparseFactorSelect {c ℓ} (R : CommutativeRing c ℓ) where

open import Matrix.SparseFactor R
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix)
open import Data.Nat.Base as ℕ using (ℕ; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no; ⌊_⌋)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; refl; sym; trans; cong)

private
  true⇒≡ : ∀ {k} {a b : Fin k} → ⌊ a ≟ b ⌋ ≡ true → a ≡ b
  true⇒≡ {a = a} {b} h with a ≟ b
  ... | yes e = e

  ≡⇒true : ∀ {k} {a b : Fin k} → a ≡ b → ⌊ a ≟ b ⌋ ≡ true
  ≡⇒true {a = a} {b} e with a ≟ b
  ... | yes _ = refl
  ... | no ¬e = ⊥-elim (¬e e)

  both-just : ∀ {A B : Set} {x : Maybe A} {y : Maybe B} {a b} → both x y ≡ just (a , b) → x ≡ just a × y ≡ just b
  both-just {x = just a′} {just b′} refl = refl , refl

  maybe-cnt : ∀ {A B : Set} (q : B → Bool) (q′ : A → Bool) (φ : A → Maybe B) →
    (∀ x y → φ x ≡ just y → q y ≡ true → q′ x ≡ true) → ∀ x → cnt q (maybeList (φ x)) ≤ (if q′ x then 1 else 0)
  maybe-cnt q q′ φ h x with φ x in eq
  ... | nothing = z≤n
  ... | just y with q y in qy
  ...   | false = z≤n
  ...   | true rewrite h x y eq qy = s≤s z≤n

cnt-catM-mono : ∀ {A B : Set} (q : B → Bool) (q′ : A → Bool) (φ : A → Maybe B) →
  (∀ x y → φ x ≡ just y → q y ≡ true → q′ x ≡ true) → ∀ xs → cnt q (catM φ xs) ≤ cnt q′ xs
cnt-catM-mono q q′ φ h [] = z≤n
cnt-catM-mono q q′ φ h (x ∷ xs) =
  ℕP.≤-trans (ℕP.≤-reflexive (cnt-++ q (maybeList (φ x)) (catM φ xs)))
             (ℕP.+-mono-≤ (maybe-cnt q q′ φ h x) (cnt-catM-mono q q′ φ h xs))

select-Per : ∀ {m n m′ n′ r τ} {M : Matrix m n} (f : Fin m′ → Fin m) (g : Fin n′ → Fin n)
  (f⁻ : Fin m → Maybe (Fin m′)) (g⁻ : Fin n → Maybe (Fin n′)) →
  (∀ a → f⁻ (f a) ≡ just a) → (∀ b → g⁻ (g b) ≡ just b) →
  (∀ i a → f⁻ i ≡ just a → i ≡ f a) → (∀ j b → g⁻ j ≡ just b → j ≡ g b) →
  SFτ r τ M → SFτ r τ (λ a b → M (f a) (g b))
select-Per {τ = τ} f g f⁻ g⁻ fi gi fj gj X = selectw {B = Per τ} {B′ = Per τ} f g f⁻ g⁻ fi gi (λ {L} → bb {L}) X
  where
  φ = λ p → both (f⁻ (proj₁ p)) (g⁻ (proj₂ p))
  bb : ∀ {L} → Per τ L → Per τ (catM φ L)
  bb {L} (rb , cb) =
    (λ a₀ → ℕP.≤-trans (cnt-catM-mono (rowIs a₀) (rowIs (f a₀)) φ (rowStep a₀) L) (rb (f a₀))) ,
    (λ b₀ → ℕP.≤-trans (cnt-catM-mono (colIs b₀) (colIs (g b₀)) φ (colStep b₀) L) (cb (g b₀)))
    where
    rowStep : ∀ a₀ p y → φ p ≡ just y → rowIs a₀ y ≡ true → rowIs (f a₀) p ≡ true
    rowStep a₀ (i , j) (a , b) e h with both-just e
    ... | ia , _ = ≡⇒true (trans (fj i a ia) (cong f (true⇒≡ h)))
    colStep : ∀ b₀ p y → φ p ≡ just y → colIs b₀ y ≡ true → colIs (g b₀) p ≡ true
    colStep b₀ (i , j) (a , b) e h with both-just e
    ... | _ , jb = ≡⇒true (trans (gj j b jb) (cong g (true⇒≡ h)))
