{-# OPTIONS --safe --without-K #-}
-- Canonical form of graded rank profiles (the "type" of a flag).
--
-- A flag with pieces of rank rᵢ and grades gᵢ (`HN.Flag.rankH`, `gradeH`) has the profile
-- [(r₀,g₀), (r₁,g₁), …]. Pieces of rank 0 carry no information and neighbouring pieces with equal
-- grade merge into one piece of the summed rank (their join is again a piece of that grade).
-- `normalize` removes the first and performs the second. It satisfies
--   * `Reduced (normalize ps)`: all ranks positive, neighbouring grades distinct;
--   * `rank`, `degree` Σ r g and `norm2` Σ r g² are unchanged (`normalize-rank/degree/norm2`);
--   * `normalize` is the identity on reduced profiles (`normalize-reduced`), hence idempotent.
-- The invariants rank, degree and norm² are exactly the quantities in `Lattice.Polarization`.
module HN.TypeNormalForm where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; 0ℤ)
open import Data.Integer.Properties using (_≟_; pos-+)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

Profile : Set
Profile = List (ℕ × ℤ)

rank : Profile → ℕ
rank [] = 0
rank ((r , g) ∷ ps) = r +ₙ rank ps

degree norm2 : Profile → ℤ
degree [] = 0ℤ
degree ((r , g) ∷ ps) = (+ r * g) + degree ps
norm2 [] = 0ℤ
norm2 ((r , g) ∷ ps) = (+ r * (g * g)) + norm2 ps

-- insert one piece at the front, dropping it if empty and merging with an equal-grade neighbour
cons : ℕ × ℤ → Profile → Profile
cons (zero , g) ps = ps
cons (suc r , g) [] = (suc r , g) ∷ []
cons (suc r , g) ((r′ , g′) ∷ ps) with g ≟ g′
... | yes _ = (suc r +ₙ r′ , g) ∷ ps
... | no _ = (suc r , g) ∷ (r′ , g′) ∷ ps

normalize : Profile → Profile
normalize [] = []
normalize (p ∷ ps) = cons p (normalize ps)

------------------------------------------------------------------------
-- Reduced profiles

data Reduced : Profile → Set where
  []  : Reduced []
  [_] : ∀ {r g} → Reduced ((suc r , g) ∷ [])
  _∷_ : ∀ {r g r′ g′ ps} → ¬ (g ≡ g′) → Reduced ((suc r′ , g′) ∷ ps) → Reduced ((suc r , g) ∷ (suc r′ , g′) ∷ ps)

------------------------------------------------------------------------
-- `cons` and `normalize` preserve reducedness

cons-reduced : ∀ p {ps} → Reduced ps → Reduced (cons p ps)
cons-reduced (zero , g) rd = rd
cons-reduced (suc r , g) [] = [_]
cons-reduced (suc r , g) ([_] {r′} {g′}) with g ≟ g′
... | yes _ = [_]
... | no ne = ne ∷ [_]
cons-reduced (suc r , g) (_∷_ {g = g₁} ne rd) with g ≟ g₁
... | yes PE.refl = ne ∷ rd
... | no ne′ = ne′ ∷ (ne ∷ rd)

normalize-reduced : ∀ ps → Reduced (normalize ps)
normalize-reduced [] = []
normalize-reduced (p ∷ ps) = cons-reduced p (normalize-reduced ps)

-- normalize fixes reduced profiles
normalize-id : ∀ {ps} → Reduced ps → normalize ps ≡ ps
normalize-id [] = PE.refl
normalize-id [_] = PE.refl
normalize-id {(suc r , g) ∷ _} (ne ∷ rd) = PE.trans (PE.cong (cons (suc r , g)) (normalize-id rd)) (cons-no-merge ne)
  where
  cons-no-merge : ∀ {r g r′ g′ ps} → ¬ (g ≡ g′) → cons (suc r , g) ((suc r′ , g′) ∷ ps) ≡ (suc r , g) ∷ (suc r′ , g′) ∷ ps
  cons-no-merge {g = g} {g′ = g′} ne with g ≟ g′
  ... | yes e = ⊥-elim (ne e)
  ... | no _ = PE.refl

------------------------------------------------------------------------
-- Invariants

private
  ring₁ : ∀ a b g x → (a + b) * g + x ≡ (a * g) + ((b * g) + x)
  ring₁ = solve-∀
  zero-term : ∀ g x → 0ℤ * g + x ≡ x
  zero-term = solve-∀

lin : ∀ r r′ g x → (+ (r +ₙ r′)) * g + x ≡ (+ r * g) + ((+ r′ * g) + x)
lin r r′ g x = PE.trans (PE.cong (λ t → t * g + x) (pos-+ r r′)) (ring₁ (+ r) (+ r′) g x)

cons-rank : ∀ p ps → rank (cons p ps) ≡ rank (p ∷ ps)
cons-rank (zero , g) ps = PE.refl
cons-rank (suc r , g) [] = PE.refl
cons-rank (suc r , g) ((r′ , g′) ∷ ps) with g ≟ g′
... | yes _ = ℕ+assoc (suc r) r′ (rank ps)
  where ℕ+assoc : ∀ a b c → (a +ₙ b) +ₙ c ≡ a +ₙ (b +ₙ c)
        ℕ+assoc zero b c = PE.refl
        ℕ+assoc (suc a) b c = PE.cong suc (ℕ+assoc a b c)
... | no _ = PE.refl

cons-degree : ∀ p ps → degree (cons p ps) ≡ degree (p ∷ ps)
cons-degree (zero , g) ps = PE.sym (zero-term g (degree ps))
cons-degree (suc r , g) [] = PE.refl
cons-degree (suc r , g) ((r′ , g′) ∷ ps) with g ≟ g′
... | yes PE.refl = lin (suc r) r′ g (degree ps)
... | no _ = PE.refl

cons-norm2 : ∀ p ps → norm2 (cons p ps) ≡ norm2 (p ∷ ps)
cons-norm2 (zero , g) ps = PE.sym (zero-term (g * g) (norm2 ps))
cons-norm2 (suc r , g) [] = PE.refl
cons-norm2 (suc r , g) ((r′ , g′) ∷ ps) with g ≟ g′
... | yes PE.refl = lin (suc r) r′ (g * g) (norm2 ps)
... | no _ = PE.refl

normalize-rank : ∀ ps → rank (normalize ps) ≡ rank ps
normalize-rank [] = PE.refl
normalize-rank ((r , g) ∷ ps) = PE.trans (cons-rank (r , g) (normalize ps)) (PE.cong (λ t → r +ₙ t) (normalize-rank ps))

normalize-degree : ∀ ps → degree (normalize ps) ≡ degree ps
normalize-degree [] = PE.refl
normalize-degree ((r , g) ∷ ps) = PE.trans (cons-degree (r , g) (normalize ps)) (PE.cong (λ t → (+ r * g) + t) (normalize-degree ps))

normalize-norm2 : ∀ ps → norm2 (normalize ps) ≡ norm2 ps
normalize-norm2 [] = PE.refl
normalize-norm2 ((r , g) ∷ ps) = PE.trans (cons-norm2 (r , g) (normalize ps)) (PE.cong (λ t → (+ r * (g * g)) + t) (normalize-norm2 ps))

------------------------------------------------------------------------
-- Example: an empty piece is dropped and the two grade-3 pieces merge.

example : normalize ((0 , + 5) ∷ (1 , + 3) ∷ (2 , + 3) ∷ (1 , + 1) ∷ []) ≡ (3 , + 3) ∷ (1 , + 1) ∷ []
example = PE.refl
