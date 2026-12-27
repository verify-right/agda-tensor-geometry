{-# OPTIONS --safe --without-K #-}

-- Triangularity of polytabloids with respect to the dominance order on tabloids
-- (James, LNM 682, §8: the proof of Theorem 8.4 uses Lemma 8.3).
--
-- Setting.  S indexes tabloids, with entry-to-row maps `rows s`, ordered by
-- s' < s iff rows s' ◁ rows s (Arithmetic.TabloidDominance).  b s is the basis vector
-- of the tabloid s.  The polytabloid e s = Σ_c sgn(c) {c t} has the expansion
--
--   e s = b s + Σ_{c ∈ cg s} sgn c · b (τ c s),
--
-- where cg s lists the non-identity column-group elements and τ c s is the tabloid
-- {c t}.  `KeyLemma` (checked for small shapes in Arithmetic.TabloidDominanceSmall)
-- gives τ c s < s for column-standard t; here it is the hypothesis `below`.
-- Then e is triangular, and `Arithmetic.TriangularIndependence.independent-e`
-- applies: independence of the tabloid vectors b gives independence of the
-- polytabloids over any strictly decreasing list of indices.
--
-- Not covered: the index set must be ordered by a total order extending ◁ (or ◁ must
-- be total on the indices used) for `Desc` lists to exist; for non-standard indices
-- take cg s = [] (then e s = b s).

module Arithmetic.TabloidTriangular where

open import Arithmetic.StraighteningTermination using (ZModule; Comb; ⟦_⟧)
open import Arithmetic.TabloidDominance
open import Arithmetic.TriangularIndependence
open import Data.Integer.Base using (ℤ) renaming (+_ to pos)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.All.Properties using (map⁺)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong)
open import Relation.Nullary using (¬_)
open import Relation.Binary.Definitions using (DecidableEquality)

module _ (M : ZModule) {S : Set} {ℓ n : ℕ} (rows : S → Tabloid ℓ n)
         (_≟_ : DecidableEquality S) (b e : S → ZModule.V M)
         {G : Set} (sgn : G → ℤ) (τ : G → S → S) (cg : S → List G) where
  open ZModule M

  _≺_ : S → S → Set
  s' ≺ s = rows s' ◁ rows s

  ≺-trans : ∀ {x y z} → x ≺ y → y ≺ z → x ≺ z
  ≺-trans = ◁-trans

  ≺-irrefl : ∀ {x} → ¬ (x ≺ x)
  ≺-irrefl = ◁-irrefl

  -- e s = b s + Σ sgn c · b (τ c s) with every τ c s ≺ s implies Triangular.
  triangular-from-expansion :
    (expansion : ∀ s → e s ≡ ⟦ M ⟧ b ((pos 1 , s) ∷ map (λ c → sgn c , τ c s) (cg s))) →
    (below : ∀ s → All (λ c → τ c s ≺ s) (cg s)) →
    Triangular M _≺_ ≺-trans ≺-irrefl _≟_ b e
  triangular-from-expansion expansion below s =
    map (λ c → sgn c , τ c s) (cg s)
    , map⁺ (below s)
    , trans (expansion s) (cong (_⊕ ⟦ M ⟧ b (map (λ c → sgn c , τ c s) (cg s))) (∙-one (b s)))

  -- Independence of the tabloids gives independence of the polytabloids.
  independent-polytabloids :
    Independent M _≺_ ≺-trans ≺-irrefl _≟_ b e →
    (expansion : ∀ s → e s ≡ ⟦ M ⟧ b ((pos 1 , s) ∷ map (λ c → sgn c , τ c s) (cg s))) →
    (below : ∀ s → All (λ c → τ c s ≺ s) (cg s)) →
    (∀ x → pos 0 ∙ x ≡ 0v) →
    ∀ l → Desc M _≺_ ≺-trans ≺-irrefl _≟_ b e l → ⟦ M ⟧ e l ≡ 0v → Zeros M _≺_ ≺-trans ≺-irrefl _≟_ b e l
  independent-polytabloids indep expansion below ∙-zeroˡ =
    independent-e M _≺_ ≺-trans ≺-irrefl _≟_ b e indep
      (triangular-from-expansion expansion below) ∙-zeroˡ
