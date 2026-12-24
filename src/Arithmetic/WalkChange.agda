{-# OPTIONS --safe --without-K #-}
-- The first edge of a walk at which a decidable property of its vertices fails.
--
-- Walk from p along the edges E, and let P hold at p. Either P holds at every vertex (`stays`), or E = E₁ ++ e ∷ E₃
-- where P holds at every vertex of E₁, in particular at its end q, and fails at q + e (`changes`). Used for the first
-- exit from a half-plane (`Arithmetic.ClipExit`) and the first entry into it (`Arithmetic.ClipEntry`).
-- `Data.List.Relation.Unary.First` of the standard library is the corresponding statement for the elements of a list.
module Arithmetic.WalkChange where

open import Arithmetic.ConvexSplit using (Point; add)
open import Arithmetic.ProjectionChain using (Vec; vertices)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Unary using (Decidable)

-- Walk p E q: the edges E lead from p to q.
data Walk : Point → List Vec → Point → Set where
  nil  : ∀ {p} → Walk p [] p
  cons : ∀ {p e es q} → Walk (add p e) es q → Walk p (e ∷ es) q

record FirstChange (P : Point → Set) (p : Point) (E : List Vec) : Set where
  field
    E₁ E₃  : List Vec
    ed q   : Vec
    walk   : Walk p E₁ q
    split  : E ≡ E₁ ++ ed ∷ E₃
    before : All P (vertices p E₁)
    holds  : P q
    fails  : ¬ P (add q ed)

data Change (P : Point → Set) (p : Point) (E : List Vec) : Set where
  stays   : All P (vertices p E) → Change P p E
  changes : FirstChange P p E → Change P p E

first-change : ∀ {P} → Decidable P → ∀ p E → P p → Change P p E
first-change P? p [] h = stays (h ∷ [])
first-change {P} P? p (e ∷ es) h with P? (add p e)
... | no ¬h = changes record
  { E₁ = [] ; E₃ = es ; ed = e ; q = p ; walk = nil ; split = refl ; before = h ∷ [] ; holds = h ; fails = ¬h }
... | yes h′ = step (first-change P? (add p e) es h′)
  where
  step : Change P (add p e) es → Change P p (e ∷ es)
  step (stays all) = stays (h ∷ all)
  step (changes X) = changes record { E₁ = e ∷ E₁ ; E₃ = E₃ ; ed = ed ; q = q ; walk = cons walk
    ; split = cong (e ∷_) split ; before = h ∷ before ; holds = holds ; fails = fails }
    where open FirstChange X
