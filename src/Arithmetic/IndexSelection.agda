{-# OPTIONS --safe --without-K #-}
-- Restriction by reindexing.  A family of functions Fin e → Fin d, one per leg, defines 0/1
-- selection matrices (j, i) ↦ [i = f j].  Their mode products act on T by T ∘ f (`act-sel`), so
-- T′ = T ∘ f is a restriction of T (`restricts-ixmap`).  This is the witness for the permutation,
-- regrouping and padding isomorphisms of tensors.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.IndexSelection {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)

infixr 5 _◂_
data IMaps : Shape → Shape → Set where
  ε   : IMaps [] []
  _◂_ : ∀ {e d es ds} → (Fin e → Fin d) → IMaps es ds → IMaps (e ∷ es) (d ∷ ds)

ixmap : ∀ {es ds} → IMaps es ds → Index es → Index ds
ixmap ε tt = tt
ixmap (f ◂ fs) (i , is) = f i , ixmap fs is

sel : ∀ {es ds} → IMaps es ds → Maps es ds
sel ε = []
sel (f ◂ fs) = (λ j → I (f j)) ∷ sel fs

act-sel : ∀ {es ds} (fs : IMaps es ds) (T : Tensor ds) → act (sel fs) T ≈ᵗ λ j → T (ixmap fs j)
act-sel ε T tt = refl
act-sel (f ◂ fs) T (j , js) =
  trans (delta-left (f j) (λ i → act (sel fs) (tail-at T i) js)) (act-sel fs (tail-at T (f j)) js)

-- T′ = S ∘ f entrywise gives S ≥ T′.
restricts-ixmap : ∀ {es ds} {S : Tensor ds} {T : Tensor es} (f : IMaps es ds) →
  (∀ j → T j ≈ S (ixmap f j)) → Restricts S T
restricts-ixmap {S = S} f h = restricts (sel f) λ j → trans (act-sel f S j) (sym (h j))
