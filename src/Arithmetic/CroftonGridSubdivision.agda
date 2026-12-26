{-# OPTIONS --safe --without-K #-}

-- Between successive selected directions every skipped ray lies in
-- their strict cone. The last gap of each half ends at its antipode.
module Arithmetic.CroftonGridSubdivision where

open import Arithmetic.CroftonComplete using (cross-negʳ)
open import Arithmetic.CroftonDiagonalPrice using (neg-neg)
open import Arithmetic.CroftonRaySelection using (Select; done; next)
open import Arithmetic.CroftonRefineRays using (StrictCone; strict-cone; Subdivides; step; stop)
open import Arithmetic.CroftonStrict using (all-neg-strict; ap-neg-strict)
open import Arithmetic.ProjectionChain using (Vec; neg)
open import Arithmetic.UpperGeometry using (Strict)
import Data.Empty
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Data.List.Properties using (++-assoc; map-++)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Rational.Base using (0ℚ; _<_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; subst₂; cong)

private
  cones : ∀ a b cs → Strict a b → All (Strict a) cs → All (λ c → Strict c b) cs →
    All (StrictCone a b) cs
  cones a b [] ab [] [] = []
  cones a b (c ∷ cs) ab (ac ∷ as) (cb ∷ bs) =
    strict-cone a b c ab ac cb ∷ cones a b cs ab as bs

  before : ∀ b cs ys → AllPairs Strict (cs ++ b ∷ ys) → All (λ c → Strict c b) cs
  before b [] ys _ = []
  before b (c ∷ cs) ys (s ∷ ss) =
    All.lookup s (∈-++⁺ʳ cs (here refl)) ∷ before b cs ys ss

  suffix : ∀ b cs ys → AllPairs Strict (cs ++ b ∷ ys) → AllPairs Strict (b ∷ ys)
  suffix b [] ys s = s
  suffix b (_ ∷ cs) ys (_ ∷ ss) = suffix b cs ys ss

  half : ∀ a e {us fs} → Select us fs → All (Strict a) fs → AllPairs Strict fs →
    All (λ c → Strict c e) fs → (us ≡ [] → Strict a e) →
    ∀ {r t} → Subdivides (e ∷ r) (e ∷ t) →
    Subdivides (a ∷ us ++ e ∷ r) (a ∷ fs ++ e ∷ t)
  half a e {fs = fs} done af _ fe last sub = step (cones a e fs (last refl) af fe) sub
  half a e (next {b} {us} {ys} cs sel) af sf fe _ {r} {t} sub
    with suffix b cs ys sf | ++⁻ʳ cs {ys = b ∷ ys} fe
  ... | by ∷ sy | be ∷ ye =
    subst (λ l → Subdivides (a ∷ b ∷ us ++ e ∷ r) (a ∷ l))
      (sym (++-assoc cs (b ∷ ys) (e ∷ t)))
      (step (cones a b cs (All.lookup af (∈-++⁺ʳ cs (here refl)))
        (++⁻ˡ cs {ys = b ∷ ys} af) (before b cs ys sf))
        (half b e sel by sy ye (λ _ → be) sub))

  opposite : ∀ {us fs} → Select us fs → Select (map neg us) (map neg fs)
  opposite done = done
  opposite (next {x} {xs} {ys} cs s) =
    subst (Select (neg x ∷ map neg xs)) (sym (map-++ neg cs (x ∷ ys)))
      (next (map neg cs) (opposite s))

  end-order : ∀ a {fs} → All (Strict a) fs → All (λ x → Strict x (neg a)) fs
  end-order a [] = []
  end-order a {x ∷ xs} (h ∷ hs) =
    subst (0ℚ <_) (sym (cross-negʳ x a)) h ∷ end-order a hs

closed : Vec → List Vec → List Vec
closed a xs = ((a ∷ xs) ++ map neg (a ∷ xs)) ++ a ∷ []

subdivide-circle : ∀ a {us fs} → Select us fs → (us ≡ [] → Data.Empty.⊥) →
  AllPairs Strict (a ∷ fs) → Subdivides (closed a us) (closed a fs)
subdivide-circle a {us} {fs} sel nonempty (af ∷ sf) =
  subst₂ Subdivides (sym (++-assoc (a ∷ us) (map neg (a ∷ us)) (a ∷ [])))
    (sym (++-assoc (a ∷ fs) (map neg (a ∷ fs)) (a ∷ [])))
    (half a (neg a) sel af sf (end-order a af) (λ eq → Data.Empty.⊥-elim (nonempty eq)) second)
  where
  second : Subdivides (neg a ∷ map neg us ++ a ∷ []) (neg a ∷ map neg fs ++ a ∷ [])
  second = subst (λ e → Subdivides (neg a ∷ map neg us ++ e ∷ []) (neg a ∷ map neg fs ++ e ∷ []))
    (neg-neg a)
    (half (neg a) (neg (neg a)) (opposite sel) (all-neg-strict {a} {fs} af) (ap-neg-strict sf)
      (end-order (neg a) (all-neg-strict {a} {fs} af)) impossible stop)
    where
    impossible : map neg us ≡ [] → Strict (neg a) (neg (neg a))
    impossible eq = Data.Empty.⊥-elim (nonempty (empty us eq))
      where
      empty : ∀ xs → map neg xs ≡ [] → xs ≡ []
      empty [] _ = refl
