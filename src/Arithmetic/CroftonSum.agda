{-# OPTIONS --safe --without-K #-}
-- Sums of sector weights over lists of consecutive ray pairs.
--
-- For a list L of rays, `adj L` (Arithmetic.CroftonSectors) is the list of
-- consecutive pairs. With φV (Arithmetic.CroftonRay) total on vectors,
--
--   wt d A B        = φV d A ⊟ φV d B                    weight of the sector (A,B) for the gap d
--   sumAdj d ps     = Σ wt d A B over (A,B) ∈ ps
--
-- Theorem `sumAdj-telescope`. sumAdj d (adj (x ∷ xs)) ≈ φV d x ⊟ φV d (lastV x xs).
-- This is `Arithmetic.CroftonPrice.chain-telescope` on vectors, with no
-- nonzero side conditions.
--
-- The Crofton integrand is |⟨u,e⟩|. On a sector (A,B) where ⟨u,e⟩ does not
-- change sign, ∫ |⟨u,e⟩| is the weight for the gap e if ⟨A+B,e⟩ > 0 and for the
-- gap −e otherwise:
--
--   signedW e (A , B) = wt e A B   if 0 < ⟨A+B,e⟩,    wt (−e) A B   otherwise
--   sumW e ps         = Σ signedW e p
--
-- `sumW-const`: if signedW e p = wt d p on every p of a list, then
-- sumW e ≈ sumAdj d. `sumW-++`: sumW of a concatenation is the ⊞ of the sums.
module Arithmetic.CroftonSum where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonRay as CR
import Arithmetic.OrderedDomainFraction as DF
open import Arithmetic.CroftonSectors using (adj; _⊞_)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec; dot; neg)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)
import Data.Rational.Properties as QP
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K
  open Lemmas K
  open Embedding E
  open DF.Fractions K E public using (Frac; _≈_; fr; ≈-refl; ≈-trans; ⊞-congʳ; ⊟-fr)
    renaming (_⊞_ to _⊞F_; _⊟_ to _⊟F_; ⊞-comm to ⊞F-comm; ⊞-congˡ to ⊞F-congˡ; ⊞-cong to ⊞F-cong;
              ⊞-assoc to ⊞F-assoc; ⊞-identityʳ to ⊞F-zeroʳ; ⊟-self to ⊟F-self)

  module WithTotal (tl : ∀ v → Σ Carrier (Lengths.IsLenK K E v)) where
    open CR.WithTotal K E tl using (φV)

    wt : Point → Vec → Vec → Frac
    wt d A B = φV d A ⊟F φV d B

    sumAdj : Point → List (Vec × Vec) → Frac
    sumAdj d []             = fr 0#
    sumAdj d ((A , B) ∷ ps) = wt d A B ⊞F sumAdj d ps

    lastV : Vec → List Vec → Vec
    lastV x []       = x
    lastV x (y ∷ ys) = lastV y ys

    sumAdj-telescope : ∀ d x xs → sumAdj d (adj (x ∷ xs)) ≈ φV d x ⊟F φV d (lastV x xs)
    sumAdj-telescope d x []       = ≈-trans {fr 0#} {φV d x ⊟F φV d x} {φV d x ⊟F φV d x} (CP.≈-sym K E {φV d x ⊟F φV d x} {fr 0#} (⊟F-self (φV d x))) (≈-refl {φV d x ⊟F φV d x})
    sumAdj-telescope d x (y ∷ ys) =
      ≈-trans {wt d x y ⊞F sumAdj d (adj (y ∷ ys))} {wt d x y ⊞F (φV d y ⊟F φV d (lastV y ys))} {φV d x ⊟F φV d (lastV y ys)}
        (⊞-congʳ {wt d x y} {sumAdj d (adj (y ∷ ys))} {φV d y ⊟F φV d (lastV y ys)} (sumAdj-telescope d y ys))
        (CP.⊟-telescope K E (φV d x) (φV d y) (φV d (lastV y ys)))

    -- Signed weights
    signedW-go : ∀ (e : Point) (A B : Vec) → Dec (0ℚ <ℚ dot (A ⊞ B) e) → Frac
    signedW-go e A B (yes _) = wt e A B
    signedW-go e A B (no _)  = wt (neg e) A B

    signedW : Point → Vec × Vec → Frac
    signedW e (A , B) = signedW-go e A B (0ℚ QP.<? dot (A ⊞ B) e)

    signedW-pos : ∀ e A B → 0ℚ <ℚ dot (A ⊞ B) e → signedW e (A , B) ≡ wt e A B
    signedW-pos e A B h = go (0ℚ QP.<? dot (A ⊞ B) e)
      where
      go : (t : Dec (0ℚ <ℚ dot (A ⊞ B) e)) → signedW-go e A B t ≡ wt e A B
      go (yes _) = refl
      go (no n)  = ⊥-elim (n h)

    signedW-neg : ∀ e A B → ¬ (0ℚ <ℚ dot (A ⊞ B) e) → signedW e (A , B) ≡ wt (neg e) A B
    signedW-neg e A B h = go (0ℚ QP.<? dot (A ⊞ B) e)
      where
      go : (t : Dec (0ℚ <ℚ dot (A ⊞ B) e)) → signedW-go e A B t ≡ wt (neg e) A B
      go (yes y) = ⊥-elim (h y)
      go (no _)  = refl

    sumW : Point → List (Vec × Vec) → Frac
    sumW e []       = fr 0#
    sumW e (p ∷ ps) = signedW e p ⊞F sumW e ps

    -- constant gap on a run
    sumW-const : ∀ e d ps → All (λ p → signedW e p ≡ wt d (proj₁ p) (proj₂ p)) ps → sumW e ps ≈ sumAdj d ps
    sumW-const e d []             []        = ≈-refl {fr 0#}
    sumW-const e d ((A , B) ∷ ps) (h ∷ hs) =
      ⊞F-cong {signedW e (A , B)} {wt d A B} {sumW e ps} {sumAdj d ps}
        (subst (λ w → signedW e (A , B) ≈ w) h (≈-refl {signedW e (A , B)}))
        (sumW-const e d ps hs)

    sumW-++ : ∀ e xs ys → sumW e (xs ++ ys) ≈ sumW e xs ⊞F sumW e ys
    sumW-++ e []       ys = CP.≈-sym K E {fr 0# ⊞F sumW e ys} {sumW e ys}
      (≈-trans {fr 0# ⊞F sumW e ys} {sumW e ys ⊞F fr 0#} {sumW e ys} (⊞F-comm (fr 0#) (sumW e ys)) (⊞F-zeroʳ (sumW e ys)))
    sumW-++ e (p ∷ xs) ys =
      ≈-trans {signedW e p ⊞F sumW e (xs ++ ys)} {signedW e p ⊞F (sumW e xs ⊞F sumW e ys)} {(signedW e p ⊞F sumW e xs) ⊞F sumW e ys}
        (⊞-congʳ {signedW e p} {sumW e (xs ++ ys)} {sumW e xs ⊞F sumW e ys} (sumW-++ e xs ys))
        (CP.≈-sym K E {(signedW e p ⊞F sumW e xs) ⊞F sumW e ys} {signedW e p ⊞F (sumW e xs ⊞F sumW e ys)}
          (⊞F-assoc (signedW e p) (sumW e xs) (sumW e ys)))
