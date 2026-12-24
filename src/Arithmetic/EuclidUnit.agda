{-# OPTIONS --safe --without-K #-}
-- The unit vector of a rational edge in K².
--
-- For a rational vector e ≠ 0 with a length N = ℓ e in K (N ≥ 0, N² = ι ‖e‖²) and q ∈ ℚ with
-- q ‖e‖² = 1, put b = (ι q · N) · ι e.  No inverse in K is needed: 1/N = ι q · N.  Then
--
--   N · b = ι e,      ⟨b,b⟩ = 1,      Upper e ⇒ Upper b.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.OrderedOperations using (standard; Operations; module Laws)
module Arithmetic.EuclidUnit (K : OrderedDomain) (E : Embedding K) where

open OrderedDomain K
open Lemmas K hiding (_<_)
open Operations (standard K) using (_<_)
open Embedding E
open S using (solve; _:+_; _:*_; :-_; _:=_; con)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EuclidLength using (norm²)
open import Arithmetic.UnitChord K using (V; dotV; Unit; pos-cancel)
import Arithmetic.ProjectionChain as R
import Arithmetic.ProjectionChainEmbed K E as Em
import Arithmetic.ProjectionChainOver K (standard K) as P
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ) renaming (_*_ to _*ℚ_; _+_ to _+ℚ_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
private module L = Laws K (standard K)

uvec : ℚ → Carrier → Point → V
uvec q N (e₁ , e₂) = (ι q * N) * ι e₁ , (ι q * N) * ι e₂

private
  ι-norm² : ∀ e → ι (norm² e) ≡ ι (proj₁ e) * ι (proj₁ e) + ι (proj₂ e) * ι (proj₂ e)
  ι-norm² (e₁ , e₂) = trans (ι-+ _ _) (cong₂ _+_ (ι-* e₁ e₁) (ι-* e₂ e₂))

  ι-q : ∀ {q e} → q *ℚ norm² e ≡ 1ℚ → ι q * ι (norm² e) ≡ 1#
  ι-q h = trans (sym (ι-* _ _)) (trans (cong ι h) ι-1)

-- N · b = ι e.
scale-uvec : ∀ q N e → q *ℚ norm² e ≡ 1ℚ → N * N ≡ ι (norm² e) →
  N * proj₁ (uvec q N e) ≡ ι (proj₁ e) × N * proj₂ (uvec q N e) ≡ ι (proj₂ e)
scale-uvec q N (e₁ , e₂) h sq = go (ι e₁) , go (ι e₂)
  where
  go : ∀ x → N * ((ι q * N) * x) ≡ x
  go x = trans (solve 3 (λ q N x → (N :* ((q :* N) :* x)) := ((q :* (N :* N)) :* x)) refl (ι q) N x)
           (trans (cong (λ t → (ι q * t) * x) sq)
             (trans (cong (λ t → t * x) (ι-q {e = e₁ , e₂} h))
               (solve 1 (λ x → (con (+ 1) :* x) := x) refl x)))

unit-uvec : ∀ q N e → q *ℚ norm² e ≡ 1ℚ → N * N ≡ ι (norm² e) → Unit (uvec q N e)
unit-uvec q N e@(e₁ , e₂) h sq =
  trans (solve 4 (λ a N x y → (((a :* N) :* x) :* ((a :* N) :* x) :+ ((a :* N) :* y) :* ((a :* N) :* y)) :=
                    (((a :* a) :* (N :* N)) :* (x :* x :+ y :* y))) refl (ι q) N (ι e₁) (ι e₂))
    (trans (cong₂ (λ s t → ((ι q * ι q) * s) * t) sq (sym (ι-norm² e)))
      (trans (solve 2 (λ a s → (((a :* a) :* s) :* s) := ((a :* s) :* (a :* s))) refl (ι q) (ι (norm² e)))
        (trans (cong (λ t → t * t) (ι-q {e = e} h)) (solve 0 ((con (+ 1)) :* (con (+ 1)) := con (+ 1)) refl))))
