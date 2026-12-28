{-# OPTIONS --safe --without-K #-}
-- The radical tower ℚ[√p₁]…[√pₖ] as an ordered domain.
--
-- A list ps = p ∷ ps′ of positive rationals defines K(ps) = K(ps′)[√p]
-- (Arithmetic.RadicalOrderOver), with K([]) = ℚ.
--
-- Independence. `Indep ps e` says that e·∏I is not a square in ℚ for every
-- sub-list I of ps, written as the two-branch recursion
--   Indep []       e = e is not a square in ℚ
--   Indep (p ∷ ps) e = Indep ps e × Indep ps (p e).
-- `Good ps` says that p_j ·∏I is not a square in ℚ for every I ⊆ {p_{j+1},…}:
-- no nonempty product of distinct radicands is a square.
--
-- Theorem `tower`. Good ps gives an ordered domain K(ps) with an embedding
-- ι : ℚ → K(ps) such that Indep ps e implies a² = ι e · b² ⇒ a = b = 0 in
-- K(ps). The proof is induction on ps with the step lemma of
-- Arithmetic.RadicalIrrStep, which supplies the K(ps′)-hypotheses for e, p
-- and p e. The induction is elementary; it does not pass through the
-- linear independence of square roots over ℚ.
module Arithmetic.RadicalTowerOrder where

open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainEmbedding using (Embedding)
open import Arithmetic.RadicalIrrStep using (Irr; module Step)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_; _+_; _≤_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

Pos : ℚ → Set
Pos p = 0ℚ ≤ p × 0ℚ ≢ p

Indep : List ℚ → ℚ → Set
Indep []       e = Irr ℚ-domain e
Indep (p ∷ ps) e = Indep ps e × Indep ps (p * e)

Good : List ℚ → Set
Good []       = ⊤
Good (p ∷ ps) = Good ps × (Pos p × Indep ps p)

-- A tower level: an ordered domain with ℚ embedded, in which every
-- independent radicand stays irrational.
record Level (ps : List ℚ) : Set₁ where
  field
    K   : OrderedDomain
    embedding : Embedding K
    irr : ∀ e → Indep ps e → Irr K (Embedding.ι embedding e)

base : Level []
base = record
  { K = ℚ-domain
  ; embedding = record
    { ι = λ x → x ; ι-0 = refl ; ι-1 = refl ; ι-+ = λ _ _ → refl ; ι-* = λ _ _ → refl
    ; ι-≤ = λ h → h ; ι-inj0 = λ h → h }
  ; irr = λ e I → I }

next : ∀ {ps} → Level ps → ∀ p → Pos p → Indep ps p → Level (p ∷ ps)
next {ps} L p pos Ip = record { K = S.E.extension ; embedding = emb′ ; irr = irr′ }
  where
  open Level L
  open Embedding embedding
  open OrderedDomain K using (0#)
  open Lemmas K using (_<_; ≤-trans; ≤-reflexive)
  q = ι p
  0<q : 0# < q
  0<q = ≤-trans (≤-reflexive (sym ι-0)) (ι-≤ (proj₁ pos)) , λ e → proj₂ pos (sym (ι-inj0 (sym e)))
  module S = Step K q 0<q (irr p Ip)
  open S.E using (emb-⊗; emb-⊕; emb-≤; emb)

  emb′ : Embedding S.E.extension
  emb′ = record
    { ι = λ x → emb (ι x)
    ; ι-0 = cong emb ι-0
    ; ι-1 = cong emb ι-1
    ; ι-+ = λ x y → trans (cong emb (ι-+ x y)) (sym (emb-⊕ (ι x) (ι y)))
    ; ι-* = λ x y → trans (cong emb (ι-* x y)) (sym (emb-⊗ (ι x) (ι y)))
    ; ι-≤ = λ h → emb-≤ (ι-≤ h)
    ; ι-inj0 = λ h → ι-inj0 (cong proj₁ h) }

  irr′ : ∀ e → Indep (p ∷ ps) e → Irr S.E.extension (emb (ι e))
  irr′ e (Ie , Ipe) = S.step (ι e) (irr e Ie) (subst (Irr K) (ι-* p e) (irr (p * e) Ipe))

tower : ∀ ps → Good ps → Level ps
tower []       _                 = base
tower (p ∷ ps) (G , pos , Ip) = next (tower ps G) p pos Ip
