{-# OPTIONS --safe --without-K #-}
-- The hexagon bound for lists off the line y = cy, in M.
--
-- Eto, The Integers We Thought We Knew, Lemmas A.6(d) and A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Let S lie in the square of half-side ρ about (cx, cy) and not on the line y = cy, and let
-- S′ = S ∪ {L, R} with L = (cx − t, cy), R = (cx + t, cy), t = farT⁺ ρ ε. Then L, R and a point
-- of S off the line are not collinear (orient L R z = 2t (z_y − cy)), so S′ has a rational hull
-- (Arithmetic.RatHullOf.ratHull). Its half perimeter is wL S′ (Arithmetic.A10EdgeTotal.wL-measured),
-- and Arithmetic.ClipChain.per-mono bounds its perimeter by that of the hexagon, whose lengths
-- exist in M. The proof does not use that S is collinear.
--
--   hex-off   wL (S ∪ {L, R}) ≤ ι(2ρ) + (a + a)   for the length a of (t − ρ, ρ).
--
-- `A10AllFinal.HexOffT δL lp` is this statement (it is opaque there, so it cannot be proved
-- from outside that module).
open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.HexagonHalfPerimeter using (hexagon-half)
open import Arithmetic.A10Finite using (RatHull; Measured; InSquare; far-set; poly; start; sites; covers; noncol)
open import Arithmetic.A10Trace using (farT⁺; farT⁺->)
import Arithmetic.A10EdgeTotal as T
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.FarPointHexagon using (hexagon; SW; L; R; far-in-hull)
open import Arithmetic.FarPointHexagonPer using (hexagon-per)
open import Arithmetic.Halving using (DistribOverSum)
import Arithmetic.ListPrice as LP
open import Arithmetic.Orientation using (orient)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.A10Limit using (HasRoots)
open import Arithmetic.RatHullOf using (ratHull)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; _∷_; []; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; _×_; Σ; ∃; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_; _≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; subst₂; cong)
open import Relation.Nullary using (¬_; Dec; yes; no)

module Arithmetic.ColOffHexProof (M : OrderedDomain) (EM : Embedding M)
  (NI : NoInfinitesimals (Lengths.group M EM) (Embedding.ι EM)) (hr : HasRoots M EM)
  (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v))
  (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec) where

private
  module RD = OrderedDomain M
  module LR = Lemmas M
  module Len = Lengths M EM
  open Embedding EM using (ι)
  G = Len.group
  Sc = Len.scaling
  Lg = Len.lengths

  D : DistribOverSum G Sc
  D a u v = IsCommutativeRing.distribˡ RD.isCommutativeRing (ι a) u v

  ℓ : Vec → RD.Carrier
  ℓ e = proj₁ (total e)

  isℓ : ∀ e → Len.IsLenK e (ℓ e)
  isℓ e = proj₂ (total e)

  S : List Vec
  S = x ∷ xs


-- A point of a list off the line y = cy, from the decidability of equality in ℚ.
off-witness : ∀ Z → ¬ (∀ {z} → z ∈ Z → proj₂ z ≡ cy) → Σ Vec λ z → z ∈ Z × ¬ proj₂ z ≡ cy
off-witness [] h = ⊥-elim (h (λ ()))
off-witness (z ∷ Z) h with proj₂ z Q.≟ cy
... | no ¬e = z , here refl , ¬e
... | yes e with off-witness Z (λ m → h (λ { (here refl) → e ; (there m′) → m m′ }))
...   | w , m , ¬e = w , there m , ¬e

-- L, R and a point off the line y = cy are not collinear.
nc-off : ∀ (t : ℚ) (0<t : 0ℚ <ℚ t) (ρ<t : ρ <ℚ t) z → ¬ proj₂ z ≡ cy →
  ¬ orient (L cx cy ρ t 0<ρ ρ<t) (R cx cy ρ t 0<ρ ρ<t) z ≡ 0ℚ
nc-off t 0<t ρ<t (z₁ , z₂) ne o = ne (trans (sym (back z₂ cy)) (trans (cong (ℚ._+ cy) d≡0) (Q.+-identityˡ cy)))
  where
  0<2t : 0ℚ <ℚ t ℚ.+ t
  0<2t = subst (_<ℚ t ℚ.+ t) (Q.+-identityˡ 0ℚ) (Q.+-mono-< 0<t 0<t)
  lem : ∀ cx cy t z₁ z₂ →
    ((cx ℚ.+ t) ℚ.- (cx ℚ.- t)) ℚ.* (z₂ ℚ.- cy) ℚ.- (cy ℚ.- cy) ℚ.* (z₁ ℚ.- (cx ℚ.- t)) ≡ (t ℚ.+ t) ℚ.* (z₂ ℚ.- cy)
  lem = solve-∀
  back : ∀ a b → (a ℚ.- b) ℚ.+ b ≡ a
  back = solve-∀
  eq : (t ℚ.+ t) ℚ.* (z₂ ℚ.- cy) ≡ 0ℚ
  eq = trans (sym (lem cx cy t z₁ z₂)) o
  instance _ = ℚ.positive 0<2t
  d≤0 : z₂ ℚ.- cy ≤ℚ 0ℚ
  d≤0 = Q.*-cancelˡ-≤-pos (t ℚ.+ t) (Q.≤-reflexive (trans eq (sym (Q.*-zeroʳ (t ℚ.+ t)))))
  0≤d : 0ℚ ≤ℚ z₂ ℚ.- cy
  0≤d = Q.*-cancelˡ-≤-pos (t ℚ.+ t) (Q.≤-reflexive (trans (Q.*-zeroʳ (t ℚ.+ t)) (sym eq)))
  d≡0 : z₂ ℚ.- cy ≡ 0ℚ
  d≡0 = Q.≤-antisym d≤0 0≤d

-- The bound.
module _ (inbox : InSquare cx cy ρ S) (off : ¬ (∀ {z} → z ∈ S → proj₂ z ≡ cy)) where
  open T M EM NI hr total using (wL-measured; measured-total)

  HexOff : ∀ δL → LP.ListPrice G δL → Set
  HexOff δL lp = ∀ ε (0<ε : 0ℚ <ℚ ε) {a} → Len.IsLenK (farT⁺ ρ ε 0<ε ℚ.- ρ , ρ) a →
    RD._≤_ (Over.wL G Lg Sc D Len.homogeneous ℓ isℓ total δL lp (far-set cx cy ρ 0<ρ S ε 0<ε))
           (RD._+_ (ι (ρ ℚ.+ ρ)) (RD._+_ a a))

  private
    nc : ∀ ε (0<ε : 0ℚ <ℚ ε) → NonCollinear (far-set cx cy ρ 0<ρ S ε 0<ε)
    nc ε 0<ε with off-witness S off
    ... | z , m , ne = L cx cy ρ t 0<ρ ρ<t , R cx cy ρ t 0<ρ ρ<t , z ,
      there (∈-++⁺ʳ xs (here refl)) , there (∈-++⁺ʳ xs (there (here refl))) , ∈-++⁺ˡ m ,
      nc-off t (Q.<-trans 0<ρ ρ<t) ρ<t z ne
      where
      t = farT⁺ ρ ε 0<ε
      ρ<t = farT⁺-> ρ ε 0<ε 0<ρ

    opaque
      rh : ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ S ε 0<ε)
      rh ε 0<ε = ratHull x (xs ++ L cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) ∷
        R cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) ∷ []) (nc ε 0<ε)

    W≤hex : ∀ ε (0<ε : 0ℚ <ℚ ε) {a} → Len.IsLenK (farT⁺ ρ ε 0<ε ℚ.- ρ , ρ) a →
      RD._≤_ (Measured.W (measured-total (rh ε 0<ε))) (RD._+_ (ι (ρ ℚ.+ ρ)) (RD._+_ a a))
    W≤hex ε 0<ε la = hexagon-half M EM total cx cy ρ 0<ρ (farT⁺ ρ ε 0<ε) (farT⁺-> ρ ε 0<ε 0<ρ) la (rh ε 0<ε)
      (measured-total (rh ε 0<ε))
      (λ m → far-in-hull cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) S inbox m)

  hex-off : ∀ δL (lp : LP.ListPrice G δL) → HexOff δL lp
  hex-off δL lp ε 0<ε {a} la = LR.≤-trans (LR.≤-reflexive eqW) (W≤hex ε 0<ε la)
    where
    eqW : Over.wL G Lg Sc D Len.homogeneous ℓ isℓ total δL lp (far-set cx cy ρ 0<ρ S ε 0<ε)
        ≡ Measured.W (measured-total (rh ε 0<ε))
    eqW = wL-measured δL lp (rh ε 0<ε)
