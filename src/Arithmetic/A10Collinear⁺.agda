{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 on a line, from 1-D price laws for cuts through a common point.
--
-- Eto, The Integers We Thought We Knew, Lemmas A.8 and A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `Arithmetic.A10Collinear.Line.PriceLaws1D` demands cut-sub for every `Cut`, also when Z′ and Z⁻
-- are disjoint; with price {p, q} ≥ |pq| and price {x} ≤ 0 that is contradictory
-- (`Arithmetic.PriceLaws1DCut.cut-sub⇒⊥`). A `Cut⁺` also asks for a point of the line lying in
-- both Z′ and Z⁻. Both cuts of the trace S ∪ {L, R} ⇒ S ∪ {R} ⇒ S are of this kind: they share the
-- end points (a, cy) = min S and (c, cy) = max S. `PriceLaws1D⁺` requires cut-sub only for `Cut⁺`.
module Arithmetic.A10Collinear⁺ where

open import Arithmetic.A10Collinear
open import Arithmetic.A10Compare using (module Excess)
open import Arithmetic.A10Finite using (InSquare; far-set)
open import Arithmetic.A10Limit using (HasRoots)
open import Arithmetic.A10Trace using (farT⁺; farT⁺->)
open import Arithmetic.A6toA10 using (module Assemble)
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; _∷_; _++_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; _⊔_; _⊓_)
  renaming (_+_ to _+ℚ_; _-_ to _-ℚ_; _<_ to _<ℚ_; _≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

-- The maximum is attained.
hiS-attained : ∀ s Zs → (hiS s Zs ≡ s) ⊎ Σ Vec (λ z → z ∈ Zs × proj₁ z ≡ hiS s Zs)
hiS-attained s [] = inj₁ refl
hiS-attained s (z ∷ Zs) with Q.⊔-sel (proj₁ z) (hiS s Zs)
... | inj₁ e = inj₂ (z , here refl , sym e)
... | inj₂ e with hiS-attained s Zs
...   | inj₁ e′ = inj₁ (trans e e′)
...   | inj₂ (z′ , m , e′) = inj₂ (z′ , there m , trans e′ (sym e))

hi-attained : ∀ p Zs → Σ Vec (λ z → z ∈ (p ∷ Zs) × proj₁ z ≡ hi (p ∷ Zs))
hi-attained p Zs with hiS-attained (proj₁ p) Zs
... | inj₁ e = p , here refl , sym e
... | inj₂ (z , m , e) = z , there m , e

module Line⁺ (M : OrderedDomain) (EM : Embedding M) (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) where
  private module Ln = Line M EM cx cy ρ 0<ρ
  open Assemble M EM cx cy ρ 0<ρ
  open OrderedDomain M using (Carrier; _≤_; _+_; -_; +-mono-≤; 0#; _*_)
  open Lemmas M hiding (_<_)
  open Embedding EM using (ι; ι-+; ι-≤)
  open Lengths M EM using (IsLenK; mkLen)
  open Ln using (OnLine; w; Cut)

  -- A cut whose two parts share a point.
  record Cut⁺ (Z Z′ Z⁻ : List Vec) : Set where
    field
      cut : Cut Z Z′ Z⁻
      common : Σ Vec (λ z → z ∈ Z′ × z ∈ Z⁻)
    open Cut cut public

  R1⁺ : List Vec → List Vec → Set
  R1⁺ Z Z′ = Σ (List Vec) (Cut⁺ Z Z′)

  -- Lemmas A.8 (through a common point) and A.9 in one dimension.
  record PriceLaws1D⁺ (P : Price) : Set where
    open Price P
    field
      cut-sub : ∀ {Z Z′ Z⁻} → Cut⁺ Z Z′ Z⁻ → price Z ≤ price Z′ + price Z⁻
      flat≤ : ∀ {Z} → OnLine Z → price Z ≤ w Z

  -- Cuts through a common point are cuts.
  weaken : ∀ {P} → Ln.PriceLaws1D P → PriceLaws1D⁺ P
  weaken laws = record { cut-sub = λ c → cut-sub (Cut⁺.cut c) ; flat≤ = flat≤ }
    where open Ln.PriceLaws1D laws

  -- e Z′ ≤ e Z for a cut: w′ + w⁻ ≤ w and price Z ≤ price Z′ + w⁻.
  step1⁺ : ∀ {P} → PriceLaws1D⁺ P → ∀ {Z Z′} → R1⁺ Z Z′ →
    (w Z′ + - Price.price P Z′) ≤ (w Z + - Price.price P Z)
  step1⁺ {P} laws {Z} {Z′} (Z⁻ , c) =
    ≤-trans (≤-reflexive (solve 3 (λ a b d → (a :+ (:- d)) := ((a :+ b) :+ (:- (d :+ b)))) refl (w Z′) (w Z⁻) (price Z′)))
      (+-mono-≤ wsum (neg-antimono-≤ ps))
    where
    open S using (solve; _:+_; :-_; _:=_)
    open Price P
    open PriceLaws1D⁺ laws
    open Cut⁺ c
    wsum : w Z′ + w Z⁻ ≤ w Z
    wsum = ≤-trans (≤-reflexive (sym (ι-+ _ _))) (ι-≤ widths)
    ps : price Z ≤ price Z′ + w Z⁻
    ps = ≤-trans (cut-sub c) (+-mono-≤ ≤-refl (flat≤ on-Z⁻))

  module For⁺ (x : Vec) (xs : List Vec) (inbox : InSquare cx cy ρ (x ∷ xs)) (onl : OnLine (x ∷ xs)) where
    open Ln.For x xs inbox onl

    -- The cuts of S ∪ {L, R} and S ∪ {R} share the end points of S.
    module Cuts⁺ (t : ℚ) (ρ<t : ρ <ℚ t) where
      open Cuts t ρ<t

      pt-on : ∀ {z} → z ∈ S → z ≡ (proj₁ z , cy)
      pt-on {z} m = cong (proj₁ z ,_) (onl m)

      a-mem : (a , cy) ∈ S
      a-mem with lo-attained x xs
      ... | z , m , e = subst′ m (trans (pt-on m) (cong (_, cy) e))
        where subst′ : ∀ {u v} → u ∈ S → u ≡ v → v ∈ S
              subst′ i refl = i

      c-mem : (c , cy) ∈ S
      c-mem with hi-attained x xs
      ... | z , m , e = subst′ m (trans (pt-on m) (cong (_, cy) e))
        where subst′ : ∀ {u v} → u ∈ S → u ≡ v → v ∈ S
              subst′ i refl = i

      cut1⁺ : Cut⁺ S′ S₁ Lm
      cut1⁺ = record { cut = cut1 ; common = (a , cy) , ∈-++⁺ˡ a-mem , there (here refl) }

      cut2⁺ : Cut⁺ S₁ S Rm
      cut2⁺ = record { cut = cut2 ; common = (c , cy) , c-mem , here refl }

    colData-of⁺ : ∀ (P : Price) → PriceLaws1D⁺ P → Col.ColData P S
    colData-of⁺ P laws = record
      { w = w
      ; R′ = R1⁺
      ; step = step1⁺ laws
      ; trace = λ e 0<e → trace e 0<e
      ; hex = λ e 0<e {a′} la → hex e 0<e la
      }
      where
      trace : ∀ (e : ℚ) (0<e : 0ℚ <ℚ e) → Excess.CutTrace M (λ Z → w Z + - Price.price P Z) R1⁺ S (far-set cx cy ρ 0<ρ S e 0<e)
      trace e 0<e = record
        { Z_k = S
        ; cuts = (Cuts.Lm t ρ<t , Cuts⁺.cut1⁺ t ρ<t) ◅ (Cuts.Rm t ρ<t , Cuts⁺.cut2⁺ t ρ<t) ◅ ε
        ; same = refl }
        where
        t = farT⁺ ρ e 0<e
        ρ<t = farT⁺-> ρ e 0<e 0<ρ
      hex : ∀ (e : ℚ) (0<e : 0ℚ <ℚ e) {a′} → IsLenK (farT⁺ ρ e 0<e -ℚ ρ , ρ) a′ →
        w (far-set cx cy ρ 0<ρ S e 0<e) ≤ ι (ρ +ℚ ρ) + (a′ + a′)
      hex e 0<e {a′} (mkLen 0≤a sq) =
        ≤-trans (ι-≤ (Cuts.width-S′ t ρ<t))
        (≤-trans (≤-reflexive (trans (ι-+ _ _) (cong (ι (ρ +ℚ ρ) +_) (ι-+ _ _))))
          (+-mono-≤ ≤-refl (+-mono-≤ u≤a u≤a)))
        where
        t = farT⁺ ρ e 0<e
        ρ<t = farT⁺-> ρ e 0<e 0<ρ
        u≤a : ι (t -ℚ ρ) ≤ a′
        u≤a = Ln.len-lower (t -ℚ ρ) ρ 0≤a sq

    -- Lemma A.10 for S on the line y = cy: the width of the segment is at most the price.
    a10-collinear⁺ : ∀ (P : Price) → PriceLaws1D⁺ P → HasRoots M EM →
      NoInfinitesimals (Lengths.group M EM) ι → ι (width S) ≤ Price.price P S
    a10-collinear⁺ P laws hr NI = Col.Of.a10-col P S (colData-of⁺ P laws) hr NI

    colData-of : ∀ (P : Price) → Ln.PriceLaws1D P → Col.ColData P S
    colData-of P laws = colData-of⁺ P (weaken laws)
