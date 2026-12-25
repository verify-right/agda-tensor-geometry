{-# OPTIONS --safe --without-K #-}
-- Refinement of the ray list: the price depends on the rays only through refinement.
--
-- A ray list R = A₀ , A₁ , … , Aₙ is refined by R′ when R′ is obtained by
-- inserting, between each consecutive pair (A , B), extra rays C strictly inside
-- the cone of A and B: C = aA + bB with a, b > 0 (`Subdivides`). The pairs of
-- the chain A , C₁ , … , Cₖ , B then satisfy `Inside (A , B)`: the sum of two
-- consecutive chain rays is sA + tB with s, t > 0 (`chain-inside`). No order
-- of the extra rays is needed for this.
--
-- If a ray C lies strictly between A and B in angle, that is
-- 0 < cross A B, 0 < cross A C, 0 < cross C B, then C is in the open cone of
-- A and B (`strict-cone`, Cramer's rule).
--
-- Theorem `price-refines`. If the sites keep their order on every sector of R
-- (`SiteCompat`, proved for the standard rays by Arithmetic.CroftonSiteCompat)
-- and R′ subdivides R, the price over the sectors of R′ is ≋ the price over
-- the sectors of R. Corollary `price-refines-rays`: for the actual
-- `price rk sites`. This is invariance under refinement of the rays, not under
-- a change of placement.
module Arithmetic.CroftonRefineRays where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CroftonRefine using (SiteCompat; Inside; chainOf; module WithTotal)
open import Arithmetic.CroftonRefineOrder using (comb)
open import Arithmetic.CroftonSectors using (adj; cyc; rays; sectors) renaming (_⊞_ to _⊞v_)
open import Arithmetic.CroftonSiteCompat using (sectors-siteCompat-all)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonPrice as CP
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec; cross)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; _<_)
import Data.Rational.Base as QB
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Rays strictly inside a cone; chains inside a sector

-- C = aA + bB with a, b > 0
StrictCone : Vec → Vec → Vec → Set
StrictCone A B C = Σ ℚ λ a → Σ ℚ λ b → (0ℚ < a) × (0ℚ < b) × (C ≡ comb a b A B)

private
  0<1 : 0ℚ < 1ℚ
  0<1 = Q.positive⁻¹ 1ℚ

  comb-A : ∀ A B → A ≡ comb 1ℚ 0ℚ A B
  comb-A (a₁ , a₂) (b₁ , b₂) = cong₂ _,_ (go a₁ b₁) (go a₂ b₂)
    where go : ∀ a b → a ≡ 1ℚ * a + 0ℚ * b
          go = solve-∀

  comb-B : ∀ A B → B ≡ comb 0ℚ 1ℚ A B
  comb-B (a₁ , a₂) (b₁ , b₂) = cong₂ _,_ (go a₁ b₁) (go a₂ b₂)
    where go : ∀ a b → b ≡ 0ℚ * a + 1ℚ * b
          go = solve-∀

  -- (aA + bB) + (a′A + b′B) = (a + a′)A + (b + b′)B
  comb-⊞ : ∀ A B a b a′ b′ → comb a b A B ⊞v comb a′ b′ A B ≡ comb (a + a′) (b + b′) A B
  comb-⊞ (a₁ , a₂) (b₁ , b₂) a b a′ b′ = cong₂ _,_ (go a b a′ b′ a₁ b₁) (go a b a′ b′ a₂ b₂)
    where go : ∀ a b a′ b′ x y →
                 (a * x + b * y) + (a′ * x + b′ * y) ≡ (a + a′) * x + (b + b′) * y
          go = solve-∀

  0<+≤ : ∀ {a b} → 0ℚ < a → 0ℚ ≤ b → 0ℚ < a + b
  0<+≤ {a} {b} ha hb = Q.<-≤-trans ha (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ a))) (Q.+-monoʳ-≤ a hb))

  0<≤+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ < b → 0ℚ < a + b
  0<≤+ {a} {b} ha hb = Q.<-≤-trans hb (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ b))) (Q.+-monoˡ-≤ b ha))

-- Consecutive rays x = aA + bB (a > 0, b ≥ 0), strict-cone rays cs, then B:
-- every consecutive pair is Inside (A , B).
chain-inside : ∀ A B x a b → 0ℚ < a → 0ℚ ≤ b → x ≡ comb a b A B → ∀ cs →
  All (StrictCone A B) cs → All (Inside (A , B)) (adj (x ∷ cs ++ B ∷ []))
chain-inside A B x a b ha hb ex [] [] =
  (a + 0ℚ , b + 1ℚ , subst (0ℚ <_) (sym (Q.+-identityʳ a)) ha ,
    0<≤+ hb 0<1 ,
    subst₂′ (comb-⊞ A B a b 0ℚ 1ℚ)) ∷ []
  where
  subst₂′ : comb a b A B ⊞v comb 0ℚ 1ℚ A B ≡ comb (a + 0ℚ) (b + 1ℚ) A B →
            x ⊞v B ≡ comb (a + 0ℚ) (b + 1ℚ) A B
  subst₂′ h = trans (cong₂ _⊞v_ ex (comb-B A B)) h
chain-inside A B x a b ha hb ex (y ∷ cs) ((a′ , b′ , ha′ , hb′ , ey) ∷ hs) =
  (a + a′ , b + b′ , 0<+≤ ha (Q.<⇒≤ ha′) , 0<≤+ hb hb′ ,
    trans (cong₂ _⊞v_ ex ey) (comb-⊞ A B a b a′ b′))
  ∷ chain-inside A B y a′ b′ ha′ (Q.<⇒≤ hb′) ey cs hs

-- The chain from A to B through strict-cone rays is Inside (A , B).
chain-inside′ : ∀ A B cs → All (StrictCone A B) cs → All (Inside (A , B)) (adj (A ∷ cs ++ B ∷ []))
chain-inside′ A B cs hs = chain-inside A B A 1ℚ 0ℚ 0<1 (Q.≤-refl) (comb-A A B) cs hs

-- Cramer's rule: a ray strictly between A and B in angle is in the open cone.
strict-cone : ∀ A B C → 0ℚ < cross A B → 0ℚ < cross A C → 0ℚ < cross C B → StrictCone A B C
strict-cone A@(a₁ , a₂) B@(b₁ , b₂) C@(c₁ , c₂) hx hAC hCB = go (QB.positive hx)
  where
  x = cross A B
  go : QB.Positive x → StrictCone A B C
  go P = (cross C B * i) , (cross A C * i) ,
         Q.positive⁻¹ (cross C B * i) {{Q.pos*pos⇒pos (cross C B) {{QB.positive hCB}} i {{iP}}}} ,
         Q.positive⁻¹ (cross A C * i) {{Q.pos*pos⇒pos (cross A C) {{QB.positive hAC}} i {{iP}}}} ,
         cong₂ _,_ cr₁ cr₂
    where
    nz = Q.pos⇒nonZero x {{P}}
    i = QB.1/_ x {{nz}}
    iP : QB.Positive i
    iP = Q.1/pos⇒pos x {{P}}
    inv : i * x ≡ 1ℚ
    inv = Q.*-inverseˡ x {{nz}}
    -- c = (i·x)·c, and x·c = cross C B · a + cross A C · b componentwise
    cr₁ : c₁ ≡ (cross C B * i) * a₁ + (cross A C * i) * b₁
    cr₁ = trans (trans (sym (Q.*-identityˡ c₁)) (cong (_* c₁) (sym inv))) (poly₁ i a₁ a₂ b₁ b₂ c₁ c₂)
      where
      poly₁ : ∀ i a₁ a₂ b₁ b₂ c₁ c₂ →
        (i * (a₁ * b₂ - a₂ * b₁)) * c₁ ≡
        (((c₁ * b₂ - c₂ * b₁)) * i) * a₁ + ((a₁ * c₂ - a₂ * c₁) * i) * b₁
      poly₁ = solve-∀
    cr₂ : c₂ ≡ (cross C B * i) * a₂ + (cross A C * i) * b₂
    cr₂ = trans (trans (sym (Q.*-identityˡ c₂)) (cong (_* c₂) (sym inv))) (poly₂ i a₁ a₂ b₁ b₂ c₁ c₂)
      where
      poly₂ : ∀ i a₁ a₂ b₁ b₂ c₁ c₂ →
        (i * (a₁ * b₂ - a₂ * b₁)) * c₂ ≡
        (((c₁ * b₂ - c₂ * b₁)) * i) * a₂ + ((a₁ * c₂ - a₂ * c₁) * i) * b₂
      poly₂ = solve-∀

------------------------------------------------------------------------
-- Subdivision of a ray list

-- R′ is R with strict-cone rays inserted between consecutive rays.
data Subdivides : List Vec → List Vec → Set where
  stop : ∀ {A} → Subdivides (A ∷ []) (A ∷ [])
  step : ∀ {A B R R′ cs} → All (StrictCone A B) cs → Subdivides (B ∷ R) (B ∷ R′) →
         Subdivides (A ∷ B ∷ R) (A ∷ cs ++ B ∷ R′)

adj-++ : ∀ x cs B R → adj (x ∷ cs ++ B ∷ R) ≡ adj (x ∷ cs ++ B ∷ []) ++ adj (B ∷ R)
adj-++ x []       B R = refl
adj-++ x (y ∷ cs) B R = cong ((x , y) ∷_) (adj-++ y cs B R)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; 0#)
  open Lengths K E using (IsLenK)
  private
    Frac = CP.Frac K E
    fr = CP.fr K E
    infix 4 _≈_
    _≈_ : Frac → Frac → Set
    _≈_ = CP._≈_ K E
    infixl 6 _⊞_
    _⊞_ : Frac → Frac → Frac
    _⊞_ = CP._⊞_ K E
    ≈-refl : ∀ {x} → x ≈ x
    ≈-refl {x} = CP.≈-refl K E {x}
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
    ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}
    ⊞-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x ⊞ y ≈ x′ ⊞ y′
    ⊞-cong {x} {x′} {y} {y′} = CS.⊞F-cong K E {x} {x′} {y} {y′}

  module WithTotalRays (tl : ∀ v → Σ Carrier (IsLenK v)) where
    open WithTotal K E tl using (priceOver; price-++; refine-price)
    open TS.WithTotal K E tl using (price)

    -- One sector with a strict-cone chain.
    price-chain : ∀ rk sites A B cs → SiteCompat sites (A , B) → All (StrictCone A B) cs →
      TS._≋_ K E (priceOver rk sites (adj (A ∷ cs ++ B ∷ []))) (priceOver rk sites ((A , B) ∷ []))
    price-chain rk sites A B cs cp hcs n =
      subst (λ M → TS.coeff K E n (priceOver rk sites M) ≈ TS.coeff K E n (priceOver rk sites ((A , B) ∷ [])))
        (LP.++-identityʳ (adj (A ∷ cs ++ B ∷ [])))
        (refine-price rk sites (λ _ → cs) ((A , B) ∷ []) ((cp , chain-inside′ A B cs hcs) ∷ []) n)

    -- Theorem. The price over the sectors of a subdivided ray list equals the price
    -- over the sectors of the ray list, if the sites keep their order on each sector.
    price-refines : ∀ rk sites {R R′} → Subdivides R R′ → All (SiteCompat sites) (adj R) →
      TS._≋_ K E (priceOver rk sites (adj R′)) (priceOver rk sites (adj R))
    price-refines rk sites stop [] n = ≈-refl {fr 0#}
    price-refines rk sites (step {A} {B} {R} {R′} {cs} hcs sub) (cp ∷ cps) n =
      subst (λ M → TS.coeff K E n (priceOver rk sites M) ≈ TS.coeff K E n (priceOver rk sites ((A , B) ∷ adj (B ∷ R))))
        (sym (adj-++ A cs B R′))
        (≈-trans {TS.coeff K E n (priceOver rk sites (adj (A ∷ cs ++ B ∷ []) ++ adj (B ∷ R′)))}
          {TS.coeff K E n (priceOver rk sites (adj (A ∷ cs ++ B ∷ []))) ⊞ TS.coeff K E n (priceOver rk sites (adj (B ∷ R′)))}
          {TS.coeff K E n (priceOver rk sites ((A , B) ∷ adj (B ∷ R)))}
          (price-++ rk sites (adj (A ∷ cs ++ B ∷ [])) (adj (B ∷ R′)) n)
          (≈-trans {TS.coeff K E n (priceOver rk sites (adj (A ∷ cs ++ B ∷ []))) ⊞ TS.coeff K E n (priceOver rk sites (adj (B ∷ R′)))}
            {TS.coeff K E n (priceOver rk sites ((A , B) ∷ [])) ⊞ TS.coeff K E n (priceOver rk sites (adj (B ∷ R)))}
            {TS.coeff K E n (priceOver rk sites ((A , B) ∷ adj (B ∷ R)))}
            (⊞-cong {TS.coeff K E n (priceOver rk sites (adj (A ∷ cs ++ B ∷ [])))}
              {TS.coeff K E n (priceOver rk sites ((A , B) ∷ []))}
              {TS.coeff K E n (priceOver rk sites (adj (B ∷ R′)))}
              {TS.coeff K E n (priceOver rk sites (adj (B ∷ R)))}
              (price-chain rk sites A B cs cp hcs n) (price-refines rk sites sub cps n))
            (CP.≈-sym K E {TS.coeff K E n (priceOver rk sites ((A , B) ∷ adj (B ∷ R)))}
              {TS.coeff K E n (priceOver rk sites ((A , B) ∷ [])) ⊞ TS.coeff K E n (priceOver rk sites (adj (B ∷ R)))}
              (price-++ rk sites ((A , B) ∷ []) (adj (B ∷ R)) n))))

    -- Corollary. The actual price of the sites, computed over any subdivision of the standard
    -- ray list (given as the closed list L with `adj L` = `sectors sites`).
    price-refines-rays : ∀ rk sites {L L′} → adj L ≡ sectors sites → Subdivides L L′ →
      TS._≋_ K E (priceOver rk sites (adj L′)) (price rk sites)
    price-refines-rays rk sites {L} {L′} eq sub =
      subst (λ S → TS._≋_ K E (priceOver rk sites (adj L′)) (priceOver rk sites S)) eq
        (price-refines rk sites sub (subst (All (SiteCompat sites)) (sym eq) (sectors-siteCompat-all sites)))
