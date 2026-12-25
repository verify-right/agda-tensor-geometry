{-# OPTIONS --safe --without-K #-}
-- The Crofton price of any number of sites whose cuts all have rank r.
--
-- On a sector (A , B) the sites are sorted a ∷ b ∷ bs by ⟨A+B,·⟩. The cut terms
-- of the sector (Arithmetic.CroftonPrice.cutTerms) are the gaps
-- wt (b−a), wt (c−b), … , all of rank r. By additivity of wt in the gap
-- (Arithmetic.CroftonWeightAlgebra) the gaps telescope:
--
--   gap-sum   sumF (gapW a (b ∷ bs)) ≈ wt (last − a)        the width of the sector.
--
-- Hence the price depends on the sector only through its width. The price is a
-- formal sum (Arithmetic.CroftonTwoSitePrice.≋), not a logarithm evaluation.
--
-- Theorem `equal-rank-price`. Let G be a function on sectors with
--   * every cut of every sorted list has rank r (`EqRank`),
--   * on each sector, width ⊞ width ≈ G sector (`Facts`), and
--   * quarter (Σ_sectors G) ≈ W.
-- Then  price rk sites ≋ (r , half W) ∷ [].
--
-- A client proves the last two hypotheses from the geometry of its sites:
-- Arithmetic.CroftonThreeSitePrice does so with W = ℓ₁ ⊞ ℓ₂ ⊞ ℓ₃, and
-- Arithmetic.CroftonFourSitePrice with the four edges of a convex quadrilateral.
module Arithmetic.CroftonEqualRankPrice where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonFracMonoid as FM
import Arithmetic.CroftonPrice as CP
open CP using (LogSum; cutTerms)
open import Arithmetic.CroftonSectors using (_⊟_; sectors; orderOn) renaming (_⊞_ to _⊞v_)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWeightAlgebra as WA
import Arithmetic.CroftonWire as CW
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec)
import Algebra.Solver.CommutativeMonoid as Sol
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AP
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec)

-- Every cut of the form pre ++ [p], made of points satisfying P, has rank r.
EqRank : (List Point → ℕ) → ℕ → (Point → Set) → Set
EqRank rk r P = ∀ pre p → All P (pre ++ p ∷ []) → rk (pre ++ p ∷ []) ≡ r

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; 0#)
  open Lengths K E using (IsLenK)
  open CP.Frac
  private
    Frac = CP.Frac K E
    fr = CP.fr K E
    infix 4 _≈_
    infixl 6 _⊞_
    _≈_ : Frac → Frac → Set
    _≈_ = CP._≈_ K E
    _⊞_ : Frac → Frac → Frac
    _⊞_ = CP._⊞_ K E
    ≈-refl : ∀ {x} → x ≈ x
    ≈-refl {x} = CP.≈-refl K E {x}
    ≈-sym : ∀ {x y} → x ≈ y → y ≈ x
    ≈-sym {x} {y} = CP.≈-sym K E {x} {y}
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
    ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}
    ⊞-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x ⊞ y ≈ x′ ⊞ y′
    ⊞-cong {x} {x′} {y} {y′} = CS.⊞F-cong K E {x} {x′} {y} {y′}
    ⊞-congʳ : ∀ {c a b} → a ≈ b → c ⊞ a ≈ c ⊞ b
    ⊞-congʳ {c} {a} {b} = CP.⊞-congʳ K E {c} {a} {b}
    quarter = CW.quarter K E
    pick : ∀ {r n : ℕ} → Dec (r ≡ n) → Frac → Frac
    pick = TS.pick K E
    open Sol (FM.fracCM K E) using (solve; _⊕_; _⊜_)

  -- The sum of a list of fractions, and the terms of rank r with these weights.
  sumF : List Frac → Frac
  sumF []       = fr 0#
  sumF (x ∷ xs) = x ⊞ sumF xs

  termsOf : ℕ → List Frac → LogSum Frac
  termsOf r = map (λ x → r , x)

  -- Sum of G over a list of sectors.
  sumOver : (Vec × Vec → Frac) → List (Vec × Vec) → Frac
  sumOver G []       = fr 0#
  sumOver G (s ∷ ps) = G s ⊞ sumOver G ps

  ----------------------------------------------------------------
  -- Coefficients of calibrated terms

  coeff-++ : ∀ n L L′ → TS.coeff K E n (L ++ L′) ≈ TS.coeff K E n L ⊞ TS.coeff K E n L′
  coeff-++ n []              L′ = ≈-sym {fr 0# ⊞ TS.coeff K E n L′} {TS.coeff K E n L′}
    (≈-trans {fr 0# ⊞ TS.coeff K E n L′} {TS.coeff K E n L′ ⊞ fr 0#} {TS.coeff K E n L′}
      (CS.⊞F-comm K E (fr 0#) (TS.coeff K E n L′)) (CS.⊞F-zeroʳ K E (TS.coeff K E n L′)))
  coeff-++ n ((r , w) ∷ L) L′ =
    ≈-trans {pick d w ⊞ TS.coeff K E n (L ++ L′)} {pick d w ⊞ (TS.coeff K E n L ⊞ TS.coeff K E n L′)}
      {(pick d w ⊞ TS.coeff K E n L) ⊞ TS.coeff K E n L′}
      (⊞-congʳ {pick d w} {TS.coeff K E n (L ++ L′)} {TS.coeff K E n L ⊞ TS.coeff K E n L′} (coeff-++ n L L′))
      (≈-sym {(pick d w ⊞ TS.coeff K E n L) ⊞ TS.coeff K E n L′} {pick d w ⊞ (TS.coeff K E n L ⊞ TS.coeff K E n L′)}
        (CS.⊞F-assoc K E (pick d w) (TS.coeff K E n L) (TS.coeff K E n L′)))
    where d = r ℕP.≟ n

  coeff-calibrate-++ : ∀ n L L′ → TS.coeff K E n (TS.calibrate K E (L ++ L′))
    ≈ TS.coeff K E n (TS.calibrate K E L) ⊞ TS.coeff K E n (TS.calibrate K E L′)
  coeff-calibrate-++ n L L′ =
    subst (λ M → TS.coeff K E n M ≈ TS.coeff K E n (TS.calibrate K E L) ⊞ TS.coeff K E n (TS.calibrate K E L′))
      (sym (LP.map-++ (λ t → proj₁ t , quarter (proj₂ t)) L L′))
      (coeff-++ n (TS.calibrate K E L) (TS.calibrate K E L′))

  -- Terms of rank r: the coefficient of rank n is the quarter of their sum if r = n.
  coeff-termsOf : ∀ r n xs → TS.coeff K E n (TS.calibrate K E (termsOf r xs)) ≈ pick (r ℕP.≟ n) (quarter (sumF xs))
  coeff-termsOf r n [] = ≈-sym {pick d (quarter (fr 0#))} {fr 0#}
    (≈-trans {pick d (quarter (fr 0#))} {pick d (fr 0#)} {fr 0#}
      (TS.pick-cong K E d {quarter (fr 0#)} {fr 0#} (TS.quarter-0 K E)) (TS.pick-0 K E d))
    where d = r ℕP.≟ n
  coeff-termsOf r n (x ∷ xs) =
    ≈-trans {pick d (quarter x) ⊞ TS.coeff K E n (TS.calibrate K E (termsOf r xs))}
      {pick d (quarter x) ⊞ pick d (quarter (sumF xs))} {pick d (quarter (x ⊞ sumF xs))}
      (⊞-congʳ {pick d (quarter x)} {TS.coeff K E n (TS.calibrate K E (termsOf r xs))} {pick d (quarter (sumF xs))}
        (coeff-termsOf r n xs))
      (≈-trans {pick d (quarter x) ⊞ pick d (quarter (sumF xs))} {pick d (quarter x ⊞ quarter (sumF xs))}
        {pick d (quarter (x ⊞ sumF xs))}
        (TS.pick-⊞ K E d (quarter x) (quarter (sumF xs)))
        (TS.pick-cong K E d {quarter x ⊞ quarter (sumF xs)} {quarter (x ⊞ sumF xs)} (TS.quarter-⊞ K E x (sumF xs))))
    where d = r ℕP.≟ n

  ----------------------------------------------------------------
  -- Sectors whose terms all have rank r

  -- the terms of the sector s are those of the weights xs, and the sum of xs doubled is G s
  Shape : ℕ → (Vec × Vec → LogSum Frac) → (Vec × Vec → Frac) → Vec × Vec → Set
  Shape r ST G s = Σ (List Frac) λ xs → (ST s ≡ termsOf r xs) × (sumF xs ⊞ sumF xs ≈ G s)

  Res : ℕ → ℕ → (Vec × Vec → LogSum Frac) → (Vec × Vec → Frac) → List (Vec × Vec) → Set
  Res r n ST G ps = Σ Frac λ T →
    (TS.coeff K E n (TS.calibrate K E (concatMap ST ps)) ≈ pick (r ℕP.≟ n) (quarter T)) × (T ⊞ T ≈ sumOver G ps)

  doubled : ∀ S T → (S ⊞ T) ⊞ (S ⊞ T) ≈ (S ⊞ S) ⊞ (T ⊞ T)
  doubled = solve 2 (λ s t → (s ⊕ t) ⊕ (s ⊕ t) ⊜ (s ⊕ s) ⊕ (t ⊕ t)) refl

  step : ∀ r n ST G s ps xs T′ → ST s ≡ termsOf r xs → sumF xs ⊞ sumF xs ≈ G s →
    TS.coeff K E n (TS.calibrate K E (concatMap ST ps)) ≈ pick (r ℕP.≟ n) (quarter T′) → T′ ⊞ T′ ≈ sumOver G ps →
    Res r n ST G (s ∷ ps)
  step r n ST G s ps xs T′ eq idt c′ t′ = (sumF xs ⊞ T′) , cf , tf
    where
    d : Dec (r ≡ n)
    d = r ℕP.≟ n
    S = sumF xs
    C′ = TS.coeff K E n (TS.calibrate K E (concatMap ST ps))
    cS : TS.coeff K E n (TS.calibrate K E (ST s)) ≈ pick d (quarter S)
    cS = subst (λ L → TS.coeff K E n (TS.calibrate K E L) ≈ pick d (quarter S)) (sym eq) (coeff-termsOf r n xs)
    c1 : TS.coeff K E n (TS.calibrate K E (ST s ++ concatMap ST ps)) ≈ pick d (quarter S) ⊞ pick d (quarter T′)
    c1 = ≈-trans {TS.coeff K E n (TS.calibrate K E (ST s ++ concatMap ST ps))}
      {TS.coeff K E n (TS.calibrate K E (ST s)) ⊞ C′} {pick d (quarter S) ⊞ pick d (quarter T′)}
      (coeff-calibrate-++ n (ST s) (concatMap ST ps))
      (⊞-cong {TS.coeff K E n (TS.calibrate K E (ST s))} {pick d (quarter S)} {C′} {pick d (quarter T′)} cS c′)
    cf : TS.coeff K E n (TS.calibrate K E (ST s ++ concatMap ST ps)) ≈ pick d (quarter (S ⊞ T′))
    cf = ≈-trans {TS.coeff K E n (TS.calibrate K E (ST s ++ concatMap ST ps))}
      {pick d (quarter S) ⊞ pick d (quarter T′)} {pick d (quarter (S ⊞ T′))} c1
      (≈-trans {pick d (quarter S) ⊞ pick d (quarter T′)} {pick d (quarter S ⊞ quarter T′)} {pick d (quarter (S ⊞ T′))}
        (TS.pick-⊞ K E d (quarter S) (quarter T′))
        (TS.pick-cong K E d {quarter S ⊞ quarter T′} {quarter (S ⊞ T′)} (TS.quarter-⊞ K E S T′)))
    tf : (S ⊞ T′) ⊞ (S ⊞ T′) ≈ G s ⊞ sumOver G ps
    tf = ≈-trans {(S ⊞ T′) ⊞ (S ⊞ T′)} {(S ⊞ S) ⊞ (T′ ⊞ T′)} {G s ⊞ sumOver G ps}
      (doubled S T′) (⊞-cong {S ⊞ S} {G s} {T′ ⊞ T′} {sumOver G ps} idt t′)

  pairs-coeff : ∀ r n ST G ps → All (Shape r ST G) ps → Res r n ST G ps
  pairs-coeff r n ST G []       []       = fr 0# , c0 , CS.⊞F-zeroʳ K E (fr 0#)
    where
    d : Dec (r ≡ n)
    d = r ℕP.≟ n
    c0 : fr 0# ≈ pick d (quarter (fr 0#))
    c0 = ≈-sym {pick d (quarter (fr 0#))} {fr 0#}
      (≈-trans {pick d (quarter (fr 0#))} {pick d (fr 0#)} {fr 0#}
        (TS.pick-cong K E d {quarter (fr 0#)} {fr 0#} (TS.quarter-0 K E)) (TS.pick-0 K E d))
  pairs-coeff r n ST G (s ∷ ps) ((xs , eq , idt) ∷ shs) =
    step r n ST G s ps xs (proj₁ ih) eq idt (proj₁ (proj₂ ih)) (proj₂ (proj₂ ih))
    where ih = pairs-coeff r n ST G ps shs

  ----------------------------------------------------------------
  -- Telescoping on a sorted list

  module WithTotal (tl : ∀ v → Σ Carrier (IsLenK v)) where
    open CS.WithTotal K E tl using (wt)
    open TS.WithTotal K E tl using (sectorTerms; price)
    open WA.WithTotal K E tl using (wt-add)

    -- weights of consecutive gaps of a ∷ bs, and the last element
    gapW : Vec → Vec → Vec → List Vec → List Frac
    gapW A B a []       = []
    gapW A B a (b ∷ bs) = wt (b ⊟ a) A B ∷ gapW A B b bs

    lastOf : Vec → List Vec → Vec
    lastOf a []       = a
    lastOf a (b ∷ bs) = lastOf b bs

    split : ∀ A B a b c → wt (c ⊟ a) A B ≈ wt (b ⊟ a) A B ⊞ wt (c ⊟ b) A B
    split A B a b c = subst (λ v → wt v A B ≈ wt (b ⊟ a) A B ⊞ wt (c ⊟ b) A B) (T3.vec-add a b c)
      (wt-add (b ⊟ a) (c ⊟ b) A B)

    -- the gaps sum to the width
    gap-sum : ∀ A B a b bs → sumF (gapW A B a (b ∷ bs)) ≈ wt (lastOf b bs ⊟ a) A B
    gap-sum A B a b []        = CS.⊞F-zeroʳ K E (wt (b ⊟ a) A B)
    gap-sum A B a b (c ∷ bs) =
      ≈-trans {wt (b ⊟ a) A B ⊞ sumF (gapW A B b (c ∷ bs))} {wt (b ⊟ a) A B ⊞ wt (lastOf c bs ⊟ b) A B}
        {wt (lastOf c bs ⊟ a) A B}
        (⊞-congʳ {wt (b ⊟ a) A B} {sumF (gapW A B b (c ∷ bs))} {wt (lastOf c bs ⊟ b) A B} (gap-sum A B b c bs))
        (≈-sym {wt (lastOf c bs ⊟ a) A B} {wt (b ⊟ a) A B ⊞ wt (lastOf c bs ⊟ b) A B} (split A B a b (lastOf c bs)))

    -- with all ranks r the cut terms are the gaps
    cuts-eq : ∀ rk r P A B pre a b bs → EqRank rk r P → All P pre → All P (a ∷ b ∷ bs) →
      cutTerms rk (λ d → wt d A B) _⊟_ pre (a ∷ b ∷ bs) ≡ termsOf r (gapW A B a (b ∷ bs))
    cuts-eq rk r P A B pre a b [] R ap (pa ∷ pb ∷ []) =
      cong (λ n → (n , wt (b ⊟ a) A B) ∷ []) (R pre a (AP.++⁺ ap (pa ∷ [])))
    cuts-eq rk r P A B pre a b (c ∷ bs) R ap (pa ∷ pb ∷ pc) =
      cong₂ _∷_ (cong (λ n → n , wt (b ⊟ a) A B) (R pre a (AP.++⁺ ap (pa ∷ []))))
        (cuts-eq rk r P A B (pre ++ a ∷ []) b c bs R (AP.++⁺ ap (pa ∷ [])) (pb ∷ pc))

    -- Facts about the sorted list L of a sector: its width doubled is G.
    Facts : (Point → Set) → (Vec × Vec → Frac) → Vec → Vec → List Vec → Set
    Facts P G A B L = Σ Vec λ a → Σ Vec λ b → Σ (List Vec) λ bs →
      (L ≡ a ∷ b ∷ bs) × All P L × (wt (lastOf b bs ⊟ a) A B ⊞ wt (lastOf b bs ⊟ a) A B ≈ G (A , B))

    sector-shape : ∀ rk r P G sites A B → EqRank rk r P → Facts P G A B (orderOn (A ⊞v B) sites) →
      Shape r (sectorTerms rk sites) G (A , B)
    sector-shape rk r P G sites A B R (a , b , bs , eq , ap , w) =
      gapW A B a (b ∷ bs)
      , subst (λ L → cutTerms rk (λ d → wt d A B) _⊟_ [] L ≡ termsOf r (gapW A B a (b ∷ bs))) (sym eq)
          (cuts-eq rk r P A B [] a b bs R [] (subst (All P) eq ap))
      , ≈-trans {sumF (gapW A B a (b ∷ bs)) ⊞ sumF (gapW A B a (b ∷ bs))}
          {wt (lastOf b bs ⊟ a) A B ⊞ wt (lastOf b bs ⊟ a) A B} {G (A , B)}
          (⊞-cong {sumF (gapW A B a (b ∷ bs))} {wt (lastOf b bs ⊟ a) A B} {sumF (gapW A B a (b ∷ bs))} {wt (lastOf b bs ⊟ a) A B}
            (gap-sum A B a b bs) (gap-sum A B a b bs))
          w

    shapes : ∀ rk r P G sites → EqRank rk r P → ∀ ps →
      All (λ s → Facts P G (proj₁ s) (proj₂ s) (orderOn (proj₁ s ⊞v proj₂ s) sites)) ps →
      All (Shape r (sectorTerms rk sites) G) ps
    shapes rk r P G sites R []            []        = []
    shapes rk r P G sites R ((A , B) ∷ ps) (f ∷ fs) = sector-shape rk r P G sites A B R f ∷ shapes rk r P G sites R ps fs

    -- Theorem. Equal cut ranks: the price is r times half of W.
    equal-rank-price : ∀ rk r P sites G W → EqRank rk r P →
      All (λ s → Facts P G (proj₁ s) (proj₂ s) (orderOn (proj₁ s ⊞v proj₂ s) sites)) (sectors sites) →
      quarter (sumOver G (sectors sites)) ≈ W →
      TS._≋_ K E (price rk sites) ((r , T3.half K E W) ∷ [])
    equal-rank-price rk r P sites G W R fs qW n = final
      where
      secs = sectors sites
      ST = sectorTerms rk sites
      d : Dec (r ≡ n)
      d = r ℕP.≟ n
      pc = pairs-coeff r n ST G secs (shapes rk r P G sites R secs fs)
      T = proj₁ pc
      hQ : quarter T ⊞ quarter T ≈ W
      hQ = ≈-trans {quarter T ⊞ quarter T} {quarter (T ⊞ T)} {W} (TS.quarter-⊞ K E T T)
        (≈-trans {quarter (T ⊞ T)} {quarter (sumOver G secs)} {W}
          (CW.quarter-cong K E {T ⊞ T} {sumOver G secs} (proj₂ (proj₂ pc))) qW)
      final : TS.coeff K E n (TS.calibrate K E (concatMap ST secs)) ≈ pick d (T3.half K E W) ⊞ fr 0#
      final = ≈-trans {TS.coeff K E n (TS.calibrate K E (concatMap ST secs))} {pick d (T3.half K E W)}
        {pick d (T3.half K E W) ⊞ fr 0#}
        (≈-trans {TS.coeff K E n (TS.calibrate K E (concatMap ST secs))} {pick d (quarter T)} {pick d (T3.half K E W)}
          (proj₁ (proj₂ pc))
          (TS.pick-cong K E d {quarter T} {T3.half K E W} (T3.half-of K E (quarter T) W hQ)))
        (≈-sym {pick d (T3.half K E W) ⊞ fr 0#} {pick d (T3.half K E W)} (CS.⊞F-zeroʳ K E (pick d (T3.half K E W))))
