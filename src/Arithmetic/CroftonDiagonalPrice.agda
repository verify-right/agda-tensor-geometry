{-# OPTIONS --safe --without-K #-}
-- The Crofton price of a convex polygon whose cuts all have rank r.
--
-- Let p₀ … pₙ (n ≥ 1) be distinct sites in strictly convex position
-- (Arithmetic.CroftonConvexUnimodal.Convex), and ℓ(e) the length of a vector e. The perimeter is
--
--   perimeter = Σᵢ fr ℓ(pᵢ − pᵢ₊₁)        (indices mod n+1; `CroftonCyclicSum.closed`).
--
-- Theorem `diagonal-price`. If every cut has rank r (`EqRank`), then
--
--   price rk sites ≋ (r , half perimeter) ∷ [],
--
-- that is r-ranked cuts of total length "half the perimeter times log₂ r". For three sites this is
-- Arithmetic.CroftonThreeSitePrice.three-site-price, for four sites
-- Arithmetic.CroftonFourSitePrice.
--
-- Proof. `Arithmetic.CroftonDiagonalFacts.diagonal-facts` supplies the hypotheses `Facts` of
-- `Arithmetic.CroftonEqualRankPrice.equal-rank-price` with G s = Σ_edges signedW e s. It remains to show
-- quarter (Σ_sectors G) ≈ perimeter. Summing over the sectors first (`sum-sectors`), each edge e gives
-- Σ_sectors signedW e, whose quarter is ℓ(e) by the wire law (Arithmetic.CroftonTwoSite.wire-quarter).
-- This applies to e in `pairDiffs`, that is to the edges pᵢ − pᵢ₊₁, and to the closing edge pₙ − p₀
-- through its negative p₀ − pₙ: on a sector without ties signedW (−e) = signedW e (`signedW-flip`).
module Arithmetic.CroftonDiagonalPrice where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonArcs as CA
open import Arithmetic.CroftonChains using (last)
import Arithmetic.CroftonComplete as CC
open import Arithmetic.CroftonConvexUnimodal using (Convex)
import Arithmetic.CroftonCyclicSum as CY
import Arithmetic.CroftonDiagonalFacts as DF
import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonFracMonoid as FM
import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonSectors using (_⊟_; 0v; sectors; pairDiffs; tie⇒equal; Compat) renaming (_⊞_ to _⊞v_)
open import Arithmetic.CroftonSpectatorSplit {Point} using (Unique)
open import Arithmetic.CroftonSpectatorWire using (pd-mem)
open import Arithmetic.CroftonStrict using (SP)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.CroftonTwoSite as CT
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWire as CW
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec; dot; cross; neg)
import Algebra.Solver.CommutativeMonoid as Sol
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-map⁺)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AP
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Properties as LP
open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_; -_ to -ℚ_; _+_ to _+ℚ_; _*_ to _*ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥-elim)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_)

----------------------------------------------------------------
-- Walks and their edges

edges : Vec → List Vec → List Vec
edges x []       = []
edges x (y ∷ ys) = (x ⊟ y) ∷ edges y ys

edges-snoc : ∀ x xs y → edges x (xs ++ y ∷ []) ≡ edges x xs ++ (last x xs ⊟ y) ∷ []
edges-snoc x []       y = refl
edges-snoc x (z ∷ xs) y = cong ((x ⊟ z) ∷_) (edges-snoc z xs y)

neg-neg : ∀ e → neg (neg e) ≡ e
neg-neg (e₁ , e₂) = cong₂ _,_ (go e₁) (go e₂)
  where
  go : ∀ a → -ℚ (-ℚ a) ≡ a
  go = solve-∀

-- the edges of a walk through distinct sites are pair differences
adj-≢ : ∀ S₁ x y ys → Unique (S₁ ++ x ∷ y ∷ ys) → x ≢ y
adj-≢ []        x y ys (ax ∷ _) = All.head ax
adj-≢ (s ∷ S₁) x y ys (_ ∷ u)  = adj-≢ S₁ x y ys u

chain-edges : ∀ sites S₁ x xs → sites ≡ S₁ ++ x ∷ xs → Unique sites →
  All (λ e → e ∈ pairDiffs sites × e ≢ 0v) (edges x xs)
chain-edges sites S₁ x []       eq u = []
chain-edges sites S₁ x (y ∷ ys) eq u =
  (subst (λ L → (x ⊟ y) ∈ pairDiffs L) (sym eq) (pd-mem S₁ x [] y ys)
  , λ z → adj-≢ S₁ x y ys (subst Unique eq u) (DF.⊟-zero x y z))
  ∷ chain-edges sites (S₁ ++ x ∷ []) y ys (trans eq (sym (LP.++-assoc S₁ (x ∷ []) (y ∷ ys)))) u

-- Quarter of a sum over a walk
module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; 0#)
  open Lengths K E using (IsLenK; lengths)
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
    open Sol (FM.fracCM K E) using (solve; _⊕_; _⊜_)

  edgeSum = CY.edgeSum K E

  quarter-edgeSum : ∀ F Φ x xs → All (λ e → quarter (F e) ≈ Φ e) (edges x xs) →
    quarter (edgeSum F x xs) ≈ edgeSum Φ x xs
  quarter-edgeSum F Φ x []       []        = TS.quarter-0 K E
  quarter-edgeSum F Φ x (y ∷ ys) (h ∷ hs) =
    ≈-trans {quarter (F (x ⊟ y) ⊞ edgeSum F y ys)} {quarter (F (x ⊟ y)) ⊞ quarter (edgeSum F y ys)} {Φ (x ⊟ y) ⊞ edgeSum Φ y ys}
      (≈-sym {quarter (F (x ⊟ y)) ⊞ quarter (edgeSum F y ys)} {quarter (F (x ⊟ y) ⊞ edgeSum F y ys)}
        (TS.quarter-⊞ K E (F (x ⊟ y)) (edgeSum F y ys)))
      (⊞-cong {quarter (F (x ⊟ y))} {Φ (x ⊟ y)} {quarter (edgeSum F y ys)} {edgeSum Φ y ys} h (quarter-edgeSum F Φ y ys hs))

  -- Σ over sectors
  sumOver : (Vec × Vec → Frac) → List (Vec × Vec) → Frac
  sumOver = ER.sumOver K E

  sumOver-0 : ∀ ps → sumOver (λ _ → fr 0#) ps ≈ fr 0#
  sumOver-0 []       = ≈-refl {fr 0#}
  sumOver-0 (_ ∷ ps) = ≈-trans {fr 0# ⊞ sumOver (λ _ → fr 0#) ps} {fr 0# ⊞ fr 0#} {fr 0#}
    (⊞-congʳ {fr 0#} {sumOver (λ _ → fr 0#) ps} {fr 0#} (sumOver-0 ps)) (CS.⊞F-zeroʳ K E (fr 0#))

  sumOver-⊞ : ∀ f g ps → sumOver (λ s → f s ⊞ g s) ps ≈ sumOver f ps ⊞ sumOver g ps
  sumOver-⊞ f g []       = ≈-sym {fr 0# ⊞ fr 0#} {fr 0#} (CS.⊞F-zeroʳ K E (fr 0#))
  sumOver-⊞ f g (s ∷ ps) =
    ≈-trans {(f s ⊞ g s) ⊞ sumOver (λ s → f s ⊞ g s) ps} {(f s ⊞ g s) ⊞ (sumOver f ps ⊞ sumOver g ps)}
      {(f s ⊞ sumOver f ps) ⊞ (g s ⊞ sumOver g ps)}
      (⊞-congʳ {f s ⊞ g s} {sumOver (λ s → f s ⊞ g s) ps} {sumOver f ps ⊞ sumOver g ps} (sumOver-⊞ f g ps))
      (swap (f s) (g s) (sumOver f ps) (sumOver g ps))
    where
    swap : ∀ a b c d → (a ⊞ b) ⊞ (c ⊞ d) ≈ (a ⊞ c) ⊞ (b ⊞ d)
    swap = solve 4 (λ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ⊜ (a ⊕ c) ⊕ (b ⊕ d)) refl

  module WithTotal (tl : ∀ v → Σ Carrier (IsLenK v)) where
    open CS.WithTotal K E tl using (wt; signedW; signedW-pos; signedW-neg; sumW)
    open TS.WithTotal K E tl using (price)
    open CT.WithTotal K E tl using (wire-quarter)
    open ER.WithTotal K E tl using (equal-rank-price)
    open DF.WithTotal K E tl using (diagG; diagonal-facts)

    sumW≈sumOver : ∀ e ps → sumW e ps ≈ sumOver (λ s → signedW e s) ps
    sumW≈sumOver e []       = ≈-refl {fr 0#}
    sumW≈sumOver e (s ∷ ps) = ⊞-congʳ {signedW e s} {sumW e ps} {sumOver (λ s → signedW e s) ps} (sumW≈sumOver e ps)

    -- Σ over sectors of the edge sum is the edge sum of the sector sums
    sum-sectors : ∀ ps x xs → sumOver (λ s → edgeSum (λ e → signedW e s) x xs) ps ≈ edgeSum (λ e → sumW e ps) x xs
    sum-sectors ps x []       = sumOver-0 ps
    sum-sectors ps x (y ∷ ys) =
      ≈-trans {sumOver (λ s → signedW (x ⊟ y) s ⊞ edgeSum (λ e → signedW e s) y ys) ps}
        {sumOver (λ s → signedW (x ⊟ y) s) ps ⊞ sumOver (λ s → edgeSum (λ e → signedW e s) y ys) ps}
        {sumW (x ⊟ y) ps ⊞ edgeSum (λ e → sumW e ps) y ys}
        (sumOver-⊞ (λ s → signedW (x ⊟ y) s) (λ s → edgeSum (λ e → signedW e s) y ys) ps)
        (⊞-cong {sumOver (λ s → signedW (x ⊟ y) s) ps} {sumW (x ⊟ y) ps}
          {sumOver (λ s → edgeSum (λ e → signedW e s) y ys) ps} {edgeSum (λ e → sumW e ps) y ys}
          (≈-sym {sumW (x ⊟ y) ps} {sumOver (λ s → signedW (x ⊟ y) s) ps} (sumW≈sumOver (x ⊟ y) ps))
          (sum-sectors ps y ys))

    -- Orientation. On a sector without ties, signedW does not see the sign of the edge.
    dot-neg : ∀ u e → dot u (neg e) ≡ -ℚ dot u e
    dot-neg (u₁ , u₂) (e₁ , e₂) = go u₁ u₂ e₁ e₂
      where
      go : ∀ u₁ u₂ e₁ e₂ → u₁ *ℚ (-ℚ e₁) +ℚ u₂ *ℚ (-ℚ e₂) ≡ -ℚ (u₁ *ℚ e₁ +ℚ u₂ *ℚ e₂)
      go = solve-∀

    signedW-flip : ∀ A B ε → 0ℚ ≢ dot (A ⊞v B) ε → signedW (neg ε) (A , B) ≈ signedW ε (A , B)
    signedW-flip A B ε nz = cases (Q.<-cmp 0ℚ (dot (A ⊞v B) ε))
      where
      m = A ⊞v B
      cases : _ → _
      cases (tri< h _ _) =
        subst (λ t → t ≈ signedW ε (A , B)) (sym (signedW-neg (neg ε) A B ¬pos))
          (subst (λ t → wt t A B ≈ signedW ε (A , B)) (sym (neg-neg ε))
            (subst (λ t → wt ε A B ≈ t) (sym (signedW-pos ε A B h)) (≈-refl {wt ε A B})))
        where
        ¬pos : ¬ (0ℚ <ℚ dot m (neg ε))
        ¬pos h′ = Q.<-asym (Q.neg-antimono-< h) (subst (0ℚ <ℚ_) (dot-neg m ε) h′)
      cases (tri≈ _ z _) = ⊥-elim (nz z)
      cases (tri> _ _ h) =
        subst (λ t → t ≈ signedW ε (A , B)) (sym (signedW-pos (neg ε) A B pos))
          (subst (λ t → wt (neg ε) A B ≈ t) (sym (signedW-neg ε A B (Q.<-asym h))) (≈-refl {wt (neg ε) A B}))
        where
        pos : 0ℚ <ℚ dot m (neg ε)
        pos = subst (0ℚ <ℚ_) (sym (dot-neg m ε)) (Q.neg-antimono-< h)

    ----------------------------------------------------------------
    -- Splitting the closed sum at the closing edge

    Φ : Vec → Frac
    Φ e = fr (proj₁ (tl e))

    closed-split : ∀ S x xs → CY.closed K E S (x ∷ xs) ≈ edgeSum S x xs ⊞ S (last x xs ⊟ x)
    closed-split S x xs =
      ≈-trans {edgeSum S x (xs ++ x ∷ [])} {edgeSum S x xs ⊞ (S (last x xs ⊟ x) ⊞ fr 0#)} {edgeSum S x xs ⊞ S (last x xs ⊟ x)}
        (CY.edgeSum-++ K E S x xs (x ∷ []))
        (⊞-congʳ {edgeSum S x xs} {S (last x xs ⊟ x) ⊞ fr 0#} {S (last x xs ⊟ x)} (CS.⊞F-zeroʳ K E (S (last x xs ⊟ x))))

    len-neg-≡ : ∀ e → Φ (neg e) ≡ Φ e
    len-neg-≡ e = cong fr (LengthLaws.len-unique lengths (proj₂ (tl (neg e))) (LengthLaws.len-neg lengths (proj₂ (tl e))))

    sumOver-cong : ∀ f g ps → All (λ s → f s ≈ g s) ps → sumOver f ps ≈ sumOver g ps
    sumOver-cong f g []       []       = ≈-refl {fr 0#}
    sumOver-cong f g (s ∷ ps) (h ∷ hs) = ⊞-cong {f s} {g s} {sumOver f ps} {sumOver g ps} h (sumOver-cong f g ps hs)

    headAll : ∀ {x xs} → Unique (x ∷ xs) → All (x ≢_) xs
    headAll (a ∷ _) = a

    last∈ : ∀ x xs → xs ≢ [] → last x xs ∈ xs
    last∈ x []       ne = ⊥-elim (ne refl)
    last∈ x (y ∷ []) ne = here refl
    last∈ x (y ∷ z ∷ zs) ne = there (last∈ y (z ∷ zs) (λ ()))

    -- the closing difference x − last is a pair difference, nonzero
    closing-mem : ∀ x xs → last x xs ∈ xs → (x ⊟ last x xs) ∈ pairDiffs (x ∷ xs)
    closing-mem x xs m = ∈-++⁺ˡ (∈-map⁺ (λ q → x ⊟ q) m)

    ----------------------------------------------------------------
    -- Theorem. Every cut has rank q: the price is q times half the perimeter.
    diagonal-price : ∀ rk q x y ys → Unique (x ∷ y ∷ ys) → Convex (x ∷ y ∷ ys) →
      ER.EqRank rk q (_∈ (x ∷ y ∷ ys)) →
      TS._≋_ K E (price rk (x ∷ y ∷ ys))
        ((q , T3.half K E (CY.closed K E Φ (x ∷ y ∷ ys))) ∷ [])
    diagonal-price rk q x y ys uniq cv R =
      equal-rank-price rk q (_∈ sites) sites (diagG sites) W R
        (diagonal-facts sites uniq cv (s≤s (s≤s z≤n))) qW
      where
      sites = x ∷ y ∷ ys
      xs = y ∷ ys
      z = last x xs
      ε = x ⊟ z
      secs = sectors sites
      W = CY.closed K E Φ sites

      zxs : z ∈ xs
      zxs = last∈ x xs (λ ())

      nzε : ε ≢ 0v
      nzε h = All.lookup (headAll uniq) zxs (DF.⊟-zero x z h)

      memε : ε ∈ pairDiffs sites
      memε = closing-mem x xs zxs

      chain-ok : All (λ e → e ∈ pairDiffs sites × e ≢ 0v) (edges x xs)
      chain-ok = chain-edges sites [] x xs refl uniq

      -- per-edge quarter law
      edge-q : ∀ e → e ∈ pairDiffs sites × e ≢ 0v → quarter (sumW e secs) ≈ Φ e
      edge-q e (m , nz) = wire-quarter sites m nz (proj₂ (tl e))

      CH : Frac
      CH = sumOver (λ s → edgeSum (λ e → signedW e s) x xs) secs
      CL : Frac
      CL = sumOver (λ s → signedW ε s) secs
      GS : Vec × Vec → Frac
      GS s = edgeSum (λ e → signedW e s) x xs ⊞ signedW ε s
      EΦ : Frac
      EΦ = edgeSum Φ x xs

      chain-q : quarter CH ≈ EΦ
      chain-q = ≈-trans {quarter CH} {quarter (edgeSum (λ e → sumW e secs) x xs)} {EΦ}
        (CW.quarter-cong K E {CH} {edgeSum (λ e → sumW e secs) x xs} (sum-sectors secs x xs))
        (quarter-edgeSum (λ e → sumW e secs) Φ x xs (All.map (λ {e} → edge-q e) chain-ok))

      close-q : quarter CL ≈ Φ ε
      close-q = ≈-trans {quarter CL} {quarter (sumW ε secs)} {Φ ε}
        (CW.quarter-cong K E {CL} {sumW ε secs} (≈-sym {sumW ε secs} {CL} (sumW≈sumOver ε secs)))
        (edge-q ε (memε , nzε))

      -- G s = chain ⊞ closing edge, on every sector
      pw : ∀ ps → All (λ s → Compat (proj₁ s) (proj₂ s) ε) ps → All SP ps →
        All (λ s → diagG sites s ≈ GS s) ps
      pw []             []         []         = []
      pw ((A , B) ∷ ps) (cp ∷ cps) (sp ∷ sps) =
        ≈-trans {diagG sites (A , B)} {edgeSum (λ e → signedW e (A , B)) x xs ⊞ signedW (z ⊟ x) (A , B)} {GS (A , B)}
          (closed-split (λ e → signedW e (A , B)) x xs)
          (⊞-congʳ {edgeSum (λ e → signedW e (A , B)) x xs} {signedW (z ⊟ x) (A , B)} {signedW ε (A , B)}
            (subst (λ t → signedW t (A , B) ≈ signedW ε (A , B)) (CY.neg-⊟ x z) (signedW-flip′ A B cp sp)))
        ∷ pw ps cps sps
        where
        signedW-flip′ : ∀ A B → Compat A B ε → 0ℚ <ℚ cross A B → signedW (neg ε) (A , B) ≈ signedW ε (A , B)
        signedW-flip′ A B cp sp = signedW-flip A B ε (λ h → nzε (tie⇒equal {A} {B} {ε} cp (λ c → Q.<⇒≢ sp (sym c)) (sym h)))

      pws : All (λ s → diagG sites s ≈ GS s) secs
      pws = pw secs (CC.sectors-complete sites memε nzε) (CA.sectors-strict sites)

      split-q : quarter (sumOver (diagG sites) secs) ≈ EΦ ⊞ Φ ε
      split-q =
        ≈-trans {quarter (sumOver (diagG sites) secs)} {quarter (sumOver GS secs)} {EΦ ⊞ Φ ε}
          (CW.quarter-cong K E {sumOver (diagG sites) secs} {sumOver GS secs} (sumOver-cong (diagG sites) GS secs pws))
        (≈-trans {quarter (sumOver GS secs)} {quarter (CH ⊞ CL)} {EΦ ⊞ Φ ε}
          (CW.quarter-cong K E {sumOver GS secs} {CH ⊞ CL}
            (sumOver-⊞ (λ s → edgeSum (λ e → signedW e s) x xs) (λ s → signedW ε s) secs))
        (≈-trans {quarter (CH ⊞ CL)} {quarter CH ⊞ quarter CL} {EΦ ⊞ Φ ε}
          (≈-sym {quarter CH ⊞ quarter CL} {quarter (CH ⊞ CL)} (TS.quarter-⊞ K E CH CL))
          (⊞-cong {quarter CH} {EΦ} {quarter CL} {Φ ε} chain-q close-q)))

      Wsplit : W ≈ EΦ ⊞ Φ ε
      Wsplit = subst (λ t → W ≈ EΦ ⊞ t) (trans (cong Φ (sym (CY.neg-⊟ x z))) (len-neg-≡ ε)) (closed-split Φ x xs)

      qW : quarter (sumOver (diagG sites) secs) ≈ W
      qW = ≈-trans {quarter (sumOver (diagG sites) secs)} {EΦ ⊞ Φ ε} {W} split-q (≈-sym {W} {EΦ ⊞ Φ ε} Wsplit)
