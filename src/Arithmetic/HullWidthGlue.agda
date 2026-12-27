{-# OPTIONS --safe --without-K #-}
-- Glue for the width bound  wL ≤ q (half W*)  of Arithmetic.CroftonCanonicalFacts.
--
-- Fractions Frac K E form an ordered abelian group (Arithmetic.FracOrderedGroup).
-- Write  Le x y  for  ∃ z. P z ∧ x ⊞ z ≈ y  (y − x is nonnegative). This module proves the
-- routine steps that connect the per-direction spread of a hull
-- (Arithmetic.HullSpread.hull-spread) to the Crofton integral W*:
--
--   sumL-swap      Σ_{x∈xs} Σ_{y∈ys} f x y ≈ Σ_{y∈ys} Σ_{x∈xs} f x y   (sum over edges and sectors)
--   sumL-hom       an additive map f (quarter, half) commutes with finite sums
--   Le-map         additive, nonnegativity preserving maps are monotone for Le
--   q-mono         Le x y ⇒ q x ≤ q y   for a division map q (Arithmetic.PrimeVecWeightEv)
--   spread-le-wd   a, b sites with ⟨m,b⟩ ≤ ⟨m,a⟩ ⇒ Le (wt (a − b) A B) (wd A B (orderOn m sites))
--   edge-sum-le    edge lengths ℓ, per-edge full-circle law quarter (Σ_sectors signedW e) ≈ fr ℓ,
--                  per-sector bound Σ_edges signedW e ≤ G  ⇒  Le (Σ_edges fr ℓ) (quarter (Σ_sectors G))
--   width-bound    wL ≤ q (half (Σ_edges fr ℓ)) ⇒ wL ≤ q (half (quarter (Σ_sectors G)))
--
-- With G = Gw (Arithmetic.CroftonCanonicalFacts), quarter (Σ_sectors Gw) is W*.
-- Assumptions that remain outside this module are explicit arguments:
--   * the per-edge law (Arithmetic.CroftonTwoSite.wire-quarter),
--   * the per-sector bound Σ_edges signedW e (A,B) ≤ Gw (A,B). It follows from additivity of wt on
--     same-sign gaps, Arithmetic.HullSpread.hull-spread and spread-le-wd,
--   * nonnegativity of wt d A B for sites x, y with ⟨A+B,y⟩ ≤ ⟨A+B,x⟩ (argument `nn` of spread-le-wd;
--     Arithmetic.HullSectorBound.sector-nn).
module Arithmetic.HullWidthGlue where

import Algebra.Solver.CommutativeMonoid as Sol
import Arithmetic.CroftonCanonicalFacts as CF
import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonFracMonoid as FM
import Arithmetic.CroftonOrderOn as OO
import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonSectors using (_⊟_; orderOn) renaming (_⊞_ to _⊞v_)
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWeightAlgebra as WA
import Arithmetic.CroftonWire as CW
import Arithmetic.FracOrderedGroup as FO
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
import Arithmetic.PrimeVecWeightEv as W
open import Arithmetic.ProjectionChain using (Vec; dot)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-sym)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Rational.Base as ℚ
open import Data.Rational.Base using (ℚ)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Vector and rational helpers

private
  ⊟-⊞ : ∀ x a b y → x ⊟ y ≡ ((x ⊟ a) ⊞v (a ⊟ b)) ⊞v (b ⊟ y)
  ⊟-⊞ (x₁ , x₂) (a₁ , a₂) (b₁ , b₂) (y₁ , y₂) = cong₂ _,_ (e x₁ a₁ b₁ y₁) (e x₂ a₂ b₂ y₂)
    where
    e : ∀ x a b y → x ℚ.- y ≡ ((x ℚ.- a) ℚ.+ (a ℚ.- b)) ℚ.+ (b ℚ.- y)
    e = solve-∀

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; 0#; 1#; _+_; _*_; _≤_)
  open Lemmas K
  open CP.Frac
  private
    Frac = CP.Frac K E
    infix 4 _≈_
    infixl 6 _⊞_
    _≈_ : Frac → Frac → Set
    _≈_ = CP._≈_ K E
    _⊞_ : Frac → Frac → Frac
    _⊞_ = CP._⊞_ K E
    fr = CP.fr K E
    P = FO.P K E
    quarter = CW.quarter K E
    half = T3.half K E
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
    open Sol (FM.fracCM K E) using (solve; _⊕_; _⊜_)
    module R = Lemmas K
    open R.S using () renaming (solve to rsolve; _:+_ to _:+_; _:*_ to _:*_; _:=_ to _:=_; con to con)

  ----------------------------------------------------------------------
  -- Finite sums of fractions

  sumL : ∀ {X : Set} → (X → Frac) → List X → Frac
  sumL f []       = fr 0#
  sumL f (x ∷ xs) = f x ⊞ sumL f xs

  sumOver≡sumL : ∀ G ps → ER.sumOver K E G ps ≡ sumL G ps
  sumOver≡sumL G []       = refl
  sumOver≡sumL G (s ∷ ps) = cong (G s ⊞_) (sumOver≡sumL G ps)

  sumL-cong : ∀ {X : Set} {f g : X → Frac} {xs} → (∀ x → f x ≈ g x) → sumL f xs ≈ sumL g xs
  sumL-cong {xs = []}     h = ≈-refl {fr 0#}
  sumL-cong {f = f} {g} {xs = x ∷ xs} h = ⊞-cong {f x} {g x} {sumL f xs} {sumL g xs} (h x) (sumL-cong {f = f} {g} {xs = xs} h)

  -- congruence for functions that agree on the members of the list
  sumL-cong∈ : ∀ {X : Set} {f g : X → Frac} {xs} → All (λ x → f x ≈ g x) xs → sumL f xs ≈ sumL g xs
  sumL-cong∈ {xs = []}     []       = ≈-refl {fr 0#}
  sumL-cong∈ {f = f} {g} {xs = x ∷ xs} (h ∷ hs) = ⊞-cong {f x} {g x} {sumL f xs} {sumL g xs} h (sumL-cong∈ {f = f} {g} {xs = xs} hs)

  sumL-⊞ : ∀ {X : Set} (f g : X → Frac) xs → sumL (λ x → f x ⊞ g x) xs ≈ sumL f xs ⊞ sumL g xs
  sumL-⊞ f g []       = ≈-sym {fr 0# ⊞ fr 0#} {fr 0#} (CS.⊞F-zeroʳ K E (fr 0#))
  sumL-⊞ f g (x ∷ xs) = ≈-trans {(f x ⊞ g x) ⊞ sumL (λ y → f y ⊞ g y) xs} {(f x ⊞ g x) ⊞ (sumL f xs ⊞ sumL g xs)} {(f x ⊞ sumL f xs) ⊞ (g x ⊞ sumL g xs)}
    (⊞-congʳ {f x ⊞ g x} {sumL (λ y → f y ⊞ g y) xs} {sumL f xs ⊞ sumL g xs} (sumL-⊞ f g xs))
    (solve 4 (λ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ⊜ (a ⊕ c) ⊕ (b ⊕ d)) refl (f x) (g x) (sumL f xs) (sumL g xs))

  sumL-0 : ∀ {X : Set} (xs : List X) → sumL {X} (λ _ → fr 0#) xs ≈ fr 0#
  sumL-0 []       = ≈-refl {fr 0#}
  sumL-0 (x ∷ xs) = ≈-trans {fr 0# ⊞ sumL (λ _ → fr 0#) xs} {fr 0# ⊞ fr 0#} {fr 0#} (⊞-congʳ {fr 0#} {sumL (λ _ → fr 0#) xs} {fr 0#} (sumL-0 xs)) (CS.⊞F-zeroʳ K E (fr 0#))

  -- Finite sum swap.
  sumL-swap : ∀ {X Y : Set} (f : X → Y → Frac) xs ys →
    sumL (λ x → sumL (f x) ys) xs ≈ sumL (λ y → sumL (λ x → f x y) xs) ys
  sumL-swap f []       ys = ≈-sym {sumL (λ _ → fr 0#) ys} {fr 0#} (sumL-0 ys)
  sumL-swap f (x ∷ xs) ys = ≈-trans {sumL (f x) ys ⊞ sumL (λ x′ → sumL (f x′) ys) xs} {sumL (f x) ys ⊞ sumL (λ y → sumL (λ x′ → f x′ y) xs) ys} {sumL (λ y → f x y ⊞ sumL (λ x′ → f x′ y) xs) ys}
    (⊞-congʳ {sumL (f x) ys} {sumL (λ x′ → sumL (f x′) ys) xs} {sumL (λ y → sumL (λ x′ → f x′ y) xs) ys} (sumL-swap f xs ys))
    (≈-sym {sumL (λ y → f x y ⊞ sumL (λ x′ → f x′ y) xs) ys} {sumL (f x) ys ⊞ sumL (λ y → sumL (λ x′ → f x′ y) xs) ys} (sumL-⊞ (f x) (λ y → sumL (λ x′ → f x′ y) xs) ys))

  ----------------------------------------------------------------------
  -- Additive maps of fractions

  record Hom (f : Frac → Frac) : Set where
    field
      cong′ : ∀ {x y} → x ≈ y → f x ≈ f y
      add   : ∀ x y → f x ⊞ f y ≈ f (x ⊞ y)
      zero  : f (fr 0#) ≈ fr 0#
      pos   : ∀ {x} → P x → P (f x)

  sumL-hom : ∀ {f} → Hom f → ∀ {X : Set} (g : X → Frac) xs → f (sumL g xs) ≈ sumL (λ x → f (g x)) xs
  sumL-hom H g []       = Hom.zero H
  sumL-hom {f} H g (x ∷ xs) = ≈-trans {f (g x ⊞ sumL g xs)} {f (g x) ⊞ f (sumL g xs)} {f (g x) ⊞ sumL (λ y → f (g y)) xs} (≈-sym {f (g x) ⊞ f (sumL g xs)} {f (g x ⊞ sumL g xs)} (Hom.add H (g x) (sumL g xs))) (⊞-congʳ {f (g x)} {f (sumL g xs)} {sumL (λ y → f (g y)) xs} (sumL-hom H g xs))

  -- quarter
  quarter-Hom : Hom quarter
  quarter-Hom = record
    { cong′ = λ {x} {y} h → CW.quarter-cong K E {x} {y} h
    ; add = TS.quarter-⊞ K E
    ; zero = TS.quarter-0 K E
    ; pos = λ {x} px → pos4 (num x) (den x) px }
    where
    four = CW.four K E
    pos4 : ∀ n d → 0# ≤ n * d → 0# ≤ n * (four * d)
    pos4 n d h = subst (0# ≤_) (sym (e n d)) (add⁺ (add⁺ h h) (add⁺ h h))
      where
      e : ∀ n d → n * (four * d) ≡ ((n * d) + (n * d)) + ((n * d) + (n * d))
      e = λ n d → rsolve 2 (λ n d → n :* ((((con (+ 1)) :+ con (+ 1)) :+ (con (+ 1) :+ con (+ 1))) :* d)
            := ((n :* d) :+ (n :* d)) :+ ((n :* d) :+ (n :* d))) refl n d

  -- half
  half-Hom : Hom half
  half-Hom = record { cong′ = λ {x} {y} h → cg (num x) (num y) (den x) (den y) h ; add = hadd ; zero = h0 ; pos = λ {x} px → pos2 (num x) (den x) px }
    where
    two = T3.two K E
    cg : ∀ a b c d → a * d ≡ b * c → a * (d * two) ≡ b * (c * two)
    cg a b c d h = trans (rsolve 3 (λ a d t → a :* (d :* t) := (a :* d) :* t) refl a d two)
      (trans (cong (_* two) h) (rsolve 3 (λ b c t → (b :* c) :* t := b :* (c :* t)) refl b c two))
    hadd : ∀ x y → half x ⊞ half y ≈ half (x ⊞ y)
    hadd x y = go (num x) (num y) (den x) (den y) two
      where
      go : ∀ a b c d f → (a * (d * f) + b * (c * f)) * ((c * d) * f) ≡ (a * d + b * c) * ((c * f) * (d * f))
      go = λ a b c d f → rsolve 5 (λ a b c d f →
        ((a :* (d :* f)) :+ (b :* (c :* f))) :* ((c :* d) :* f) := ((a :* d) :+ (b :* c)) :* ((c :* f) :* (d :* f))) refl a b c d f
    h0 : half (fr 0#) ≈ fr 0#
    h0 = trans (*-zeroˡ 1#) (sym (*-zeroˡ (1# * two)))
    pos2 : ∀ n d → 0# ≤ n * d → 0# ≤ n * (d * two)
    pos2 n d h = subst (0# ≤_) (sym (e n d)) (add⁺ h h)
      where
      e : ∀ n d → n * (d * two) ≡ (n * d) + (n * d)
      e = λ n d → rsolve 2 (λ n d → n :* (d :* (con (+ 1) :+ con (+ 1))) := (n :* d) :+ (n :* d)) refl n d

  ----------------------------------------------------------------------
  -- The order: Le x y  iff  y − x is nonnegative

  Le : Frac → Frac → Set
  Le x y = Σ Frac (λ z → P z × (x ⊞ z ≈ y))

  Le-refl : ∀ {x} → Le x x
  Le-refl {x} = fr 0# , FO.P-0 K E , CS.⊞F-zeroʳ K E x

  Le-≈ : ∀ {x x′ y y′} → x ≈ x′ → y′ ≈ y → Le x′ y′ → Le x y
  Le-≈ {x} {x′} {y} {y′} hx hy (z , pz , h) =
    z , pz , ≈-trans {x ⊞ z} {x′ ⊞ z} {y} (⊞-cong {x} {x′} {z} {z} hx (≈-refl {z})) (≈-trans {x′ ⊞ z} {y′} {y} h hy)

  Le-trans : ∀ {x y u} → Le x y → Le y u → Le x u
  Le-trans {x} {y} {u} (z , pz , h) (w , pw , h′) =
    z ⊞ w , FO.P-+ K E {z} {w} pz pw ,
    ≈-trans {x ⊞ (z ⊞ w)} {(x ⊞ z) ⊞ w} {u} (≈-sym {(x ⊞ z) ⊞ w} {x ⊞ (z ⊞ w)} (CS.⊞F-assoc K E x z w)) (≈-trans {(x ⊞ z) ⊞ w} {y ⊞ w} {u} (⊞-cong {x ⊞ z} {y} {w} {w} h (≈-refl {w})) h′)

  Le-⊞ : ∀ {a b c d} → Le a b → Le c d → Le (a ⊞ c) (b ⊞ d)
  Le-⊞ {a} {b} {c} {d} (z , pz , h) (w , pw , h′) =
    z ⊞ w , FO.P-+ K E {z} {w} pz pw ,
    ≈-trans {(a ⊞ c) ⊞ (z ⊞ w)} {(a ⊞ z) ⊞ (c ⊞ w)} {b ⊞ d} (solve 4 (λ a c z w → (a ⊕ c) ⊕ (z ⊕ w) ⊜ (a ⊕ z) ⊕ (c ⊕ w)) refl a c z w)
            (⊞-cong {a ⊞ z} {b} {c ⊞ w} {d} h h′)

  Le-map : ∀ {f} → Hom f → ∀ {x y} → Le x y → Le (f x) (f y)
  Le-map {f} H {x} {y} (z , pz , h) =
    f z , Hom.pos H pz , ≈-trans {f x ⊞ f z} {f (x ⊞ z)} {f y} (Hom.add H x z) (Hom.cong′ H h)

  Le-sumL : ∀ {X : Set} {f g : X → Frac} {xs} → All (λ x → Le (f x) (g x)) xs → Le (sumL f xs) (sumL g xs)
  Le-sumL {xs = []}     []       = Le-refl {fr 0#}
  Le-sumL {f = f} {g} {xs = x ∷ xs} (h ∷ hs) = Le-⊞ {f x} {g x} {sumL f xs} {sumL g xs} h (Le-sumL hs)

  ----------------------------------------------------------------------
  -- Edge sums against sector sums

  -- Σ_edges fr ℓ  ≤  quarter (Σ_sectors G), from the per-edge full-circle law and the
  -- per-sector bound.  `S x s` is the signed weight of edge x on sector s.
  edge-sum-le : ∀ {X Y : Set} (es : List X) (secs : List Y) (ℓ : X → Carrier) (S : X → Y → Frac) (G : Y → Frac) →
    All (λ x → quarter (sumL (S x) secs) ≈ fr (ℓ x)) es →
    All (λ s → Le (sumL (λ x → S x s) es) (G s)) secs →
    Le (sumL (λ x → fr (ℓ x)) es) (quarter (sumL G secs))
  edge-sum-le es secs ℓ S G wire sec≤ = h5
    where
    SS = sumL (λ s → sumL (λ x → S x s) es) secs
    XS = sumL (λ x → sumL (S x) secs) es
    QX = sumL (λ x → quarter (sumL (S x) secs)) es
    FX = sumL (λ x → fr (ℓ x)) es
    h1 : Le SS (sumL G secs)
    h1 = Le-sumL {f = λ s → sumL (λ x → S x s) es} {g = G} {xs = secs} sec≤
    h2 : Le XS (sumL G secs)
    h2 = Le-≈ {XS} {SS} {sumL G secs} {sumL G secs} (sumL-swap S es secs) (≈-refl {sumL G secs}) h1
    h3 : Le (quarter XS) (quarter (sumL G secs))
    h3 = Le-map quarter-Hom {XS} {sumL G secs} h2
    h4 : Le QX (quarter (sumL G secs))
    h4 = Le-≈ {QX} {quarter XS} {quarter (sumL G secs)} {quarter (sumL G secs)}
           (≈-sym {quarter XS} {QX} (sumL-hom quarter-Hom (λ x → sumL (S x) secs) es)) (≈-refl {quarter (sumL G secs)}) h3
    h5 : Le FX (quarter (sumL G secs))
    h5 = Le-≈ {FX} {QX} {quarter (sumL G secs)} {quarter (sumL G secs)}
           (≈-sym {QX} {FX} (sumL-cong∈ {f = λ x → quarter (sumL (S x) secs)} {g = λ x → fr (ℓ x)} {xs = es} wire))
           (≈-refl {quarter (sumL G secs)}) h4

  ----------------------------------------------------------------------
  -- Spread of a sublist against the sorted extremes

  module WithTotal (tl : ∀ v → Σ Carrier (Lengths.IsLenK K E v)) where
    open CS.WithTotal K E tl using (wt)
    open WA.WithTotal K E tl using (wt-add)
    open ER.WithTotal K E tl using (lastOf)

    private
      Sorted : Vec → List Vec → Set
      Sorted m = AllPairs (λ u v → dot m u ℚ.≤ dot m v)

      lastOf-∈ : ∀ a bs → lastOf a bs ∈ a ∷ bs
      lastOf-∈ a []       = here refl
      lastOf-∈ a (b ∷ bs) = there (lastOf-∈ b bs)

      first-≤ : ∀ m {a bs x} → Sorted m (a ∷ bs) → x ∈ a ∷ bs → dot m a ℚ.≤ dot m x
      first-≤ m sp (here refl) = Q.≤-refl
      first-≤ m (all ∷ _) (there x∈) = lookup all x∈

      last-≥ : ∀ m {a bs x} → Sorted m (a ∷ bs) → x ∈ a ∷ bs → dot m x ℚ.≤ dot m (lastOf a bs)
      last-≥ m {a} {[]}     sp (here refl) = Q.≤-refl
      last-≥ m {a} {b ∷ bs} (all ∷ sp) (here refl) = lookup all (lastOf-∈ b bs)
      last-≥ m {a} {b ∷ bs} (_ ∷ sp) (there x∈) = last-≥ m {b} {bs} sp x∈

      go : ∀ A B {a b} L → Sorted (A ⊞v B) L → a ∈ L → b ∈ L →
        (∀ x y → x ∈ L → y ∈ L → dot (A ⊞v B) y ℚ.≤ dot (A ⊞v B) x → P (wt (x ⊟ y) A B)) →
        Le (wt (a ⊟ b) A B) (CF.wd K E tl A B L)
      go A B {a} {b} []        sp () b∈ nn
      go A B {a} {b} (f ∷ bs) sp a∈ b∈ nn = z , FO.P-+ K E {wt (l ⊟ a) A B} {wt (b ⊟ f) A B} (nn l a (lastOf-∈ f bs) a∈ a≤l) (nn b f b∈ (here refl) f≤b) , eq
        where
        m = A ⊞v B
        l = lastOf f bs
        f≤b = first-≤ m {f} {bs} sp b∈
        a≤l = last-≥ m {f} {bs} sp a∈
        z = wt (l ⊟ a) A B ⊞ wt (b ⊟ f) A B
        vec : wt (l ⊟ f) A B ≈ wt (((l ⊟ a) ⊞v (a ⊟ b)) ⊞v (b ⊟ f)) A B
        vec = subst (λ v → wt (l ⊟ f) A B ≈ wt v A B) (⊟-⊞ l a b f) (≈-refl {wt (l ⊟ f) A B})
        add : wt (((l ⊟ a) ⊞v (a ⊟ b)) ⊞v (b ⊟ f)) A B ≈ wt (a ⊟ b) A B ⊞ z
        add = ≈-trans {wt (((l ⊟ a) ⊞v (a ⊟ b)) ⊞v (b ⊟ f)) A B} {wt ((l ⊟ a) ⊞v (a ⊟ b)) A B ⊞ wt (b ⊟ f) A B} {wt (a ⊟ b) A B ⊞ z}
          (wt-add ((l ⊟ a) ⊞v (a ⊟ b)) (b ⊟ f) A B)
          (≈-trans {wt ((l ⊟ a) ⊞v (a ⊟ b)) A B ⊞ wt (b ⊟ f) A B} {(wt (l ⊟ a) A B ⊞ wt (a ⊟ b) A B) ⊞ wt (b ⊟ f) A B} {wt (a ⊟ b) A B ⊞ z}
            (⊞-cong {wt ((l ⊟ a) ⊞v (a ⊟ b)) A B} {wt (l ⊟ a) A B ⊞ wt (a ⊟ b) A B} {wt (b ⊟ f) A B} {wt (b ⊟ f) A B}
              (wt-add (l ⊟ a) (a ⊟ b) A B) (≈-refl {wt (b ⊟ f) A B}))
            (solve 3 (λ c e d → (c ⊕ e) ⊕ d ⊜ e ⊕ (c ⊕ d)) refl (wt (l ⊟ a) A B) (wt (a ⊟ b) A B) (wt (b ⊟ f) A B)))
        eq : wt (a ⊟ b) A B ⊞ z ≈ wt (l ⊟ f) A B
        eq = ≈-sym {wt (l ⊟ f) A B} {wt (a ⊟ b) A B ⊞ z} (≈-trans {wt (l ⊟ f) A B} {wt (((l ⊟ a) ⊞v (a ⊟ b)) ⊞v (b ⊟ f)) A B} {wt (a ⊟ b) A B ⊞ z} vec add)

    -- Any two sites a, b with ⟨m,b⟩ ≤ ⟨m,a⟩ have weight wt (a − b) at most the weight of the sorted
    -- extreme gap.  `nn` is nonnegativity of wt (x − y) A B for sites x, y with ⟨A+B,y⟩ ≤ ⟨A+B,x⟩.
    spread-le-wd : ∀ A B sites {a b} → a ∈ sites → b ∈ sites →
      (∀ x y → x ∈ sites → y ∈ sites → dot (A ⊞v B) y ℚ.≤ dot (A ⊞v B) x → P (wt (x ⊟ y) A B)) →
      Le (wt (a ⊟ b) A B) (CF.wd K E tl A B (orderOn (A ⊞v B) sites))
    spread-le-wd A B sites {a} {b} a∈ b∈ nn = go A B (orderOn (A ⊞v B) sites)
      (OO.orderOn-sorted (A ⊞v B) sites)
      (∈-resp-↭ (↭-sym (OO.orderOn-↭ (A ⊞v B) sites)) a∈)
      (∈-resp-↭ (↭-sym (OO.orderOn-↭ (A ⊞v B) sites)) b∈)
      (λ x y x∈ y∈ → nn x y (∈-resp-↭ (OO.orderOn-↭ (A ⊞v B) sites) x∈) (∈-resp-↭ (OO.orderOn-↭ (A ⊞v B) sites) y∈))

------------------------------------------------------------------------
-- Transport through a division map

module _ (K : OrderedDomain) (E : Embedding K) (T : OrderedDomain) (D : W.DivMap K E T) where
  open OrderedDomain T renaming (Carrier to R) using (0#; _+_; _≤_; +-mono-≤)
  open Lemmas T using (≤-refl; ≤-trans; ≤-reflexive; +-identityʳ)
  open W.DivMap D using (q; q-cong; q-⊞; q-0; q-P)
  private
    _⊞_ = CP._⊞_ K E
    fr = CP.fr K E

  -- q is monotone for the fraction order.
  q-mono : ∀ {x y} → Le K E x y → q x ≤ q y
  q-mono {x} {y} (z , pz , h) = ≤-trans (≤-reflexive (sym (+-identityʳ (q x))))
    (≤-trans (+-mono-≤ (≤-refl {q x}) (q-P pz)) (≤-reflexive (trans (sym (q-⊞ x z)) (q-cong h))))

  sumT : ∀ {X : Set} → (X → R) → List X → R
  sumT g []       = 0#
  sumT g (x ∷ xs) = g x + sumT g xs

  -- q of a sum of fractions is the sum of the values; with q (fr ℓ) = ι ℓ this transports Σ fr ℓ to Σ ι ℓ.
  q-sumL : ∀ {X : Set} (f : X → CP.Frac K E) (g : X → R) → (∀ x → q (f x) ≡ g x) → ∀ xs → q (sumL K E f xs) ≡ sumT g xs
  q-sumL f g h []       = q-0
  q-sumL f g h (x ∷ xs) = trans (q-⊞ (f x) (sumL K E f xs)) (cong₂ _+_ (h x) (q-sumL f g h xs))

  -- Width bound.  `S x s` is the signed weight of edge x on sector s (Arithmetic.CroftonSum.signedW),
  -- G the sector bound (Arithmetic.CroftonCanonicalFacts.Gw).
  width-bound : ∀ {X Y : Set} (es : List X) (secs : List Y) (ℓ : X → OrderedDomain.Carrier K)
    (S : X → Y → CP.Frac K E) (G : Y → CP.Frac K E) {wL} →
    All (λ x → CP._≈_ K E (CW.quarter K E (sumL K E (S x) secs)) (fr (ℓ x))) es →
    All (λ s → Le K E (sumL K E (λ x → S x s) es) (G s)) secs →
    wL ≤ q (T3.half K E (sumL K E (λ x → fr (ℓ x)) es)) →
    wL ≤ q (T3.half K E (CW.quarter K E (sumL K E G secs)))
  width-bound es secs ℓ S G wire sec≤ h =
    ≤-trans h (q-mono (Le-map K E {T3.half K E} (half-Hom K E) {sumL K E (λ x → fr (ℓ x)) es} {CW.quarter K E (sumL K E G secs)} (edge-sum-le K E es secs ℓ S G wire sec≤)))
