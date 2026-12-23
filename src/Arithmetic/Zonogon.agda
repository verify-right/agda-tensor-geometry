{-# OPTIONS --safe --without-K #-}
-- The zonogon identity K + (−K) = Σ[0, eᵢ] as an equality of point sets.
--
-- For an angle-sorted rational polygon K with edges e₁,…,e_m
-- (Arithmetic.ProjectionChain.Polygon), V its vertex list and K = conv V,
--
--   z ∈ Σ[0, eᵢ]   iff   z = x − y  for some x, y ∈ K.
--
-- (⇐) is `Arithmetic.ZonogonFree.zonogon-free`, unconditional.
-- (⇒) combines equality of support functions (Arithmetic.PolygonSupport) with
-- support extensionality `support-ext`: if every upper bound of a finite
-- point list B in a direction u also bounds the list A, then conv A ⊆ conv B.
-- Support extensionality needs, for finite planar point lists, decidable
-- membership in the hull and a separating direction for non-members.
-- These are the fields of `PlanarSeparation`; this module assumes them
-- and proves everything else.  Statements below are therefore conditional
-- on that record (the `zonogon-free` direction is not).
--
-- Standard: Schneider, Convex Bodies: The Brunn–Minkowski Theory,
-- Thm 1.7.1 and Section 3.5.
module Arithmetic.Zonogon where

open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexClipTransport using (QModule; Linear)
open import Arithmetic.ConvexMap
open import Arithmetic.ConvexMinkowski
open import Arithmetic.PolygonSupport using (difference-support; zonogon-bound; zonogon-attained; posSum)
import Arithmetic.PolygonSupport as PS
open import Arithmetic.ProjectionChain
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.ZonogonFree using (zonogon-free)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃; Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; _⊔_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

open QModule QPlane
open Calc QPlane
open Mink QPlane

neg1 : ℚ
neg1 = - 1ℚ

-- the point set of a list
∈L : List Vec → Vec → Set
∈L A = _∈ A

------------------------------------------------------------------------
-- The linear form ⟨u, –⟩

dotL : Vec → Linear QPlane
dotL u = record { ℓ = dot u ; ℓ-⊕ = add ; ℓ-⊙ = scl ; ℓ-𝟎 = zer u }
  where
  add : ∀ x y → dot u (x ⊕ y) ≡ dot u x + dot u y
  add = λ { x y → go u x y }
    where
    go : ∀ u x y → dot u (x ⊕ y) ≡ dot u x + dot u y
    go (u₁ , u₂) (a , b) (c , d) = lem u₁ u₂ a b c d
      where
      lem : ∀ u₁ u₂ a b c d → u₁ * (a + c) + u₂ * (b + d) ≡ (u₁ * a + u₂ * b) + (u₁ * c + u₂ * d)
      lem = solve-∀
  scl : ∀ s x → dot u (s ⊙ x) ≡ s * dot u x
  scl s (a , b) = go u
    where
    go : ∀ u → dot u (s * a , s * b) ≡ s * dot u (a , b)
    go (u₁ , u₂) = lem s u₁ u₂ a b
      where
      lem : ∀ s u₁ u₂ a b → u₁ * (s * a) + u₂ * (s * b) ≡ s * (u₁ * a + u₂ * b)
      lem = solve-∀
  zer : ∀ u → dot u 𝟎 ≡ 0ℚ
  zer (u₁ , u₂) = lem u₁ u₂
    where
    lem : ∀ u₁ u₂ → u₁ * 0ℚ + u₂ * 0ℚ ≡ 0ℚ
    lem = solve-∀

-- A point of a hull respects every upper bound valid on its generators.
conv-bound : ∀ {W x} u {c} → (∀ {p} → W p → dot u p ≤ c) → Conv W x → dot u x ≤ c
conv-bound u ub (ws , m , refl) = Mink.Hull.ℓ-bound QPlane (dotL u) ub ws m

------------------------------------------------------------------------
-- Support extensionality (conditional on planar separation)

record PlanarSeparation : Set where
  field
    dec : ∀ A x → Dec (Conv (∈L A) x)
    sep : ∀ A x → ¬ Conv (∈L A) x → ∃ λ u → ∀ {b} → b ∈ A → dot u b < dot u x

private
  top : (f : Vec → ℚ) → List Vec → ℚ → ℚ
  top f [] r = r
  top f (b ∷ B) r = f b ⊔ top f B r

  top-≥ : ∀ f B r {b} → b ∈ B → f b ≤ top f B r
  top-≥ f (b ∷ B) r (here refl) = Q.p≤p⊔q (f b) _
  top-≥ f (b ∷ B) r (there m) = Q.≤-trans (top-≥ f B r m) (Q.p≤q⊔p (f b) (top f B r))

  top-< : ∀ f B r r′ → r < r′ → (∀ {b} → b ∈ B → f b < r′) → top f B r < r′
  top-< f [] r r′ lt h = lt
  top-< f (b ∷ B) r r′ lt h with Q.≤-total (f b) (top f B r)
  ... | inj₁ le = subst (_< r′) (sym (Q.p≤q⇒p⊔q≡q le)) (top-< f B r r′ lt (λ m → h (there m)))
  ... | inj₂ ge = subst (_< r′) (sym (Q.p≥q⇒p⊔q≡p ge)) (h (here refl))

-- Theorem (conditional on PlanarSeparation).  If every upper bound of B in
-- every direction bounds A, then conv A ⊆ conv B.
support-ext : PlanarSeparation → ∀ (A B : List Vec) →
  (∀ u c → (∀ {b} → b ∈ B → dot u b ≤ c) → ∀ {a} → a ∈ A → dot u a ≤ c) →
  ∀ {x} → Conv (∈L A) x → Conv (∈L B) x
support-ext S A B bd {x} cx with PlanarSeparation.dec S B x
... | yes cb = cb
... | no ¬cb with PlanarSeparation.sep S B x ¬cb
...   | u , lt = ⊥-elim (Q.<-irrefl refl (Q.≤-<-trans (conv-bound u (bd u c ub) cx) c<))
  where
  r = dot u x - 1ℚ
  c = top (dot u) B (dot u x - 1ℚ)
  ub : ∀ {b} → b ∈ B → dot u b ≤ c
  ub m = top-≥ (dot u) B _ m
  c< : c < dot u x
  c< = top-< (dot u) B _ _ (subst (dot u x - 1ℚ <_) (Q.+-identityʳ (dot u x))
         (Q.+-monoʳ-< (dot u x) (Q.negative⁻¹ (- 1ℚ)))) lt

------------------------------------------------------------------------
-- Vertex differences as a list

private
  rowD : Vec → List Vec → List Vec
  rowD q [] = []
  rowD q (q′ ∷ W) = (q ⊕ neg1 ⊙ q′) ∷ rowD q W

  diffs : List Vec → List Vec → List Vec
  diffs [] W = []
  diffs (q ∷ V) W = rowD q W ++ diffs V W

  rowD⁺ : ∀ {q q′ W} → q′ ∈ W → q ⊕ neg1 ⊙ q′ ∈ rowD q W
  rowD⁺ (here refl) = here refl
  rowD⁺ (there m) = there (rowD⁺ m)

  rowD⁻ : ∀ {q z} W → z ∈ rowD q W → ∃ λ q′ → q′ ∈ W × z ≡ q ⊕ neg1 ⊙ q′
  rowD⁻ [] ()
  rowD⁻ (q′ ∷ W) (here e) = q′ , here refl , e
  rowD⁻ (q′ ∷ W) (there m) with rowD⁻ W m
  ... | q″ , m″ , e = q″ , there m″ , e

  diffs⁺ : ∀ {V W q q′} → q ∈ V → q′ ∈ W → q ⊕ neg1 ⊙ q′ ∈ diffs V W
  diffs⁺ {q = q} (here refl) m′ = ∈-++⁺ˡ (rowD⁺ m′)
  diffs⁺ {W = W} (there m) m′ = ∈-++⁺ʳ _ (diffs⁺ m m′)

  diffs⁻ : ∀ {z} V W → z ∈ diffs V W → ∃ λ q → ∃ λ q′ → q ∈ V × q′ ∈ W × z ≡ q ⊕ neg1 ⊙ q′
  diffs⁻ [] W ()
  diffs⁻ (q ∷ V) W m with ∈-++⁻ (rowD q W) m
  ... | inj₁ r with rowD⁻ W r
  ...   | q′ , m′ , e = q , q′ , here refl , m′ , e
  diffs⁻ (q ∷ V) W m | inj₂ r with diffs⁻ V W r
  ...   | q₁ , q′ , m₁ , m′ , e = q₁ , q′ , there m₁ , m′ , e

  -- the two subset-sum lists agree
  ss≡ : ∀ es → subsetSums es ≡ PS.subsetSums es
  ss≡ [] = refl
  ss≡ (e ∷ es) = cong (λ L → L ++ map (e ⊕_) L) (ss≡ es)

  neg-dot : ∀ u q q′ → dot u (q ⊕ neg1 ⊙ q′) ≡ dot u q - dot u q′
  neg-dot u q q′ = trans (Linear.ℓ-⊕ L q (neg1 ⊙ q′)) (cong (dot u q +_) (trans (Linear.ℓ-⊙ L neg1 q′) (lem (dot u q′))))
    where
    L = dotL u
    lem : ∀ t → neg1 * t ≡ - t
    lem = solve-∀

  negMap : LinearMap QPlane QPlane
  negMap = record
    { T = neg1 ⊙_
    ; T-⊕ = ⊙-distribˡ neg1
    ; T-⊙ = λ s x → trans (sym (⊙-assoc neg1 s x)) (trans (cong (_⊙ x) (Q.*-comm neg1 s)) (⊙-assoc s neg1 x))
    }

private
  incl : ∀ V {w} → w ∈ diffs V V → Sum (∈L V) (Image (neg1 ⊙_) (∈L V)) w
  incl V {w} m with diffs⁻ V V m
  ... | q , q′ , mq , mq′ , e = q , neg1 ⊙ q′ , mq , (q′ , mq′ , refl) , sym e

  bd : ∀ (P : Polygon) p u c → (∀ {b} → b ∈ diffs (vertices p (edges P)) (vertices p (edges P)) → dot u b ≤ c) →
    ∀ {a} → a ∈ subsetSums (edges P) → dot u a ≤ c
  bd P p u c ub {a} m = Q.≤-trans (All.lookup (zonogon-bound u (edges P)) (subst (a ∈_) (ss≡ (edges P)) m)) z≤c
    where
    att = proj₂ (difference-support P u p)
    q = proj₁ att
    q′ = proj₁ (proj₂ att)
    z≤c : posSum (map (dot u) (edges P)) ≤ c
    z≤c = Q.≤-trans (Q.≤-reflexive (sym (proj₂ (proj₂ (proj₂ (proj₂ att))))))
      (Q.≤-trans (Q.≤-reflexive (sym (neg-dot u q q′)))
        (ub (diffs⁺ (proj₁ (proj₂ (proj₂ att))) (proj₁ (proj₂ (proj₂ (proj₂ att)))))))

  diffHull : PlanarSeparation → ∀ (P : Polygon) p {z} → Zono (edges P) z →
    Conv (Sum (∈L (vertices p (edges P))) (Image (neg1 ⊙_) (∈L (vertices p (edges P))))) z
  diffHull S P p zz = conv-mono (incl V)
    (support-ext S (subsetSums (edges P)) (diffs V V) (bd P p) (zono→conv (edges P) zz))
    where V = vertices p (edges P)

-- Theorem (conditional on PlanarSeparation).  Every point of the zonogon of
-- the edges is a difference of two points of K = conv (vertices).
zonogon-set : PlanarSeparation → ∀ (P : Polygon) p {z} → Zono (edges P) z →
  Σ Vec λ x → Σ Vec λ y → Conv (∈L (vertices p (edges P))) x × Conv (∈L (vertices p (edges P))) y × x ⊕ neg1 ⊙ y ≡ z
zonogon-set S P p zz = finish (conv-sum⁻ (diffHull S P p zz))
  where
  finish : ∀ {z} → (Σ Vec λ x → Σ Vec λ y → Conv (∈L (vertices p (edges P))) x
             × Conv (Image (neg1 ⊙_) (∈L (vertices p (edges P)))) y × x ⊕ y ≡ z) →
    Σ Vec λ x → Σ Vec λ y → Conv (∈L (vertices p (edges P))) x × Conv (∈L (vertices p (edges P))) y × x ⊕ neg1 ⊙ y ≡ z
  finish (x , y′ , cx , cy′ , e) with Maps.conv-map⁻ QPlane QPlane negMap (∈L (vertices p (edges P))) cy′
  ... | y , cy , refl = x , y , cx , cy , e

-- Theorem R26 (conditional on PlanarSeparation).  Σ[0, eᵢ] = K + (−K).
zonogon-iff : PlanarSeparation → ∀ (P : Polygon) p {z} →
  (Zono (edges P) z → Σ Vec λ x → Σ Vec λ y → Conv (∈L (vertices p (edges P))) x
    × Conv (∈L (vertices p (edges P))) y × x ⊕ neg1 ⊙ y ≡ z) × ((Σ Vec λ x → Σ Vec λ y → Conv (∈L (vertices p (edges P))) x
    × Conv (∈L (vertices p (edges P))) y × x ⊕ neg1 ⊙ y ≡ z) → Zono (edges P) z)
zonogon-iff S P p {z} =
  zonogon-set S P p ,
  λ { (x , y , cx , cy , refl) → zonogon-free p (edges P) (closed P) cx cy }
