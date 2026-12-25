{-# OPTIONS --safe --without-K #-}
-- The sector facts of `Arithmetic.CroftonEqualRankPrice.equal-rank-price` for sites in
-- strictly convex position.
--
-- Let p₀ … pₙ be distinct sites in convex position (Arithmetic.CroftonConvexUnimodal.Convex).
-- Write closed S for the sum of the signed weights S (pᵢ − pᵢ₊₁) around the polygon, and
-- diagG (A , B) for closed (λ e → signedW e (A , B)).
--
-- Theorem `diagonal-facts`. On every sector (A , B), with the sites sorted by
-- ⟨A+B,·⟩ as a ∷ b ∷ bs and c = their last element,
--
--   wt (c − a) A B ⊞ wt (c − a) A B ≈ diagG (A , B).
--
-- Proof, for a sector with m = A + B.
--  * Ties. Every nonzero pair difference e is `Compat` with the sector
--    (Arithmetic.CroftonComplete.sectors-complete) and cross A B ≠ 0, so ⟨m,e⟩ = 0 forces
--    e = 0 (`tie⇒equal`): ⟨m,·⟩ is injective on the sites (`inj`).
--  * The first site a of the sorted list minimises ⟨m,·⟩. Rotating the polygon to a,
--    Arithmetic.CroftonConvexUnimodal.convex-unimodal splits the walk into an ascent and a
--    descent. The top b of the ascent is a maximum of ⟨m,·⟩ over the sites, like c, so b = c.
--  * `mountain-sum` (Arithmetic.CroftonCyclicSum) gives closed S ≈ w (b − a) ⊞ w (b − a), with
--    w = wt · A B additive (`wt-add`), and `closed-rot` moves the base vertex to a.
module Arithmetic.CroftonDiagonalFacts where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonArcs as CA
open import Arithmetic.CroftonChains using (last; Asc; Desc; Asc⇒≤last; Desc⇒≤head)
import Arithmetic.CroftonComplete as CC
open import Arithmetic.CroftonConvexUnimodal using (Convex; rotate; convex-unimodal)
import Arithmetic.CroftonCyclicSum as CY
import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonOrderOn as OO
import Arithmetic.CroftonPrice as CP
open import Arithmetic.CroftonSectors using (_⊟_; 0v; sectors; orderOn; pairDiffs; tie⇒equal; Compat) renaming (_⊞_ to _⊞v_)
open import Arithmetic.CroftonSpectatorSplit {Point} using (Unique; Split; split-two)
open import Arithmetic.CroftonSpectatorWire using (pd-mem)
import Arithmetic.CroftonStrict as CS′
import Arithmetic.CroftonSum as CS
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.CroftonWeightAlgebra as WA
import Arithmetic.CroftonRay as CR
open import Arithmetic.CroftonWeight using (crossℚ)
open import Data.Integer.Base using (+_)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec; dot; cross; neg)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-∃++; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym; ↭-trans)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭; ↭-length; ++-comm)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AP
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ; _≤_; s≤s)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (≡-dec)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_≤_ to _≤ℚ_; _<_ to _<ℚ_; _+_ to _+ℚ_; _-_ to _-ℚ_; _*_ to _*ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
import Data.List.Properties as LP

----------------------------------------------------------------
-- Vector and list identities

⊟-self : ∀ x → x ⊟ x ≡ 0v
⊟-self (x₁ , x₂) = cong₂ _,_ (Q.+-inverseʳ x₁) (Q.+-inverseʳ x₂)

⊟-zero : ∀ p q → p ⊟ q ≡ 0v → p ≡ q
⊟-zero = TS.⊟-zero

sub-zero : ∀ a b → a -ℚ b ≡ 0ℚ → a ≡ b
sub-zero a b z = trans (back a b) (trans (cong (_+ℚ b) z) (Q.+-identityˡ b))
  where
  back : ∀ a b → a ≡ (a -ℚ b) +ℚ b
  back = solve-∀

lastIn : ∀ x xs → last x xs ∈ x ∷ xs
lastIn x []       = here refl
lastIn x (y ∷ ys) = there (lastIn y ys)

-- a sorted list has its last element as a maximum
maxLast : ∀ (R : Vec → Vec → Set) a bs → (∀ {x y z} → R x y → R y z → R x z) → (∀ x → R x x) →
  AllPairs R (a ∷ bs) → All (λ v → R v (last a bs)) (a ∷ bs)
maxLast R a []       tr rf _            = rf a ∷ []
maxLast R a (b ∷ bs) tr rf (ab ∷ sorted) with maxLast R b bs tr rf sorted
... | rest = tr (All.lookup ab (lastIn b bs)) (rf _) ∷ rest

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; 0#; 1#; _*_)
  open Lengths K E using (IsLenK)
  open Lemmas K
  open S using (solve; _:*_; _:=_; con)
  open Embedding E using (ι; ι-0)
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
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
    ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}
    ≈-sym : ∀ {x y} → x ≈ y → y ≈ x
    ≈-sym {x} {y} = CP.≈-sym K E {x} {y}
    infixl 6 _⊟F_
    _⊟F_ : Frac → Frac → Frac
    _⊟F_ = CP._⊟_ K E
    ⊞-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x ⊞ y ≈ x′ ⊞ y′
    ⊞-cong {x} {x′} {y} {y′} = CS.⊞F-cong K E {x} {x′} {y} {y′}

  module WithTotal (tl : ∀ v → Σ Carrier (IsLenK v)) where
    open CS.WithTotal K E tl using (wt; signedW; signedW-pos; signedW-neg)
    open WA.WithTotal K E tl using (wt-add)
    open CR.WithTotal K E tl using (φV; φV-go)
    open ER.WithTotal K E tl using (Facts; lastOf)

    ----------------------------------------------------------------
    -- The weight of the zero gap

    private
      cross-zero : ∀ A → crossℚ A CR.zeroP ≡ 0ℚ
      cross-zero (a₁ , a₂) = go a₁ a₂
        where
        go : ∀ a₁ a₂ → a₁ *ℚ 0ℚ -ℚ a₂ *ℚ 0ℚ ≡ 0ℚ
        go = solve-∀

      φV-zero-go : ∀ A (t : Dec (A ≡ CR.zeroP)) → φV-go CR.zeroP A t ≈ fr 0#
      φV-zero-go A (yes _) = ≈-refl {fr 0#}
      φV-zero-go A (no nz) = trans (cong (λ t → ι t * 1#) (cross-zero A))
        (trans (cong (_* 1#) ι-0) (solve 1 (λ L → (con (+ 0) :* con (+ 1)) := (con (+ 0) :* L)) refl L))
        where L = proj₁ (tl A)

    wt-zero : ∀ A B → wt 0v A B ≈ fr 0#
    wt-zero A B = ≈-trans {wt 0v A B} {fr 0# ⊟F fr 0#} {fr 0#}
      (CP.⊟-cong K E {φV 0v A} {fr 0#} {φV 0v B} {fr 0#} (φV-zero-go A (CR.isZero? A)) (φV-zero-go B (CR.isZero? B)))
      (CS.⊟F-self K E (fr 0#))

    last≡lastOf : ∀ x xs → last x xs ≡ lastOf x xs
    last≡lastOf x []       = refl
    last≡lastOf x (y ∷ ys) = last≡lastOf y ys

    ----------------------------------------------------------------
    -- One sector

    module Sector (sites : List Vec) (uniq : Unique sites) (A B : Vec) (sp : 0ℚ <ℚ cross A B)
      (cp : ∀ e → e ∈ pairDiffs sites → e ≢ 0v → Compat A B e) where

      m : Vec
      m = A ⊞v B

      w S : Vec → Frac
      w d = wt d A B
      S e = signedW e (A , B)

      P : Vec → Set
      P = _∈ sites

      c≢0 : cross A B ≢ 0ℚ
      c≢0 z = Q.<⇒≢ sp (sym z)

      dz : ∀ {x y} → dot m x ≡ dot m y → dot m (x ⊟ y) ≡ 0ℚ
      dz {x} {y} h = trans (CY.dot-⊟ m x y) (trans (cong (_-ℚ dot m y) h) (Q.+-inverseʳ (dot m y)))

      tz : ∀ e → e ∈ pairDiffs sites → dot m e ≡ 0ℚ → Dec (e ≡ 0v) → e ≡ 0v
      tz e mem h (yes z) = z
      tz e mem h (no nz) = tie⇒equal {A} {B} {e} (cp e mem nz) c≢0 h

      -- ⟨m,·⟩ is injective on the sites
      inj : ∀ {x y} → x ∈ sites → y ∈ sites → dot m x ≡ dot m y → x ≡ y
      inj {x} {y} mx my h = go (≡-dec Q._≟_ Q._≟_ x y)
        where
        cases : Split x y sites → x ≡ y
        cases (S₁ , p , S₂ , q , S₃ , eq , _ , _ , _ , inj₁ (refl , refl)) =
          ⊟-zero p q (tz (p ⊟ q) (subst (λ L → (p ⊟ q) ∈ pairDiffs L) (sym eq) (pd-mem S₁ p S₂ q S₃))
            (dz h) (≡-dec Q._≟_ Q._≟_ (p ⊟ q) 0v))
        cases (S₁ , p , S₂ , q , S₃ , eq , _ , _ , _ , inj₂ (refl , refl)) =
          sym (⊟-zero p q (tz (p ⊟ q) (subst (λ L → (p ⊟ q) ∈ pairDiffs L) (sym eq) (pd-mem S₁ p S₂ q S₃))
            (dz (sym h)) (≡-dec Q._≟_ Q._≟_ (p ⊟ q) 0v)))
        go : Dec (x ≡ y) → x ≡ y
        go (yes e) = e
        go (no n)  = cases (split-two mx my n uniq)

      tie : ∀ x y → P x → P y → dot m (x ⊟ y) ≡ 0ℚ → w (neg (x ⊟ y)) ≈ w (x ⊟ y)
      tie x y px py h = go (inj px py (sub-zero (dot m x) (dot m y) (trans (sym (CY.dot-⊟ m x y)) h)))
        where
        go : x ≡ y → w (neg (x ⊟ y)) ≈ w (x ⊟ y)
        go refl = subst (λ v → w (neg v) ≈ w v) (sym (⊟-self x)) (≈-refl {w 0v})

      w-zero : ∀ x → w (x ⊟ x) ≈ fr 0#
      w-zero x = subst (λ v → w v ≈ fr 0#) (sym (⊟-self x)) (wt-zero A B)

      S⁺ : ∀ e → 0ℚ <ℚ dot m e → S e ≈ w e
      S⁺ e h = subst (λ v → S e ≈ v) (signedW-pos e A B h) (≈-refl {S e})

      S⁻ : ∀ e → ¬ (0ℚ <ℚ dot m e) → S e ≈ w (neg e)
      S⁻ e h = subst (λ v → S e ≈ v) (signedW-neg e A B h) (≈-refl {S e})

      -- The polygon a, x, zs, with a minimal and c maximal for ⟨m,·⟩, has closed sum 2 w (c − a).
      mount : ∀ a x zs → Convex (a ∷ x ∷ zs) → (a ∷ x ∷ zs) ↭ sites →
        (∀ {v} → v ∈ sites → dot m a ≤ℚ dot m v) → ∀ c → c ∈ sites → (∀ {v} → v ∈ sites → dot m v ≤ℚ dot m c) →
        CY.closed K E S (a ∷ x ∷ zs) ≈ w (c ⊟ a) ⊞ w (c ⊟ a)
      mount a x zs cv ρ amin c mc cmax =
        fin (convex-unimodal m a x zs cv (All.tabulate (λ {v} h → amin (∈-resp-↭ ρ (there h)))))
        where
        fin : Σ (List Vec) (λ U → Σ (List Vec) λ D → (zs ++ a ∷ [] ≡ U ++ D) × Asc m x U ×
                Desc m (last x U) D × (last (last x U) D ≡ a)) →
              CY.closed K E S (a ∷ x ∷ zs) ≈ w (c ⊟ a) ⊞ w (c ⊟ a)
        fin (U , D , eq , au , db , le) = ≈-trans {CY.closed K E S (a ∷ x ∷ zs)} {w (b ⊟ a) ⊞ w (b ⊟ a)} {w (c ⊟ a) ⊞ w (c ⊟ a)}
          (subst (λ L → CY.edgeSum K E S a (x ∷ L) ≈ w (b ⊟ a) ⊞ w (b ⊟ a)) (sym eq) mtn)
          (subst (λ v → w (b ⊟ a) ⊞ w (b ⊟ a) ≈ w (v ⊟ a) ⊞ w (v ⊟ a)) bc (≈-refl {w (b ⊟ a) ⊞ w (b ⊟ a)}))
          where
          b = last x U
          ma : a ∈ sites
          ma = ∈-resp-↭ ρ (here refl)
          sub : ∀ {v} → v ∈ x ∷ (zs ++ a ∷ []) → v ∈ sites
          sub (here e)  = ∈-resp-↭ ρ (there (here e))
          sub (there h) = ∈-resp-↭ ρ (go (∈-++⁻ zs h))
            where
            go : _ → _
            go (inj₁ vz)       = there (there vz)
            go (inj₂ (here e)) = here e
          W∈ : ∀ {v} → v ∈ (x ∷ U) ++ D → v ∈ sites
          W∈ h = sub (subst (λ L → _ ∈ x ∷ L) (sym eq) h)
          top : dot m x ≤ℚ dot m b × All (λ v → dot m v ≤ℚ dot m b) U
          top = Asc⇒≤last m x U au
          allW : All (λ v → dot m v ≤ℚ dot m b) ((x ∷ U) ++ D)
          allW = AP.++⁺ (proj₁ top ∷ proj₂ top) (Desc⇒≤head m (last x U) D db)
          mb : b ∈ sites
          mb = W∈ (∈-++⁺ˡ (lastIn x U))
          mx : x ∈ sites
          mx = ∈-resp-↭ ρ (there (here refl))
          cb : dot m c ≤ℚ dot m b
          cb = go (∈-resp-↭ (↭-sym ρ) mc)
            where
            go : c ∈ a ∷ x ∷ zs → dot m c ≤ℚ dot m b
            go (here refl)  = Q.≤-trans (amin mx) (proj₁ top)
            go (there (here refl)) = proj₁ top
            go (there (there h)) = All.lookup allW (subst (λ L → c ∈ x ∷ L) eq (there (∈-++⁺ˡ h)))
          bc : b ≡ c
          bc = inj mb mc (Q.≤-antisym (cmax mb) cb)
          pU : All P (x ∷ U)
          pU = All.tabulate (λ h → W∈ (∈-++⁺ˡ h))
          pD : All P D
          pD = All.tabulate (λ h → W∈ (∈-++⁺ʳ (x ∷ U) h))
          mtn : CY.edgeSum K E S a (x ∷ U ++ D) ≈ w (b ⊟ a) ⊞ w (b ⊟ a)
          mtn = CY.mountain-sum K E m w S P (λ d e → wt-add d e A B) w-zero S⁺ S⁻ tie a (x ∷ U) D ma pU pD (amin mx , au) db le

      G : Frac
      G = CY.closed K E S sites

      -- Facts for the sorted list L of the sites
      facts-of : ∀ L → L ↭ sites → AllPairs (λ x y → dot m x ≤ℚ dot m y) L → Convex sites → 2 ≤ length L →
        Facts P (λ s → CY.closed K E (λ e → signedW e s) sites) A B L
      facts-of []            _ _      _  ()
      facts-of (a ∷ [])      _ _      _  (s≤s ())
      facts-of (a ∷ b ∷ bs)  ρ sorted cv len = a , b , bs , refl , All.tabulate (λ h → ∈-resp-↭ ρ h)
          , subst (λ v → w (v ⊟ a) ⊞ w (v ⊟ a) ≈ G) (last≡lastOf b bs) res
        where
        L = a ∷ b ∷ bs
        c = last a (b ∷ bs)
        ma : a ∈ sites
        ma = ∈-resp-↭ ρ (here refl)
        amin : ∀ {v} → v ∈ sites → dot m a ≤ℚ dot m v
        amin h = go (∈-resp-↭ (↭-sym ρ) h)
          where
          go : _ ∈ L → _
          go (here refl) = Q.≤-refl
          go (there h′)  = All.lookup (headAll sorted) h′
            where headAll : AllPairs _ L → All (λ y → dot m a ≤ℚ dot m y) (b ∷ bs)
                  headAll (ab ∷ _) = ab
        cmax : ∀ {v} → v ∈ sites → dot m v ≤ℚ dot m c
        cmax h = All.lookup (maxLast (λ x y → dot m x ≤ℚ dot m y) a (b ∷ bs) Q.≤-trans (λ _ → Q.≤-refl) sorted)
          (∈-resp-↭ (↭-sym ρ) h)
        mc : c ∈ sites
        mc = ∈-resp-↭ ρ (lastIn a (b ∷ bs))
        -- rotate the polygon to start at a
        rot : ∀ X Y → sites ≡ X ++ a ∷ Y → G ≈ w (c ⊟ a) ⊞ w (c ⊟ a)
        rot X Y eq = ≈-trans {G} {CY.closed K E S (a ∷ Y ++ X)} {w (c ⊟ a) ⊞ w (c ⊟ a)}
          (≈-trans {G} {CY.closed K E S (X ++ a ∷ Y)} {CY.closed K E S (a ∷ Y ++ X)}
            (CY.closed-cong K E S eq) (CY.closed-rot K E S X a Y))
          (fin (Y ++ X) σ (rotate X (a ∷ Y) (subst Convex eq cv)))
          where
          σ : (a ∷ Y ++ X) ↭ sites
          σ = subst ((a ∷ Y ++ X) ↭_) (sym eq) (↭-sym (++-comm X (a ∷ Y)))
          fin : ∀ T → (a ∷ T) ↭ sites → Convex (a ∷ T) → CY.closed K E S (a ∷ T) ≈ w (c ⊟ a) ⊞ w (c ⊟ a)
          fin []      σ′ _  = ⊥-elim (absurd (subst (2 ≤_) (trans (↭-length ρ) (sym (↭-length σ′))) len))
            where absurd : 2 ≤ 1 → _
                  absurd (s≤s ())
          fin (x ∷ T) σ′ cv′ = mount a x T cv′ σ′ amin c mc cmax
        res : w (c ⊟ a) ⊞ w (c ⊟ a) ≈ G
        res = ≈-sym {G} {w (c ⊟ a) ⊞ w (c ⊟ a)} (rot′ (∈-∃++ ma))
          where
          rot′ : _ → G ≈ w (c ⊟ a) ⊞ w (c ⊟ a)
          rot′ (X , Y , eq) = rot X Y eq

    ----------------------------------------------------------------
    -- All sectors

    -- the signed edge sum around the polygon, on the sector s
    diagG : List Vec → Vec × Vec → Frac
    diagG sites s = CY.closed K E (λ e → signedW e s) sites

    -- Theorem. For distinct sites in convex position, every sector satisfies the
    -- hypothesis `Facts` of `equal-rank-price`, with G = diagG.
    diagonal-facts : ∀ sites → Unique sites → Convex sites → 2 ≤ length sites →
      All (λ s → Facts (_∈ sites) (diagG sites) (proj₁ s) (proj₂ s) (orderOn (proj₁ s ⊞v proj₂ s) sites)) (sectors sites)
    diagonal-facts sites uniq cv len = build (sectors sites) (swap (sectors sites) cp-all) (CA.sectors-strict sites)
      where
      cp-all : ∀ e → e ∈ pairDiffs sites → e ≢ 0v → All (λ p → Compat (proj₁ p) (proj₂ p) e) (sectors sites)
      cp-all e mem nz = CC.sectors-complete sites mem nz

      swap : ∀ ps → (∀ e → e ∈ pairDiffs sites → e ≢ 0v → All (λ p → Compat (proj₁ p) (proj₂ p) e) ps) →
        All (λ p → ∀ e → e ∈ pairDiffs sites → e ≢ 0v → Compat (proj₁ p) (proj₂ p) e) ps
      swap []       _ = []
      swap (p ∷ ps) h = (λ e mem nz → All.head (h e mem nz)) ∷ swap ps (λ e mem nz → All.tail (h e mem nz))

      build : ∀ ps → All (λ p → ∀ e → e ∈ pairDiffs sites → e ≢ 0v → Compat (proj₁ p) (proj₂ p) e) ps → All CS′.SP ps →
        All (λ s → Facts (_∈ sites) (diagG sites) (proj₁ s) (proj₂ s) (orderOn (proj₁ s ⊞v proj₂ s) sites)) ps
      build []             []         []         = []
      build ((A , B) ∷ ps) (cp ∷ cps) (sp ∷ sps) =
        Sector.facts-of sites uniq A B sp cp (orderOn (A ⊞v B) sites) (OO.orderOn-↭ (A ⊞v B) sites)
          (OO.orderOn-sorted (A ⊞v B) sites) cv (subst (2 ≤_) (sym (↭-length (OO.orderOn-↭ (A ⊞v B) sites))) len)
        ∷ build ps cps sps
