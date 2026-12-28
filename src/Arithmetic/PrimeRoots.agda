{-# OPTIONS --safe --without-K #-}
-- Square roots of the radicands inside a radical tower.
--
-- In K(p ∷ ps) = K(ps)[√p] the element √p = (0, 1) is nonnegative and squares
-- to the image of p; a nonnegative square root in K(ps) embeds into
-- K(p ∷ ps). By induction on ps, every radicand p ∈ ps has a nonnegative
-- square root in K(ps) (`roots`).
--
-- A product of such roots, one for each entry of a list fs of radicands, is
-- nonnegative and squares to the image of ∏ fs (`root-product`). This gives
-- the length of a vector whose squared norm is a product of radicands.
module Arithmetic.PrimeRoots where

open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainEmbedding using (Embedding)
open import Arithmetic.RadicalOrderOver using (module Order)
open import Arithmetic.RadicalTowerOrder using (Good; Indep; Pos; Level; tower)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
import Data.List.Relation.Unary.All as All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (subst)
open import Data.Sum.Base using (inj₂)
open import Arithmetic.RadicalTower using (ℕ→ℚ; ℕ→ℚ-*)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.ListAction using (product)
import Data.Rational.Properties as Q
open import Data.Rational.Base using (ℚ; 1ℚ) renaming (_*_ to _*ℚ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

-- r is a nonnegative square root of the image of p.
Root : (K : OrderedDomain) → Embedding K → ℚ → Set
Root K E p = Σ Carrier λ r → 0# ≤ r × r * r ≡ ι p
  where open OrderedDomain K using (Carrier; 0#; _≤_; _*_)
        open Embedding E using (ι)

-- √d in K[√d], and the embedding of roots.
module ExtRoot (K : OrderedDomain) (d : OrderedDomain.Carrier K)
  (0<d : Lemmas._<_ K (OrderedDomain.0# K) d)
  (irr : ∀ a b → OrderedDomain._*_ K a a ≡ OrderedDomain._*_ K d (OrderedDomain._*_ K b b) →
         a ≡ OrderedDomain.0# K × b ≡ OrderedDomain.0# K) where
  open OrderedDomain K using (Carrier; _+_; _*_; 1#; 0#; _≤_)
  open Lemmas K
  open S using (solve; _:+_; _:*_; con; _:=_)
  module E = Order.Ext K d 0<d irr
  open E using (R; _⊗_; emb; zeroR; NN⇒≥0; T2; _≤R_; extension)

  √d : R
  √d = 0# , 1#

  √d-sq : √d ⊗ √d ≡ emb d
  √d-sq = cong₂ _,_
    (solve 1 (λ d → (con (+ 0) :* con (+ 0)) :+ (d :* (con (+ 1) :* con (+ 1))) := d) refl d)
    (solve 0 ((con (+ 0) :* con (+ 1)) :+ (con (+ 1) :* con (+ 0)) := con (+ 0)) refl)

  0≤√d : zeroR ≤R √d
  0≤√d = NN⇒≥0 {√d} (inj₂ (0≤1 , ≤-trans (≤-reflexive e0) (≤-trans (<⇒≤ 0<d) (≤-reflexive (sym e1)))))
    where
    e0 : 0# * 0# ≡ 0#
    e0 = solve 0 (con (+ 0) :* con (+ 0) := con (+ 0)) refl
    e1 : d * (1# * 1#) ≡ d
    e1 = solve 1 (λ d → d :* (con (+ 1) :* con (+ 1)) := d) refl d
    0≤1 : 0# ≤ 1#
    0≤1 = ≤-trans (square≥0 1#) (≤-reflexive (solve 0 (con (+ 1) :* con (+ 1) := con (+ 1)) refl))

-- The two facts about K[√d] needed for the induction, with the extension
-- recovered from the expected type.
ext-root : ∀ {K d 0<d irr} →
  Σ (Order.Ext.R K d 0<d irr) λ r →
    Order.Ext._≤R_ K d 0<d irr (Order.Ext.zeroR K d 0<d irr) r
    × Order.Ext._⊗_ K d 0<d irr r r ≡ Order.Ext.emb K d 0<d irr d
ext-root {K} {d} {0<d} {irr} = ExtRoot.√d K d 0<d irr , ExtRoot.0≤√d K d 0<d irr , ExtRoot.√d-sq K d 0<d irr

ext-lift : ∀ {K d 0<d irr r x} → OrderedDomain._≤_ K (OrderedDomain.0# K) r →
  OrderedDomain._*_ K r r ≡ x →
  Order.Ext._≤R_ K d 0<d irr (Order.Ext.zeroR K d 0<d irr) (Order.Ext.emb K d 0<d irr r)
  × Order.Ext._⊗_ K d 0<d irr (Order.Ext.emb K d 0<d irr r) (Order.Ext.emb K d 0<d irr r) ≡ Order.Ext.emb K d 0<d irr x
ext-lift {K} {d} {0<d} {irr} {r} 0≤r refl = Order.Ext.emb-≤ K d 0<d irr 0≤r , Order.Ext.emb-⊗ K d 0<d irr r r

-- The data defining the extension in Arithmetic.RadicalTowerOrder.next.
module Step {ps} (L : Level ps) (p : ℚ) (pos : Pos p) (Ip : Indep ps p) where
  open Level L
  open Embedding embedding
  open OrderedDomain K using (0#)
  open Lemmas K using (_<_; ≤-trans; ≤-reflexive)
  q = ι p
  0<q : 0# < q
  0<q = ≤-trans (≤-reflexive (sym ι-0)) (ι-≤ (proj₁ pos)) , λ e → proj₂ pos (sym (ι-inj0 (sym e)))
  irrq = irr p Ip

-- Every radicand of the tower has a nonnegative square root in it.
roots : ∀ ps (G : Good ps) {p} → p ∈ ps →
  Root (Level.K (tower ps G)) (Level.embedding (tower ps G)) p
roots (p ∷ ps) (G , pos , Ip) (here refl) = ext-root {Level.K (tower ps G)} {Step.q (tower ps G) p pos Ip} {Step.0<q (tower ps G) p pos Ip} {Step.irrq (tower ps G) p pos Ip}
roots (p ∷ ps) (G , pos , Ip) (there h) with roots ps G h
... | r , 0≤r , sq = (r , OrderedDomain.0# (Level.K (tower ps G))) , ext-lift {Level.K (tower ps G)} {Step.q (tower ps G) p pos Ip} {Step.0<q (tower ps G) p pos Ip} {Step.irrq (tower ps G) p pos Ip} 0≤r sq

-- A nonnegative root of ∏ fs from roots of the entries.
root-product : ∀ (K : OrderedDomain) (E : Embedding K) fs →
  All (λ f → Root K E (ℕ→ℚ f)) fs → Root K E (ℕ→ℚ (product fs))
root-product K E [] [] = 1# , 0≤1 , trans (S.solve 0 (con (+ 1) :* con (+ 1) := con (+ 1)) refl)
                                         (trans (sym ι-1) (cong ι (sym (Q.+-identityʳ 1ℚ))))
  where
  open OrderedDomain K using (1#; _*_)
  open Lemmas K
  open Embedding E
  open S using (_:*_; con; _:=_)
  0≤1 = ≤-trans (square≥0 1#) (≤-reflexive (S.solve 0 (con (+ 1) :* con (+ 1) := con (+ 1)) refl))
root-product K E (f ∷ fs) ((rf , 0≤rf , sqf) ∷ rs) with root-product K E fs rs
... | R , 0≤R , sqR = rf * R , mul⁺ 0≤rf 0≤R ,
  trans (S.solve 2 (λ a b → (a :* b) :* (a :* b) := (a :* a) :* (b :* b)) refl rf R)
    (trans (cong₂ _*_ sqf sqR) (trans (sym (ι-* (ℕ→ℚ f) (ℕ→ℚ (product fs)))) (cong ι (sym (ℕ→ℚ-* f (product fs))))))
  where
  open OrderedDomain K using (_*_; mul⁺)
  open Lemmas K
  open Embedding E
  open S using (_:*_; _:=_)

-- The tower of a list qs of radicands (natural numbers) contains a nonnegative
-- square root of ∏ fs whenever every entry of fs occurs in qs.
roots-of : ∀ qs (G : Good (map ℕ→ℚ qs)) fs → All (_∈ qs) fs →
  Root (Level.K (tower (map ℕ→ℚ qs) G)) (Level.embedding (tower (map ℕ→ℚ qs) G)) (ℕ→ℚ (product fs))
roots-of qs G fs mem = root-product (Level.K (tower (map ℕ→ℚ qs) G)) (Level.embedding (tower (map ℕ→ℚ qs) G)) fs
  (All.map (λ h → roots (map ℕ→ℚ qs) G (∈-map⁺ ℕ→ℚ h)) mem)
