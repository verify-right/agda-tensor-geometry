{-# OPTIONS --safe --without-K #-}
-- The lift along a tower is injective and reflects the order.
--
-- Let f : K → M be an injective monotone ring homomorphism of ordered domains
-- and t ≥ 0 with t² = f p, where p is not a square in K (Arithmetic.RadicalLift.Step).
-- If f a + f b·t = f c + f e·t, put x = f(a−c), y = f(b−e). Then x + y t = 0, so
--   x² = (x + y t)(x − y t) + y² t² = y² t² = f(p (b−e)²),
-- hence (a−c)² = p (b−e)² by injectivity of f, and a = c, b = e since p is not
-- a square. The base map ι : ℚ → K is injective. By induction `tower-hom` is
-- injective for every tower.
--
-- An injective monotone map between totally ordered sets reflects the order:
-- if f x ≤ f y and y ≤ x, then f x = f y, so x = y.
module Arithmetic.RadicalLiftInjective where

open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Arithmetic.RadicalLift using (OHom; module Step; Roots; tower-hom)
open import Arithmetic.RadicalTowerOrder using (Level; Pos; Indep; Good; tower)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ) renaming (_+_ to _+ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

Injective : ∀ (K M : OrderedDomain) → (OrderedDomain.Carrier K → OrderedDomain.Carrier M) → Set
Injective K M f = ∀ x y → f x ≡ f y → x ≡ y

-- Injective monotone maps of ordered domains reflect ≤.
reflects : ∀ (K M : OrderedDomain) (H : OHom K M) → Injective K M (OHom.f H) →
  ∀ {x y} → OrderedDomain._≤_ M (OHom.f H x) (OHom.f H y) → OrderedDomain._≤_ K x y
reflects K M H inj {x} {y} h with Lemmas.≤-total K x y
... | inj₁ x≤y = x≤y
... | inj₂ y≤x = Lemmas.≤-reflexive K (sym (inj y x (Lemmas.≤-antisym M (OHom.f-≤ H y≤x) h)))

-- ι is injective.
ι-injective : ∀ (K : OrderedDomain) (E : Embedding K) → ∀ x y → Embedding.ι E x ≡ Embedding.ι E y → x ≡ y
ι-injective K E x y h = trans (lem x y) (trans (cong (_+ℚ y) d≡0) (Q.+-identityˡ y))
  where
  open OrderedDomain K using (_+_; 0#)
  open Embedding E
  d = x +ℚ ℚ.- y
  lem : ∀ x y → x ≡ (x +ℚ ℚ.- y) +ℚ y
  lem = solve-∀
  ιd : ι d ≡ 0#
  ιd = trans (ι-+ x (ℚ.- y)) (trans (cong (_+ ι (ℚ.- y)) h)
         (trans (sym (ι-+ y (ℚ.- y))) (trans (cong ι (Q.+-inverseʳ y)) ι-0)))
  d≡0 : d ≡ 0ℚ
  d≡0 = ι-inj0 ιd

module InjStep (K M : OrderedDomain) (H : OHom K M) (p : OrderedDomain.Carrier K)
  (0<p : Lemmas._<_ K (OrderedDomain.0# K) p)
  (irr : ∀ a b → OrderedDomain._*_ K a a ≡ OrderedDomain._*_ K p (OrderedDomain._*_ K b b) →
         a ≡ OrderedDomain.0# K × b ≡ OrderedDomain.0# K)
  (t : OrderedDomain.Carrier M) (0≤t : OrderedDomain._≤_ M (OrderedDomain.0# M) t)
  (tt : OrderedDomain._*_ M t t ≡ OHom.f H p)
  (injK : Injective K M (OHom.f H)) where
  private
    module KO = OrderedDomain K
    module SK = Lemmas.S K
    module SM = Lemmas.S M
  open OrderedDomain M
  open Lemmas M
  open OHom H
  module ST = Step K M H p 0<p irr t 0≤t tt

  ext-injective : Injective ST.Ex.extension M ST.ext
  ext-injective (a , b) (c , e) eq = cong₂ _,_ a≡c b≡e
    where
    da = a KO.+ KO.-_ c
    db = b KO.+ KO.-_ e
    ea : a ≡ da KO.+ c
    ea = SK.solve 2 (λ a c → a SK.:= ((a SK.:+ SK.:-_ c) SK.:+ c)) refl a c
    eb : b ≡ db KO.+ e
    eb = SK.solve 2 (λ a c → a SK.:= ((a SK.:+ SK.:-_ c) SK.:+ c)) refl b e
    x = f da
    y = f db
    fa : f a ≡ x + f c
    fa = trans (cong f ea) (f-+ da c)
    fb : f b ≡ y + f e
    fb = trans (cong f eb) (f-+ db e)
    h1 : (x + f c) + (y + f e) * t ≡ f c + f e * t
    h1 = trans (sym (cong₂ (λ u v → u + v * t) fa fb)) eq
    lin : x + y * t ≡ 0#
    lin = trans (SM.solve 5 (λ x y c e t → (x SM.:+ y SM.:* t) SM.:=
            (((x SM.:+ c) SM.:+ (y SM.:+ e) SM.:* t) SM.:+ SM.:-_ (c SM.:+ e SM.:* t))) refl x y (f c) (f e) t)
          (trans (cong (λ z → z + - (f c + f e * t)) h1) (+-inverseʳ (f c + f e * t)))
    sq : f (da KO.* da) ≡ f (p KO.* (db KO.* db))
    sq = trans (f-* da da) (trans (sq-lem) (sym (trans (f-* p (db KO.* db)) (cong (f p *_) (f-* db db)))))
      where
      s = y * t
      step : x * x ≡ (x + s) * (x + - s) + s * s
      step = SM.solve 2 (λ x s → (x SM.:* x) SM.:= (((x SM.:+ s) SM.:* (x SM.:+ SM.:-_ s)) SM.:+ (s SM.:* s))) refl x s
      sq-lem : x * x ≡ f p * (y * y)
      sq-lem = trans step (trans (cong (λ z → z * (x + - s) + s * s) lin)
        (trans (cong (_+ s * s) (*-zeroˡ (x + - s)))
          (trans (+-identityˡ (s * s))
            (trans (SM.solve 2 (λ y t → ((y SM.:* t) SM.:* (y SM.:* t)) SM.:= ((t SM.:* t) SM.:* (y SM.:* y))) refl y t)
              (cong (_* (y * y)) tt)))))
    z : da ≡ KO.0# × db ≡ KO.0#
    z = irr da db (injK _ _ sq)
    a≡c : a ≡ c
    a≡c = trans ea (trans (cong (KO._+ c) (proj₁ z)) (Lemmas.+-identityˡ K c))
    b≡e : b ≡ e
    b≡e = trans eb (trans (cong (KO._+ e) (proj₂ z)) (Lemmas.+-identityˡ K e))

-- tower-hom is injective.
tower-hom-injective : ∀ ps (G : Good ps) (M : OrderedDomain) (E : Embedding M) (rs : Roots M E ps) →
  Injective (Level.K (tower ps G)) M (OHom.f (proj₁ (tower-hom ps G M E rs)))
tower-hom-injective [] _ M E _ = ι-injective M E
tower-hom-injective (p ∷ ps) (G , pos , Ip) M E ((t , 0≤t , tt) , rs)
  with tower-hom ps G M E rs | tower-hom-injective ps G M E rs
... | H , comm | inj = InjStep.ext-injective K′ M H q 0<q (irr p Ip) t 0≤t (trans tt (sym (comm p))) inj
  where
  open Level (tower ps G)
  K′ = K
  open Embedding embedding
  q = ι p
  open Lemmas K using (_<_; ≤-trans; ≤-reflexive)
  open OrderedDomain K using (0#)
  0<q : 0# < q
  0<q = ≤-trans (≤-reflexive (sym ι-0)) (ι-≤ (proj₁ pos)) , λ e → proj₂ pos (sym (ι-inj0 (sym e)))
