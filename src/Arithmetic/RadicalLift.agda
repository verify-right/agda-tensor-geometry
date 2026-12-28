{-# OPTIONS --safe --without-K #-}
-- Lifting an ordered ring homomorphism along K ↦ K[√p].
--
-- Given a monotone ring homomorphism f : K → M of ordered domains and
-- t ∈ M with t ≥ 0 and t² = f p, the map
--
--   a + b√p  ↦  f a + f b · t
--
-- is a monotone ring homomorphism K[√p] → M extending f. Monotonicity is the
-- sign analysis of Arithmetic.RadicalOrderOver: for T1 (0 ≤ a, p b² ≤ a²) and
-- T2 (0 ≤ b, a² ≤ p b²) it reduces to the inequality
--   0 ≤ u, v² ≤ u²  ⟹  0 ≤ u + v,
-- which is `sqrt-monotone` in M.
--
-- Iterating along ℚ[√p₁]…[√pₖ] (`tower-hom`) gives, for a list of radicands
-- with nonnegative roots in M, a monotone homomorphism commuting with ι from
-- the tower into M. In particular K(ps) embeds into any tower K(qs) that
-- contains the roots of the elements of ps, so lengths computed in different
-- finite towers can be compared in one (Arithmetic.FiniteLengthTower).
module Arithmetic.RadicalLift where

open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainEmbedding using (Embedding)
open import Arithmetic.RadicalOrderOver using (module Order)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

-- A monotone ring homomorphism of ordered domains.
record OHom (K M : OrderedDomain) : Set where
  private
    module K = OrderedDomain K
    module M = OrderedDomain M
  field
    f   : K.Carrier → M.Carrier
    f-0 : f K.0# ≡ M.0#
    f-1 : f K.1# ≡ M.1#
    f-+ : ∀ x y → f (x K.+ y) ≡ f x M.+ f y
    f-* : ∀ x y → f (x K.* y) ≡ f x M.* f y
    f-≤ : ∀ {x y} → x K.≤ y → f x M.≤ f y

module Step (K M : OrderedDomain) (H : OHom K M) (p : OrderedDomain.Carrier K)
  (0<p : Lemmas._<_ K (OrderedDomain.0# K) p)
  (irr : ∀ a b → OrderedDomain._*_ K a a ≡ OrderedDomain._*_ K p (OrderedDomain._*_ K b b) →
         a ≡ OrderedDomain.0# K × b ≡ OrderedDomain.0# K)
  (t : OrderedDomain.Carrier M) (0≤t : OrderedDomain._≤_ M (OrderedDomain.0# M) t)
  (tt : OrderedDomain._*_ M t t ≡ OHom.f H p) where
  private
    module K = OrderedDomain K
    module LK = Lemmas K
  open OrderedDomain M
  open Lemmas M
  open OHom H
  open S using (solve; _:+_; _:*_; :-_; _:=_)
  module X = Order K
  module Ex = X.Ext p 0<p irr
  open Ex using (R; _⊗_; _⊕_; ⊖_; emb; zeroR; _≤R_)

  ext : R → Carrier
  ext (a , b) = f a + f b * t

  private
    f-neg : ∀ a → f (K.-_ a) ≡ - f a
    f-neg a = trans (solve 2 (λ u v → v := ((:- u) :+ (u :+ v))) refl (f a) (f (K.-_ a)))
      (trans (cong (λ s → - f a + s) (trans (sym (f-+ a (K.-_ a))) (trans (cong f (LK.+-inverseʳ a)) f-0)))
             (+-identityʳ (- f a)))
    -- the sign analysis
    dom : ∀ {u v} → 0# ≤ u → v * v ≤ u * u → 0# ≤ u + v
    dom {u} {v} 0≤u h with ≤-total v 0#
    ... | inj₂ 0≤v = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono-≤ 0≤u 0≤v)
    ... | inj₁ v≤0 = ≤-trans (sub-nonneg (sqrt-monotone (neg-nonneg v≤0) 0≤u
                        (≤-trans (≤-reflexive (sq-neg v)) h)))
                       (≤-reflexive (solve 2 (λ u v → (u :+ (:- (:- v))) := (u :+ v)) refl u v))

    sq-t : ∀ b → (f b * t) * (f b * t) ≡ f p * (f b * f b)
    sq-t b = trans (solve 2 (λ x s → ((x :* s) :* (x :* s)) := ((s :* s) :* (x :* x))) refl (f b) t)
                   (cong (_* (f b * f b)) tt)

    ext-nn : ∀ {z} → Ex.NN z → 0# ≤ ext z
    ext-nn {a , b} (inj₁ (0≤a , h)) = dom (≤-trans (≤-reflexive (sym f-0)) (f-≤ 0≤a))
      (≤-trans (≤-reflexive (sq-t b))
        (≤-trans (≤-reflexive (sym (trans (f-* p (b K.* b)) (cong (f p *_) (f-* b b)))))
          (≤-trans (f-≤ h) (≤-reflexive (f-* a a)))))
    ext-nn {a , b} (inj₂ (0≤b , h)) = subst (0# ≤_) (+-comm (f b * t) (f a))
      (dom (mul⁺ (≤-trans (≤-reflexive (sym f-0)) (f-≤ 0≤b)) 0≤t)
        (≤-trans (≤-trans (≤-reflexive (sym (f-* a a))) (f-≤ h))
          (≤-reflexive (trans (f-* p (b K.* b)) (trans (cong (f p *_) (f-* b b)) (sym (sq-t b)))))))
    ext-⊖ : ∀ z → ext (⊖ z) ≡ - ext z
    ext-⊖ (a , b) = trans (cong₂ (λ u v → u + v * t) (f-neg a) (f-neg b))
      (solve 3 (λ x y s → ((:- x) :+ ((:- y) :* s)) := (:- (x :+ (y :* s)))) refl (f a) (f b) t)

  ext-+ : ∀ x y → ext (x ⊕ y) ≡ ext x + ext y
  ext-+ (a , b) (c , e) = trans (cong₂ (λ u v → u + v * t) (f-+ a c) (f-+ b e))
    (solve 5 (λ a b c e s → (((a :+ c) :+ ((b :+ e) :* s))) := ((a :+ (b :* s)) :+ (c :+ (e :* s)))) refl (f a) (f b) (f c) (f e) t)

  ext-* : ∀ x y → ext (x ⊗ y) ≡ ext x * ext y
  ext-* (a , b) (c , e) = trans
    (cong₂ (λ u v → u + v * t)
      (trans (f-+ (a K.* c) (p K.* (b K.* e))) (cong₂ _+_ (f-* a c) (trans (f-* p (b K.* e)) (cong (f p *_) (f-* b e)))))
      (trans (f-+ (a K.* e) (b K.* c)) (cong₂ _+_ (f-* a e) (f-* b c))))
    (subst (λ P → (f a * f c + P * (f b * f e)) + (f a * f e + f b * f c) * t ≡ (f a + f b * t) * (f c + f e * t))
      tt
      (solve 5 (λ a b c e s → ((((a :* c) :+ ((s :* s) :* (b :* e))) :+ (((a :* e) :+ (b :* c)) :* s)) := ((a :+ (b :* s)) :* (c :+ (e :* s))))) refl (f a) (f b) (f c) (f e) t))

  ext-≤ : ∀ {x y} → x ≤R y → ext x ≤ ext y
  ext-≤ {x} {y} h = nonneg-sub (subst (0# ≤_) (trans (ext-+ y (⊖ x)) (cong (ext y +_) (ext-⊖ x))) (ext-nn h))

  ext-emb : ∀ a → ext (emb a) ≡ f a
  ext-emb a = trans (cong (λ s → f a + s * t) f-0) (trans (cong (f a +_) (*-zeroˡ t)) (+-identityʳ (f a)))

  extHom : OHom Ex.extension M
  extHom = record
    { f = ext
    ; f-0 = trans (cong₂ (λ u v → u + v * t) f-0 f-0) (trans (cong (0# +_) (*-zeroˡ t)) (+-identityˡ 0#))
    ; f-1 = trans (cong₂ (λ u v → u + v * t) f-1 f-0) (trans (cong (1# +_) (*-zeroˡ t)) (+-identityʳ 1#))
    ; f-+ = ext-+ ; f-* = ext-* ; f-≤ = λ {x} {y} → ext-≤ {x} {y} }

------------------------------------------------------------------------
-- Lifting along a tower

open import Arithmetic.NoInfinitesimals using (NoInfinitesimals; half; half+half; half-pos)
open import Arithmetic.OrderedDomainEmbedding using (additiveGroup)
open import Arithmetic.RadicalTowerOrder using (Level; Pos; Indep; Good; base; next; tower)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; Σ-syntax)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ) renaming (_*_ to _*ℚ_; _+_ to _+ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_)
import Data.Rational.Properties as Q
open import Data.Unit.Base using (⊤)
open import Data.Empty using (⊥; ⊥-elim)

-- A nonnegative square root of ι p in M for every p ∈ ps.
Roots : (M : OrderedDomain) → Embedding M → List ℚ → Set
Roots M E []       = ⊤
Roots M E (p ∷ ps) = (Σ[ r ∈ OrderedDomain.Carrier M ]
  (OrderedDomain._≤_ M (OrderedDomain.0# M) r × OrderedDomain._*_ M r r ≡ Embedding.ι E p)) × Roots M E ps

-- One extension step, stated for an arbitrary level L.
tower-step : ∀ {ps} (L : Level ps) p (pos : Pos p) (Ip : Indep ps p) (M : OrderedDomain) (E : Embedding M) →
  (Σ[ H ∈ OHom (Level.K L) M ] (∀ q → OHom.f H (Embedding.ι (Level.embedding L) q) ≡ Embedding.ι E q)) →
  (Σ[ r ∈ OrderedDomain.Carrier M ] (OrderedDomain._≤_ M (OrderedDomain.0# M) r × OrderedDomain._*_ M r r ≡ Embedding.ι E p)) →
  Σ[ H ∈ OHom (Level.K (next L p pos Ip)) M ]
    (∀ q → OHom.f H (Embedding.ι (Level.embedding (next L p pos Ip)) q) ≡ Embedding.ι E q)
tower-step {ps} L p (pos) Ip M E (H , comm) (t , 0≤t , tt) =
  Step.extHom K M H q 0<q (irr p Ip) t 0≤t (trans tt (sym (comm p)))
  , (λ x → trans (Step.ext-emb K M H q 0<q (irr p Ip) t 0≤t (trans tt (sym (comm p))) (ι x)) (comm x))
  where
  open Level L
  open Embedding embedding
  q = ι p
  open Lemmas K using (_<_; ≤-trans; ≤-reflexive)
  open OrderedDomain K using (0#)
  0<q : 0# < q
  0<q = ≤-trans (≤-reflexive (sym ι-0)) (ι-≤ (proj₁ pos)) , λ e → proj₂ pos (sym (ι-inj0 (sym e)))

-- The tower for ps maps monotonically into any M with roots of ps,
-- compatibly with ι.
tower-hom : ∀ ps (G : Good ps) (M : OrderedDomain) (E : Embedding M) → Roots M E ps →
  Σ[ H ∈ OHom (Level.K (tower ps G)) M ]
    (∀ q → OHom.f H (Embedding.ι (Level.embedding (tower ps G)) q) ≡ Embedding.ι E q)
tower-hom [] _ M E _ = record
  { f = ι ; f-0 = ι-0 ; f-1 = ι-1 ; f-+ = ι-+ ; f-* = ι-* ; f-≤ = ι-≤ } , (λ q → refl)
  where open Embedding E
tower-hom (p ∷ ps) (G , pos , Ip) M E (r , rs) = tower-step (tower ps G) p pos Ip M E (tower-hom ps G M E rs) r

------------------------------------------------------------------------
-- Comparing towers: NoInfinitesimals transfers along a monotone homomorphism

-- If K satisfies NoInfinitesimals and f : K → M is monotone with f ∘ ι_K = ι_M,
-- then f x ≤ ι_M q for all q > 0 implies x ≤ 0. Only monotonicity of f is
-- used: if ι_K q ≤ x, then ι_M q ≤ f x ≤ ι_M (q/2), which is impossible.
module Transfer (K M : OrderedDomain) (EK : Embedding K) (EM : Embedding M) (H : OHom K M)
  (comm : ∀ q → OHom.f H (Embedding.ι EK q) ≡ Embedding.ι EM q)
  (NI : NoInfinitesimals (additiveGroup K) (Embedding.ι EK)) where
  open OrderedDomain M
  open Lemmas M
  open Embedding EM
  open OHom H
  open S using (solve; _:+_; _:*_; :-_; _:=_)
  private module KL = Lemmas K
  private module EK′ = Embedding EK

  private
    not-≤ : ∀ q → 0ℚ <ℚ q → ι q ≤ ι (half q) → ⊥
    not-≤ q 0<q h = Q.<-irrefl (sym z) (half-pos q 0<q)
      where
      y = ι (half q)
      y+y : ι q ≡ y + y
      y+y = trans (cong ι (sym (half+half q))) (ι-+ (half q) (half q))
      y≤0 : y ≤ 0#
      y≤0 = ≤-trans (≤-reflexive (solve 1 (λ y → y := ((y :+ y) :+ (:- y))) refl y))
              (≤-trans (+-monoˡ-≤ (- y) (≤-trans (≤-reflexive (sym y+y)) h))
                (≤-reflexive (+-inverseʳ y)))
      z : half q ≡ 0ℚ
      z = ι-inj0 (≤-antisym y≤0 (≤-trans (≤-reflexive (sym ι-0)) (ι-≤ (Q.<⇒≤ (half-pos q 0<q)))))

  hom-noinf : ∀ x → (∀ q → 0ℚ <ℚ q → f x ≤ ι q) → OrderedDomain._≤_ K x (OrderedDomain.0# K)
  hom-noinf x h = NI x (λ q 0<q → go q 0<q (KL.≤-total x (EK′.ι q)))
    where
    go : ∀ q → 0ℚ <ℚ q → OrderedDomain._≤_ K x (EK′.ι q) ⊎ OrderedDomain._≤_ K (EK′.ι q) x →
         OrderedDomain._≤_ K x (EK′.ι q)
    go q 0<q (inj₁ x≤) = x≤
    go q 0<q (inj₂ ιq≤x) = ⊥-elim (not-≤ q 0<q
      (≤-trans (≤-reflexive (sym (comm q))) (≤-trans (f-≤ ιq≤x) (h (half q) (half-pos q 0<q)))))
