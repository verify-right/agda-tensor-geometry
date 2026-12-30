{-# OPTIONS --safe --without-K #-}
-- Iterating the answer-valued pin extension.
--
-- CostAnswerSync uses a local answer: a cost of the new class a below s.
-- A relative bound converts every such cost into the fixed answer A.
-- Conversely, escape supplies any local answer. This allows successive
-- extensions to use different a and s without changing the final answer.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)
open import Level using (Level; _⊔_; suc)

module Algebra.CostAnswerFinal {c ℓ p} (M : CommutativeMonoid c ℓ) (A : Set p) where

open CommutativeMonoid M using (Carrier; _≈_; ε; _∙_; identityˡ; identityʳ; assoc; comm; ∙-cong; sym; trans)
  renaming (refl to ≈-refl)
open import Algebra.CostContinuation A using (J; escape; bind; return)
import Algebra.CostAnswerBound as Bound
import Algebra.CostAnswerSync as Sync
import Algebra.CostContinuationValid as V
import Algebra.CostContinuationUp as Up
import Algebra.CostContinuationRel as Rel
import Algebra.CostPSaturation as PS
open import Data.Rational.Base using (ℚ; _+_; -_; _<_; _≤_; 0ℚ; 1ℚ; ½; _*_; Positive; positive)
open import Data.Rational.Properties using (≤-reflexive; ≤-refl; ≤-trans; +-mono-≤; pos*pos⇒pos; +-monoˡ-<; +-inverseʳ; <-≤-trans)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl) renaming (sym to esym)

-- Two closure laws independent of the element to be pinned.
record Closed : Set (c ⊔ ℓ ⊔ suc p) where
  field
    rel : CostRelation M p
  open CostRelation rel public
  field
    join : ∀ {x r} → J (C x r) → C x r
    close : ∀ {x r} → (∀ δ .{{_ : Positive δ}} → C x (r + δ)) → C x r

  B : Carrier → ℚ → Set p
  B x s = ∀ r → r < s → C x r → A

  P : Carrier → Set (c ⊔ p)
  P y = ∀ s → B y s → ∀ {x r} → C (x ∙ y) r → C x (r + - s)

  abort : ∀ {x r} → A → C x r
  abort {x} {r} a = join {x} {r} (escape a)

  open V M rel A using (Valid) public

start : CostRelation M p → Closed
start R = record
  { rel = Rel.continuation M R A
  ; join = λ h δ k → h (λ p → p δ k)
  ; close = λ {x} {r} → Up.H-stable M R A {x} {r}
  }

module Extend (T : Closed) (a : Carrier) {s u : ℚ}
              (lb : Closed.B T a s) (cu : Closed.C T a u) where
  open Closed T
  private
    module B0 = Bound M rel a s
    module S = Sync M rel a s
    open S.W renaming (s to price)
    open PS M rel using (npow)
    open Up M rel B0.A using (C⇒H)

  -- Conversion in both directions. No equivalence of proof objects is needed.
  answer : B0.A → A
  answer (r , lt , h) = lb r lt h

  local-answer : A → B0.A
  local-answer h = s + - 1ℚ , pred< s , abort h
    where open import Algebra.CostActive M rel using (pred<)

  back : ∀ {x r} → B0.F x r → C x r
  back {x} {r} f = close {x} {r} (λ δ → join {x} {r + δ}
    (λ k → answer (f δ (λ q → local-answer (k q)))))

  private
    fcu : B0.F a u
    fcu = C⇒H cu

    up′ : ∀ {x r t} → S.F' x r → r ≤ t → S.F' x t
    up′ {x} {r} {t} h0 le δ k = h0 δ (λ w → k (S.wit (n w) (price w) (b w)
      (B0.F-up (h w) (+-mono-≤ (+-mono-≤ le (≤-refl {δ})) (≤-refl {_})))))

    cong′ : ∀ {x y r} → x ≈ y → S.F' x r → S.F' y r
    cong′ {x} {y} {r} eq h0 δ k = h0 δ (λ w → k (S.wit (n w) (price w) (b w)
      (B0.F-cong {x ∙ npow (n w) a} {y ∙ npow (n w) a} {(r + δ) + S.nq (n w) * price w} (∙-cong eq ≈-refl) (h w))))

    close′ : ∀ {x r} → (∀ δ .{{_ : Positive δ}} → S.F' x (r + δ)) → S.F' x r
    close′ {x} {r} hs δ k =
      hs (½ * δ) {{pos*pos⇒pos ½ δ}} (½ * δ) {{pos*pos⇒pos ½ δ}} (λ w →
        k (S.wit (n w) (price w) (b w) (B0.F-up (h w)
          (+-mono-≤ (≤-reflexive (halves r δ)) (≤-refl {_})))))
      where
        halves : ∀ r d → (r + ½ * d) + ½ * d ≡ r + d
        halves = solve-∀

  include-cost : ∀ {x r} → C x r → S.F' x r
  include-cost {x} {r} c0 = S.F⇒F' {x} {r} {s} B0.below (C⇒H c0)

  extended : Closed
  extended = record
    { rel = record
      { C = S.F'
      ; cong = λ {x} {y} {r} → cong′ {x} {y} {r}
      ; up = λ {x} {r} {t} → up′ {x} {r} {t}
      ; unit = include-cost {ε} {0ℚ} unit
      ; add = λ {x} {y} {r} {t} → S.F'-add {x} {y} {r} {t}
      ; root = λ {x} {r} k → S.F'-root {x} {r} {s} {u} k B0.below fcu }
    ; join = λ h δ k → local-answer (h (λ q → answer (q δ k)))
    ; close = λ {x} {r} → close′ {x} {r}
    }

  private module T′ = Closed extended

  extend-valid : ∀ {k x r ys ss} → Valid {k} x r ys ss → T′.Valid {k} x r ys ss
  extend-valid {k} {x} {r} {ys} {ss} v =
    S.rule-sync {k} {x} {r} {ys} {ss} v {s} {u} B0.below fcu

  -- Saturating with the local answer changes no original price. Hence
  -- an old pin cancels the y factor inside each individual witness.
  keep-pin : ∀ {y} → P y → T′.P y
  keep-pin {y} py t bt {x} {r} hx δ k = hx δ (λ w → k (step w))
    where
      lower : B y t
      lower q lt hy = bt q lt (include-cost {y} {q} hy)

      step : S.W (x ∙ y) (r + δ) → S.W x ((r + - t) + δ)
      step w = S.wit (n w) (price w) (b w)
        (C⇒H (up (py t lower {x ∙ z} {q}
          (cong {(x ∙ y) ∙ z} {(x ∙ z) ∙ y} {q} swap
            (back {(x ∙ y) ∙ z} {q} (h w)))) (≤-reflexive (shift r δ t v))))
        where
          z = npow (n w) a
          v = S.nq (n w) * price w
          q = (r + δ) + v
          swap : (x ∙ y) ∙ z ≈ (x ∙ z) ∙ y
          swap = trans (assoc x y z) (trans (∙-cong ≈-refl (comm y z)) (sym (assoc x z y)))
          shift : ∀ r δ t v → ((r + δ) + v) + - t ≡ ((r + - t) + δ) + v
          shift = solve-∀

  new-pin : T′.P a
  new-pin t bt {x} {r} = S.cancel {t} {x} {r}
    (λ q lt f → local-answer (bt q lt (S.F⇒F' {a} {q} {s} B0.below f)))

  new-bound : T′.B a s
  new-bound r lt f = answer (S.B-persist {s} B0.below r lt f)

  -- A negative unit price would lower the exhibited price u of a below s.
  unit-bound : T′.B ε 0ℚ
  unit-bound r lt f = finish (E.unit-B {u}
    (U.C⇒H {a} {u} (include-cost {a} {u} cu)) r lt (U.C⇒H {ε} {r} f))
    where
      module E = Bound M T′.rel a s
      module U = Up M T′.rel E.A
      finish : E.A → A
      finish (q , low , g) = new-bound q low g

  -- Cancel the old pin at the unit, then test the resulting negative price.
  keep-bound : ∀ {y t} → P y → B y t → T′.B y t
  keep-bound {y} {t} py bt r lt hy = answer (hy δ {{positive pos}} step)
    where
      δ = ½ * (t + - r)

      pos : 0ℚ < δ
      pos = positive⁻¹ δ {{pos*pos⇒pos ½ (t + - r) {{positive
        (≤-<-trans (≤-reflexive (esym (+-inverseʳ r))) (+-monoˡ-< (- r) lt))}}}}
        where open import Data.Rational.Properties using (positive⁻¹; ≤-<-trans)

      step : S.W y (r + δ) → B0.A
      step w = local-answer (unit-bound ((r + δ) + - t) neg
        (λ d k → k (S.wit (n w) (price w) (b w) (C⇒H
          (cong {z} {ε ∙ z} {(((r + δ) + - t) + d) + v} (sym (identityˡ z))
            (up cancelled (le d)))))))
        where
          z = npow (n w) a
          v = S.nq (n w) * price w
          q = (r + δ) + v

          cancelled : C z (q + - t)
          cancelled = py t bt {z} {q} (cong {y ∙ z} {z ∙ y} {q} (comm y z) (back {y ∙ z} {q} (h w)))

          neg : (r + δ) + - t < 0ℚ
          neg = ≤-<-trans (≤-reflexive (esym (+-identityʳ _))) (<-≤-trans (+-monoʳ-< ((r + δ) + - t) pos) (≤-reflexive (e r t)))
            where
              open import Data.Rational.Properties using (+-identityʳ; ≤-<-trans; +-monoʳ-<)
              e : ∀ r t → ((r + ½ * (t + - r)) + - t) + ½ * (t + - r) ≡ 0ℚ
              e = solve-∀

          le : ∀ d .{{_ : Positive d}} → q + - t ≤ (((r + δ) + - t) + d) + v
          le d = ≤-trans (≤-reflexive (e (r + δ) t v))
            (+-mono-≤ (+-mono-≤ (≤-refl {(r + δ) + - t}) (nonNegative⁻¹ d {{pos⇒nonNeg d}})) (≤-refl {v}))
            where
              open import Data.Rational.Properties using (nonNegative⁻¹; pos⇒nonNeg)
              e : ∀ a t v → ((a + v) + - t) ≡ ((a + - t) + 0ℚ) + v
              e = solve-∀

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational.Properties using (<⇒≤)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; tabulate)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-tabulate⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
import Algebra.CostAnswerBisect as Bisect

module _ (T : Closed) where
  open Closed T

  Ready : Carrier → Set (c ⊔ p)
  Ready x = (∀ r → C x r) ⊎ Σ ℚ (λ s → B x s × P x)

  split : ∀ a → J ((∀ r → C a r) ⊎ Σ ℚ (B a))
  split a k = k (inj₁ (λ r → join {a} {r} (λ reject →
    k (inj₂ (r , (λ u lt h → reject (up h (<⇒≤ lt))))))))

  -- Each active coordinate carries its pin and a bracket, all in T.
  Entry : Carrier → ℚ → Set (c ⊔ p)
  Entry x d = (∀ r → C x r) ⊎
    Σ ℚ (λ s → Σ ℚ (λ u → B x s × P x × C x u × u ≤ s + d))

  bracket : ∀ x → Ready x → Σ ℚ (C x) → ∀ d .{{_ : Positive d}} → J (Entry x d)
  bracket x (inj₁ un) c0 d = return (inj₁ un)
  bracket x (inj₂ (s , b , pin)) (u , cu) d k =
    E.answer (Q.bisect {a = x} {s} {u} {d} B0.below (U.C⇒H cu) step)
    where
      module E = Extend T x {s} {u} b cu
      module Q = Bisect M rel x s
      module B0 = Bound M rel x s
      module U = Up M rel B0.A
      open Q.Tight renaming (s to low; u to high; b to bound)
      step : Q.Tight x d → B0.A
      step t = E.local-answer (k (inj₂ (low t , high t ,
        (λ q lt h → E.answer (bound t q lt (U.C⇒H h))) , pin ,
        E.back {x} {high t} (hu t) , within t)))

-- All extensions retain prices, translated rules and already prepared entries.
record Extends (T U : Closed) : Set (c ⊔ p) where
  private module T = Closed T
  private module U = Closed U
  field
    incl : ∀ {x r} → T.C x r → U.C x r
    rules : ∀ {k x r ys ss} → T.Valid {k} x r ys ss → U.Valid {k} x r ys ss
    bound : ∀ {y t} → T.P y → T.B y t → U.B y t
    pin : ∀ {y} → T.P y → U.P y

  retain : ∀ {x} → Ready T x → Ready U x
  retain (inj₁ all) = inj₁ (λ r → incl (all r))
  retain (inj₂ (s , b , py)) = inj₂ (s , bound py b , pin py)

identity : ∀ T → Extends T T
identity T = record { incl = λ x → x ; rules = λ v → v ; bound = λ _ b → b ; pin = λ p → p }

chain : ∀ {T U Z} → Extends T U → Extends U Z → Extends T Z
chain e f = record
  { incl = λ h → incl f (incl e h)
  ; rules = λ {k} {x} {r} {ys} {ss} v →
      rules f {k} {x} {r} {ys} {ss} (rules e {k} {x} {r} {ys} {ss} v)
  ; bound = λ py b → bound f (pin e py) (bound e py b)
  ; pin = λ py → pin f (pin e py)
  }
  where open Extends

one-step : ∀ T a {s u} (b : Closed.B T a s) (h : Closed.C T a u) →
  Extends T (Extend.extended T a {s} {u} b h)
one-step T a {s} {u} b h = record
  { incl = λ {x} {r} → E.include-cost {x} {r}
  ; rules = λ {k} {x} {r} {ys} {ss} → E.extend-valid {k} {x} {r} {ys} {ss}
  ; bound = λ {y} {t} → E.keep-bound {y} {t}
  ; pin = λ {y} → E.keep-pin {y}
  }
  where module E = Extend T a {s} {u} b h

-- Recurse on the tail first. The current head price is available by inclusion.
prepare : ∀ T (xs : List Carrier) → (∀ {x} → x ∈ xs → Σ ℚ (Closed.C T x)) →
  J (Σ Closed (λ U → Extends T U × (∀ {x} → x ∈ xs → Ready U x)))
prepare T [] costs = return (T , identity T , λ ())
prepare T (x ∷ xs) costs k = prepare T xs (λ m → costs (there m)) go
  where
    go : Σ Closed (λ U → Extends T U × (∀ {x} → x ∈ xs → Ready U x)) → A
    go (U , e , done) = split U x pick
      where
        open Closed U
        u = proj₁ (costs (here refl))
        cu : C x u
        cu = Extends.incl e (proj₂ (costs (here refl)))

        pick : (∀ r → C x r) ⊎ Σ ℚ (B x) → A
        pick (inj₁ un) = k (U , e , λ { (here refl) → inj₁ un ; (there m) → done m })
        pick (inj₂ (s , b)) = k (E.extended , chain e f ,
          λ { (here refl) → inj₂ (s , E.new-bound , E.new-pin)
            ; (there m) → Extends.retain f (done m) })
          where
            module E = Extend U x {s} {u} b cu
            f = one-step U x {s} {u} b cu
