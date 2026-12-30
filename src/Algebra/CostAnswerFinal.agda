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

open import Arithmetic.PinTableSystem
open import Arithmetic.PinTableRows
open import Arithmetic.MaxPick using (pick)
open import Arithmetic.FarkasComplete using (Row)
open import Arithmetic.FarkasRobust using (SatRelax)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (_++_)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (just; nothing)
open import Data.Vec.Base as Vec using (Vec; lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Rational.Properties using (_≤?_; ≰⇒>; +-identityʳ; +-identityˡ; +-monoˡ-≤)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality.Core using () renaming (trans to etrans)
open import Algebra.CostActive using (pred<)

private
  tf : ∀ {a} {X : Set a} → true ≡ false → X
  tf ()

-- For every active entry, retain the cancellation law at its lower endpoint.
module Rows (T : Closed) {n : ℕ} (xs : Fin n → Carrier) (D : Diagram n)
            (d e : ℚ) (dd : d + d ≡ e) (pd : 0ℚ ≤ d)
            (E : ∀ i → Entry T (xs i) d) where
  open Closed T
  open Diagram D

  Un : Carrier → Set p
  Un x = ∀ r → C x r

  module _ {x : Carrier} where
    act : Entry T x d → Bool
    act (inj₁ _) = false
    act (inj₂ _) = true

    val : Entry T x d → ℚ
    val (inj₁ _) = 0ℚ
    val (inj₂ (s , _)) = s

    hi : Entry T x d → ℚ
    hi (inj₁ _) = 0ℚ
    hi (inj₂ (_ , u , _)) = u

    view : ∀ (z : Entry T x d) →
      (act z ≡ true × B x (val z) × P x × C x (hi z) × hi z ≤ val z + d) ⊎
      (act z ≡ false × Un x)
    view (inj₁ all) = inj₂ (refl , all)
    view (inj₂ (_ , _ , b , pin , cu , le)) = inj₁ (refl , b , pin , cu , le)

  σ : Support n
  σ = Vec.tabulate (λ i → act (E i))

  v : Vec ℚ n
  v = Vec.tabulate (λ i → val (E i))

  ls : ∀ i → lookup σ i ≡ act (E i)
  ls i = lookup∘tabulate (λ j → act (E j)) i

  lv : ∀ i → lookup v i ≡ val (E i)
  lv i = lookup∘tabulate (λ j → val (E j)) i

  -- A price below a relative bound yields A. Otherwise pass the
  -- numerical comparison to the continuation.
  compare : ∀ {x l u} → B x l → C x u → J (l ≤ u)
  compare {x} {l} {u} b f k with l ≤? u
  ... | yes le = k le
  ... | no fail = b u (≰⇒> fail) f

  clash : ∀ {x l} → B x l → Un x → A
  clash {x} {l} b all = b _ (pred< M rel l) (all _)

  weaken : ∀ r → r ≤ r + d
  weaken r = ≤-trans (≤-reflexive (esym (+-identityʳ r))) (+-mono-≤ (≤-refl {r}) pd)

  d≤e : d ≤ e
  d≤e = ≤-trans (weaken d) (≤-reflexive dd)

  lo : ∀ s l → l ≤ s + d → - s ≤ - l + e
  lo s l le = ≤-trans (≤-reflexive (beg l s))
    (≤-trans (+-mono-≤ le (≤-refl {(- s) + - l}))
      (≤-trans (≤-reflexive (end s d l)) (+-mono-≤ (≤-refl { - l }) d≤e)))
    where
      beg : ∀ l s → - s ≡ l + ((- s) + - l)
      beg = solve-∀
      end : ∀ s d l → (s + d) + ((- s) + - l) ≡ - l + d
      end = solve-∀

  raise : ∀ {r t} → r ≤ t → r ≤ t + e
  raise {r} {t} le = ≤-trans le (≤-trans (weaken t) (+-mono-≤ (≤-refl {t}) d≤e))

  Pass : List (Row n) → Set p
  Pass rs = J (All (SatRelax e v) rs)

  both : ∀ {as bs} → Pass as → Pass bs → Pass (as ++ bs)
  both p q k = p (λ a → q (λ b → k (++⁺ a b)))

  unit-row : xs i0 ≈ ε → B ε 0ℚ → ∀ b → b ≡ act (E i0) → Pass (fixed0 D b i0)
  unit-row eq lb b pb with view (E i0)
  ... | inj₂ (_ , un) = escape (clash lb (λ r → cong eq (un r)))
  ... | inj₁ (pa , low , pin , cu , le) rewrite etrans pb pa =
    λ k → compare low (cong (sym eq) unit) (λ l →
          compare lb (cong eq cu) (λ h →
          k (relax-up v e i0 0ℚ (lv i0) (raise l) All.∷
             relax-lo v e i0 0ℚ (lv i0) (lo _ 0ℚ (≤-trans h le)) All.∷ All.[])))

  low-row : B (xs iD) L → ∀ b → b ≡ act (E iD) → Pass (lowRow D b)
  low-row lb b pb with view (E iD)
  ... | inj₂ (_ , un) = escape (clash lb un)
  ... | inj₁ (pa , _ , _ , cu , le) rewrite etrans pb pa =
    λ k → compare lb cu (λ h → k (relax-lo v e iD (- L) (lv iD) (lo _ L (≤-trans h le)) All.∷ All.[]))

  high-row : ∀ {i u} → C (xs i) u → ∀ b → b ≡ act (E i) → Pass (highRow D b (i , u))
  high-row {i} {u} cu b pb with view (E i)
  ... | inj₂ (pa , _) rewrite etrans pb pa = return All.[]
  ... | inj₁ (pa , lb , _) rewrite etrans pb pa =
    λ k → compare lb cu (λ h → k (relax-up v e i u (lv i) (raise h) All.∷ All.[]))

  high-rows : ∀ hs → (∀ {i u} → (i , u) ∈ hs → C (xs i) u) → Pass (highRows D σ hs)
  high-rows [] ok = return All.[]
  high-rows ((i , u) ∷ hs) ok = both (high-row {i} {u} (ok (here refl)) _ (ls i))
    (high-rows hs (λ m → ok (there m)))

  private
    -- Cancellation of the right summand gives the lower price of the sum.
    sum-bound : ∀ {x y z a b} → z ≈ x ∙ y → B x a → P y → B y b → B z (a + b)
    sum-bound {x} {y} {z} {a} {b} eq bx py by r lt h =
      bx (r + - b) (<-≤-trans (+-monoˡ-< (- b) lt) (≤-reflexive (end a b)))
        (py b by {x} {r} (cong eq h))
      where
        end : ∀ a b → (a + b) + - b ≡ a
        end = solve-∀

    every-sum : ∀ {x y z t} → z ≈ x ∙ y → Un x → C y t → Un z
    every-sum {x} {y} {z} {t} eq all h r =
      cong (sym eq) (up (add (all (r + - t)) h) (≤-reflexive (end r t)))
      where
        end : ∀ r t → (r + - t) + t ≡ r
        end = solve-∀

    cost : ∀ i → C (xs i) (hi (E i))
    cost i with view (E i)
    ... | inj₂ (_ , all) = all _
    ... | inj₁ (_ , _ , _ , h , _) = h

    diff : ∀ a b → a ≤ b + e → a + - b ≤ 0ℚ + e
    diff a b h = ≤-trans (+-mono-≤ h (≤-refl { - b })) (≤-reflexive (end b e))
      where
        end : ∀ b e → b + e + - b ≡ 0ℚ + e
        end = solve-∀

    sum-err : ∀ {a b c u w} → c ≤ u + w → u ≤ a + d → w ≤ b + d → c ≤ (a + b) + e
    sum-err {a} {b} h l r = ≤-trans h (≤-trans (+-mono-≤ l r)
      (≤-trans (≤-reflexive (end a b d)) (+-mono-≤ (≤-refl {a + b}) (≤-reflexive dd))))
      where
        end : ∀ a b d → (a + d) + (b + d) ≡ (a + b) + (d + d)
        end = solve-∀

  sum-row : ∀ {i j k} si sj sk → si ≡ act (E i) → sj ≡ act (E j) → sk ≡ act (E k)
          → xs k ≈ xs i ∙ xs j → Pass (sumRow D si sj sk i j k)
  sum-row {i} {j} {k} si sj sk pi pj pk eq with view (E i) | view (E j) | view (E k)
  ... | inj₁ (ai , bi , _ , ci , li) | inj₁ (aj , bj , pin , cj , lj) | inj₁ (ak , bk , _ , ck , lk)
      rewrite etrans pi ai | etrans pj aj | etrans pk ak =
    λ f → compare (sum-bound eq bi pin bj) ck (λ l →
          compare bk (cong (sym eq) (add ci cj)) (λ r →
          f (relax-sum1 v e i j k 0ℚ (lv i) (lv j) (lv k)
             (diff _ _ (≤-trans l (≤-trans lk (+-mono-≤ (≤-refl {val (E k)}) d≤e)))) All.∷
             relax-sum2 v e i j k 0ℚ (lv i) (lv j) (lv k)
             (diff _ _ (sum-err {val (E i)} {val (E j)} r li lj)) All.∷ All.[])))
  ... | inj₁ (_ , bi , _) | inj₁ (_ , bj , pin , _) | inj₂ (_ , uk) =
    escape (clash (sum-bound eq bi pin bj) uk)
  ... | inj₁ (_ , _ , _ , ci , _) | inj₂ (_ , uj) | inj₁ (_ , bk , _) =
    escape (clash bk (every-sum (trans eq (comm _ _)) uj ci))
  ... | inj₁ (ai , _) | inj₂ (aj , _) | inj₂ (ak , _)
      rewrite etrans pi ai | etrans pj aj | etrans pk ak = return All.[]
  ... | inj₂ (_ , ui) | _ | inj₁ (_ , bk , _) = escape (clash bk (every-sum eq ui (cost j)))
  ... | inj₂ (ai , _) | _ | inj₂ (ak , _)
      rewrite etrans pi ai | etrans pk ak = return All.[]

  sum-rows : ∀ ss → (∀ {i j k} → (i , j , k) ∈ ss → xs k ≈ xs i ∙ xs j) → Pass (sumRows D σ ss)
  sum-rows [] ok = return All.[]
  sum-rows ((i , j , k) ∷ ss) ok =
    both (sum-row {i} {j} {k} _ _ _ (ls i) (ls j) (ls k) (ok (here refl)))
         (sum-rows ss (λ m → ok (there m)))

  -- As in CostPinTableRelax, choose by upper prices only on active targets.
  WinProp : (ρ : Rule n) → Win ρ → Set
  WinProp ρ nothing = ∀ l → act (E (Rule.yi ρ l)) ≡ false
  WinProp ρ (just j) = act (E (Rule.yi ρ j)) ≡ true
    × (∀ l → act (E (Rule.yi ρ l)) ≡ true
           → hi (E (Rule.yi ρ l)) + - Rule.ss ρ l ≤ hi (E (Rule.yi ρ j)) + - Rule.ss ρ j)

  fwin : ∀ ρ → Σ (Win ρ) (WinProp ρ)
  fwin ρ with pick (Rule.k ρ) (λ l → act (E (Rule.yi ρ l))) (λ l → hi (E (Rule.yi ρ l)) + - Rule.ss ρ l)
  ... | inj₁ (j , aj , w) = just j , aj , w
  ... | inj₂ none = nothing , none

  winsOf : ∀ rs → Wins rs
  winsOf [] = All.[]
  winsOf (ρ ∷ rs) = proj₁ (fwin ρ) All.∷ winsOf rs

  shift : ∀ u s t → u + - s ≤ t → u ≤ s + t
  shift u s t h = ≤-trans (≤-reflexive (end u s)) (≤-trans (+-mono-≤ h (≤-refl {s})) (≤-reflexive (end' s t)))
    where end : ∀ u s → u ≡ (u + - s) + s
          end = solve-∀
          end' : ∀ s t → t + s ≡ s + t
          end' = solve-∀

  -- s_x ≤ r + (u_j − s_j), s_x ≤ ... : final arithmetic of the rule row.
  finR : ∀ sx sy uj r ss d → sx ≤ r + (uj + - ss) → uj ≤ sy + d → sx + - sy ≤ (r + - ss) + d
  finR sx sy uj r ss d h1 h2 = ≤-trans (+-mono-≤ (≤-trans h1 (+-mono-≤ (≤-refl {r}) (+-mono-≤ h2 (≤-refl { - ss})))) (≤-refl { - sy })) (≤-reflexive (end sy d r ss))
    where end : ∀ sy d r ss → (r + ((sy + d) + - ss)) + - sy ≡ (r + - ss) + d
          end = solve-∀

  ValidRow : Rule n → Set (c ⊔ p)
  ValidRow ρ = Valid {Rule.k ρ} (xs (Rule.xi ρ)) (Rule.r ρ) (λ l → xs (Rule.yi ρ l)) (Rule.ss ρ)

  -- The extension was proved valid at every translator. Only ε is
  -- needed when reading out this final relation.
  apply-rule : ∀ ρ → ValidRow ρ → ∀ t →
    (∀ i → C (xs (Rule.yi ρ i)) (Rule.ss ρ i + t)) → C (xs (Rule.xi ρ)) (Rule.r ρ + t)
  apply-rule ρ h t prem = cong (identityʳ _) (h ε t (λ i → cong (sym (identityʳ _)) (prem i)))

  rule-row : ∀ ρ → ValidRow ρ → ∀ b → b ≡ act (E (Rule.xi ρ)) →
      ∀ sy → (∀ l → sy l ≡ act (E (Rule.yi ρ l))) → ∀ w → WinProp ρ w → Pass (ruleRow D ρ b w sy)
  rule-row ρ h b pb sy psy nothing wp with view (E (Rule.xi ρ))
  ... | inj₂ (pa , _) rewrite etrans pb pa = return All.[]
  ... | inj₁ (_ , lb , _) = escape (clash lb free)
    where
      prem : ∀ t i → C (xs (Rule.yi ρ i)) (Rule.ss ρ i + t)
      prem t i with view (E (Rule.yi ρ i))
      ... | inj₁ (p , _) = tf (etrans (esym p) (wp i))
      ... | inj₂ (_ , all) = all _
      free : Un (xs (Rule.xi ρ))
      free r = up (apply-rule ρ h (r + - Rule.r ρ) (prem _)) (≤-reflexive (end r (Rule.r ρ)))
        where
          end : ∀ r q → q + (r + - q) ≡ r
          end = solve-∀
  rule-row ρ h b pb sy psy (just j) (aj , wmax) with view (E (Rule.xi ρ))
  ... | inj₂ (pa , _) rewrite etrans pb pa = return All.[]
  ... | inj₁ (pa , lb , _) rewrite etrans pb pa with sy j in esy
  ...   | false = tf (etrans (esym aj) (etrans (esym (psy j)) esy))
  ...   | true with view (E (Rule.yi ρ j))
  ...     | inj₂ (pj , _) = tf (etrans (esym aj) pj)
  ...     | inj₁ (_ , _ , _ , _ , uj≤) =
    λ k → compare lb (apply-rule ρ h t prem) (λ le →
      k (relax-diff v e (Rule.xi ρ) (Rule.yi ρ j) (Rule.r ρ + - Rule.ss ρ j)
        (lv (Rule.xi ρ)) (lv (Rule.yi ρ j))
        (≤-trans (finR (val (E (Rule.xi ρ))) (val (E (Rule.yi ρ j))) (hi (E (Rule.yi ρ j)))
                 (Rule.r ρ) (Rule.ss ρ j) d le uj≤)
                 (+-mono-≤ (≤-refl {Rule.r ρ + - Rule.ss ρ j}) d≤e)) All.∷ All.[]))
    where
      t = hi (E (Rule.yi ρ j)) + - Rule.ss ρ j
      prem : ∀ i → C (xs (Rule.yi ρ i)) (Rule.ss ρ i + t)
      prem i with view (E (Rule.yi ρ i))
      ... | inj₂ (_ , all) = all _
      ... | inj₁ (pi , _ , _ , cu , _) =
        up cu (shift (hi (E (Rule.yi ρ i))) (Rule.ss ρ i) t (wmax i pi))

  rule-rows : ∀ rs → (∀ {ρ} → ρ ∈ rs → ValidRow ρ) → Pass (ruleRows D σ rs (winsOf rs))
  rule-rows [] ok = return All.[]
  rule-rows (ρ ∷ rs) ok =
    both (rule-row ρ (ok (here refl)) _ (ls (Rule.xi ρ)) (λ l → lookup σ (Rule.yi ρ l))
      (λ l → ls (Rule.yi ρ l)) (proj₁ (fwin ρ)) (proj₂ (fwin ρ)))
      (rule-rows rs (λ m → ok (there m)))

  relaxed : xs i0 ≈ ε → B ε 0ℚ → B (xs iD) L →
    (∀ {i u} → (i , u) ∈ highs → C (xs i) u) →
    (∀ {i j k} → (i , j , k) ∈ sums → xs k ≈ xs i ∙ xs j) →
    (∀ {ρ} → ρ ∈ rules → ValidRow ρ) → Pass (system D σ (winsOf rules))
  relaxed eq ub db high sums-ok rules-ok =
    both (unit-row eq ub _ (ls i0)) (both (low-row db _ (ls iD))
      (both (high-rows highs high) (both (sum-rows sums sums-ok) (rule-rows rules rules-ok))))
