{-# OPTIONS --safe --without-K #-}
-- Sums of sector weights over lists of consecutive ray pairs.
--
-- For a list L of rays, `adj L` (Arithmetic.CroftonSectors) is the list of
-- consecutive pairs. With φV (Arithmetic.CroftonRay) total on vectors,
--
--   wt d A B        = φV d A ⊟ φV d B                    weight of the sector (A,B) for the gap d
--   sumAdj d ps     = Σ wt d A B over (A,B) ∈ ps
--
-- Theorem `sumAdj-telescope`. sumAdj d (adj (x ∷ xs)) ≈ φV d x ⊟ φV d (lastV x xs).
-- This is `Arithmetic.CroftonPrice.chain-telescope` on vectors, with no
-- nonzero side conditions.
--
-- The Crofton integrand is |⟨u,e⟩|. On a sector (A,B) where ⟨u,e⟩ does not
-- change sign, ∫ |⟨u,e⟩| is the weight for the gap e if ⟨A+B,e⟩ > 0 and for the
-- gap −e otherwise:
--
--   signedW e (A , B) = wt e A B   if 0 < ⟨A+B,e⟩,    wt (−e) A B   otherwise
--   sumW e ps         = Σ signedW e p
--
-- `sumW-const`: if signedW e p = wt d p on every p of a list, then
-- sumW e ≈ sumAdj d. `sumW-++`: sumW of a concatenation is the ⊞ of the sums.
module Arithmetic.CroftonSum where

open import Arithmetic.ConvexSplit using (Point)
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonRay as CR
open import Arithmetic.CroftonSectors using (adj; _⊞_)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec; dot; neg)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)
import Data.Rational.Properties as QP
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K
  open Lemmas K
  open Embedding E
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)
  open CP.Frac
  Frac = CP.Frac K E
  infix 4 _≈_
  infixl 6 _⊞F_ _⊟F_
  _≈_ = CP._≈_ K E
  _⊞F_ _⊟F_ : Frac → Frac → Frac
  _⊞F_ = CP._⊞_ K E
  _⊟F_ = CP._⊟_ K E
  fr = CP.fr K E
  ≈-refl : ∀ {x} → x ≈ x
  ≈-refl {x} = CP.≈-refl K E {x}
  ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
  ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}
  ⊞-congʳ : ∀ {c a b} → a ≈ b → c ⊞F a ≈ c ⊞F b
  ⊞-congʳ {c} {a} {b} = CP.⊞-congʳ K E {c} {a} {b}

  ⊞F-comm : ∀ x y → x ⊞F y ≈ y ⊞F x
  ⊞F-comm x y = go (num x) (num y) (den x) (den y)
    where
    go : ∀ a b c d → (a * d + b * c) * (d * c) ≡ (b * c + a * d) * (c * d)
    go = λ a b c d → solve 4 (λ a b c d → ((a :* d) :+ (b :* c)) :* (d :* c) := ((b :* c) :+ (a :* d)) :* (c :* d)) refl a b c d

  ⊞F-congˡ : ∀ {a b c} → a ≈ b → a ⊞F c ≈ b ⊞F c
  ⊞F-congˡ {a} {b} {c} h = ≈-trans {a ⊞F c} {c ⊞F a} {b ⊞F c} (⊞F-comm a c)
    (≈-trans {c ⊞F a} {c ⊞F b} {b ⊞F c} (⊞-congʳ {c} {a} {b} h) (⊞F-comm c b))

  ⊞F-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x ⊞F y ≈ x′ ⊞F y′
  ⊞F-cong {x} {x′} {y} {y′} hx hy =
    ≈-trans {x ⊞F y} {x ⊞F y′} {x′ ⊞F y′} (⊞-congʳ {x} {y} {y′} hy) (⊞F-congˡ {x} {x′} {y′} hx)

  ⊞F-assoc : ∀ x y z → (x ⊞F y) ⊞F z ≈ x ⊞F (y ⊞F z)
  ⊞F-assoc x y z = go (num x) (num y) (num z) (den x) (den y) (den z)
    where
    go : ∀ a b c p q r →
      ((a * q + b * p) * r + c * (p * q)) * (p * (q * r)) ≡ (a * (q * r) + (b * r + c * q) * p) * ((p * q) * r)
    go = λ a b c p q r → solve 6 (λ a b c p q r →
      ((((a :* q) :+ (b :* p)) :* r) :+ (c :* (p :* q))) :* (p :* (q :* r))
      := ((a :* (q :* r)) :+ (((b :* r) :+ (c :* q)) :* p)) :* ((p :* q) :* r)) refl a b c p q r

  -- x + 0 = x
  ⊞F-zeroʳ : ∀ x → x ⊞F fr 0# ≈ x
  ⊞F-zeroʳ x = go (num x) (den x)
    where
    go : ∀ a d → (a * 1# + 0# * d) * d ≡ a * (d * 1#)
    go = λ a d → solve 2 (λ a d → (((a :* con (+ 1)) :+ (con (+ 0) :* d)) :* d) := (a :* (d :* con (+ 1)))) refl a d

  ⊟F-self : ∀ x → x ⊟F x ≈ fr 0#
  ⊟F-self x = go (num x) (den x)
    where
    go : ∀ a d → (a * d + - (a * d)) * 1# ≡ 0# * (d * d)
    go = λ a d → solve 2 (λ a d → (((a :* d) :+ (:- (a :* d))) :* con (+ 1)) := (con (+ 0) :* (d :* d))) refl a d

  -- constant fraction a/1 minus −a/1 is (a+a)/1
  ⊟-fr : ∀ a → fr a ⊟F fr (- a) ≈ fr (a + a)
  ⊟-fr a = go a
    where
    go : ∀ a → (a * 1# + - ((- a) * 1#)) * 1# ≡ (a + a) * (1# * 1#)
    go = λ a → solve 1 (λ a → (((a :* con (+ 1)) :+ (:- ((:- a) :* con (+ 1)))) :* con (+ 1)) := ((a :+ a) :* (con (+ 1) :* con (+ 1)))) refl a

  module WithTotal (tl : ∀ v → Σ Carrier (Lengths.IsLenK K E v)) where
    open CR.WithTotal K E tl using (φV)

    wt : Point → Vec → Vec → Frac
    wt d A B = φV d A ⊟F φV d B

    sumAdj : Point → List (Vec × Vec) → Frac
    sumAdj d []             = fr 0#
    sumAdj d ((A , B) ∷ ps) = wt d A B ⊞F sumAdj d ps

    lastV : Vec → List Vec → Vec
    lastV x []       = x
    lastV x (y ∷ ys) = lastV y ys

    sumAdj-telescope : ∀ d x xs → sumAdj d (adj (x ∷ xs)) ≈ φV d x ⊟F φV d (lastV x xs)
    sumAdj-telescope d x []       = ≈-trans {fr 0#} {φV d x ⊟F φV d x} {φV d x ⊟F φV d x} (CP.≈-sym K E {φV d x ⊟F φV d x} {fr 0#} (⊟F-self (φV d x))) (≈-refl {φV d x ⊟F φV d x})
    sumAdj-telescope d x (y ∷ ys) =
      ≈-trans {wt d x y ⊞F sumAdj d (adj (y ∷ ys))} {wt d x y ⊞F (φV d y ⊟F φV d (lastV y ys))} {φV d x ⊟F φV d (lastV y ys)}
        (⊞-congʳ {wt d x y} {sumAdj d (adj (y ∷ ys))} {φV d y ⊟F φV d (lastV y ys)} (sumAdj-telescope d y ys))
        (CP.⊟-telescope K E (φV d x) (φV d y) (φV d (lastV y ys)))

    -- Signed weights
    signedW-go : ∀ (e : Point) (A B : Vec) → Dec (0ℚ <ℚ dot (A ⊞ B) e) → Frac
    signedW-go e A B (yes _) = wt e A B
    signedW-go e A B (no _)  = wt (neg e) A B

    signedW : Point → Vec × Vec → Frac
    signedW e (A , B) = signedW-go e A B (0ℚ QP.<? dot (A ⊞ B) e)

    signedW-pos : ∀ e A B → 0ℚ <ℚ dot (A ⊞ B) e → signedW e (A , B) ≡ wt e A B
    signedW-pos e A B h = go (0ℚ QP.<? dot (A ⊞ B) e)
      where
      go : (t : Dec (0ℚ <ℚ dot (A ⊞ B) e)) → signedW-go e A B t ≡ wt e A B
      go (yes _) = refl
      go (no n)  = ⊥-elim (n h)

    signedW-neg : ∀ e A B → ¬ (0ℚ <ℚ dot (A ⊞ B) e) → signedW e (A , B) ≡ wt (neg e) A B
    signedW-neg e A B h = go (0ℚ QP.<? dot (A ⊞ B) e)
      where
      go : (t : Dec (0ℚ <ℚ dot (A ⊞ B) e)) → signedW-go e A B t ≡ wt (neg e) A B
      go (yes y) = ⊥-elim (h y)
      go (no _)  = refl

    sumW : Point → List (Vec × Vec) → Frac
    sumW e []       = fr 0#
    sumW e (p ∷ ps) = signedW e p ⊞F sumW e ps

    -- constant gap on a run
    sumW-const : ∀ e d ps → All (λ p → signedW e p ≡ wt d (proj₁ p) (proj₂ p)) ps → sumW e ps ≈ sumAdj d ps
    sumW-const e d []             []        = ≈-refl {fr 0#}
    sumW-const e d ((A , B) ∷ ps) (h ∷ hs) =
      ⊞F-cong {signedW e (A , B)} {wt d A B} {sumW e ps} {sumAdj d ps}
        (subst (λ w → signedW e (A , B) ≈ w) h (≈-refl {signedW e (A , B)}))
        (sumW-const e d ps hs)

    sumW-++ : ∀ e xs ys → sumW e (xs ++ ys) ≈ sumW e xs ⊞F sumW e ys
    sumW-++ e []       ys = CP.≈-sym K E {fr 0# ⊞F sumW e ys} {sumW e ys}
      (≈-trans {fr 0# ⊞F sumW e ys} {sumW e ys ⊞F fr 0#} {sumW e ys} (⊞F-comm (fr 0#) (sumW e ys)) (⊞F-zeroʳ (sumW e ys)))
    sumW-++ e (p ∷ xs) ys =
      ≈-trans {signedW e p ⊞F sumW e (xs ++ ys)} {signedW e p ⊞F (sumW e xs ⊞F sumW e ys)} {(signedW e p ⊞F sumW e xs) ⊞F sumW e ys}
        (⊞-congʳ {signedW e p} {sumW e (xs ++ ys)} {sumW e xs ⊞F sumW e ys} (sumW-++ e xs ys))
        (CP.≈-sym K E {(signedW e p ⊞F sumW e xs) ⊞F sumW e ys} {signedW e p ⊞F (sumW e xs ⊞F sumW e ys)}
          (⊞F-assoc (signedW e p) (sumW e xs) (sumW e ys)))
