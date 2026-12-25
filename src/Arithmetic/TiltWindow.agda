{-# OPTIONS --safe --without-K #-}
-- Lemma 14 (window lower bound) of the fermionic state count at the tilt
-- selected by Lemma 15 (Arithmetic.TiltSelection), in cleared integer form.
--
-- Notation: j ≥ 256 (k = 4j ≥ 1024), h = 256 j⁴ = k⁴, N = K + 32 j² modes,
-- tilt x/h with 0 ≤ x ≤ h, Z = ZZ x h N = Π_{i<N} (x^(2i+1) + h^(2i+1)),
-- and  t = 25600 j³ = 400 k³.  For every natural L with
--     L + 51200 j³ + 524288 j² ≤ h        (L = h − 833 k³ is the largest
--                                           multiple of j² in the report)
-- there is a tilt x with
--     3 · Z · h^L  ≤  4 · x^L · h^(N²) · D N h,
-- that is  Z_N(x) ≤ (4/3) · D(h) · x^L  for x ↦ x/h.
-- Chebyshev (Probability.ProductWindow.window-lower) applies because the
-- selected tilt has A ≥ (h − t − 524288 j²)·Z and A ≤ (h − t)·Z, and
-- V ≤ 2²⁷ j⁶ Z², so 4V ≤ t² Z².
module Arithmetic.TiltWindow where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as ℕ
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Data.Integer.Base using (ℤ; 0ℤ; _+_; _*_; _-_; _≤_; +_; +≤+)
import Data.Integer.Properties as ℤ
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _,_; _×_; ∃; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Arithmetic.TiltModes
open import Arithmetic.TiltSelection using (module Select; nl)
open import Arithmetic.GeometricSizing using (drop-rem)
open import Arithmetic.FermionStateCount using (D)
open import Arithmetic.TiltWindowCount
open import Probability.ProductMoments using (Z; A; Vc; V; ω; w)
open import Probability.ProductChebyshev using (V≡Vc)
open import Probability.ProductWindow using (window-lower; cnt; le-by)

------------------------------------------------------------------------
-- Generic arithmetic, with the constants as variables

-- 4V ≤ t²Z² from V ≤ c·q³·Z², t = s·j³ and 4c ≤ s².
variance-fits : ∀ (V c s J zz : ℤ) → 0ℤ ≤ (J * J) * (J * J) * (J * J) * zz →
  + 4 * c ≤ s * s → V ≤ c * ((J * J) * (J * J) * (J * J)) * zz →
  + 4 * V ≤ (s * (J * J * J)) * (s * (J * J * J)) * zz
variance-fits V c s J zz p0 cs hV =
  ℤ.≤-trans (mulˡ {c = + 4} (+≤+ z≤n) hV)
    (ℤ.≤-trans (ℤ.≤-reflexive (e1 c J zz))
      (ℤ.≤-trans (mulʳ p0 cs) (ℤ.≤-reflexive (e2 s J zz))))
  where
  e1 : ∀ c J zz → + 4 * (c * ((J * J) * (J * J) * (J * J)) * zz) ≡ (+ 4 * c) * ((J * J) * (J * J) * (J * J) * zz)
  e1 = solve-∀
  e2 : ∀ s J zz → (s * s) * ((J * J) * (J * J) * (J * J) * zz) ≡ (s * (J * J * J)) * (s * (J * J * J)) * zz
  e2 = solve-∀

-- (L + t) ≤ (B − t) − w·Q  from  (L + t) + (t + w·Q) ≤ B.
lower-fits : ∀ (L t wq B : ℤ) → (L + t) + (t + wq) ≤ B → L + t ≤ (B - t) - wq
lower-fits L t wq B h =
  le-by {z = (B - t) - wq - (L + t)} (e1 L t wq B)
    (subst (0ℤ ≤_) (e2 L t wq B) (ℤ.i≤j⇒0≤j-i h))
  where
  e1 : ∀ L t wq B → (L + t) + ((B - t) - wq - (L + t)) ≡ (B - t) - wq
  e1 = solve-∀
  e2 : ∀ L t wq B → B - ((L + t) + (t + wq)) ≡ (B - t) - wq - (L + t)
  e2 = solve-∀

-- A + t·Z ≤ B·Z  from  A ≤ (B − t)·Z.
upper-fits : ∀ (A t Z B : ℤ) → A ≤ (B - t) * Z → A + t * Z ≤ B * Z
upper-fits A t Z B h = ℤ.≤-trans (ℤ.+-monoˡ-≤ (t * Z) h) (ℤ.≤-reflexive (e B t Z))
  where e : ∀ B t Z → (B - t) * Z + t * Z ≡ B * Z
        e = solve-∀

nonneg-all : ∀ {x} → 0ℤ ≤ x → ∀ N → All (0ℤ ≤_) (mv x N)
nonneg-all px zero    = []
nonneg-all px (suc N) = 0≤mode px N ∷ nonneg-all px N

un≤ : ∀ {m n} → + m ≤ + n → m ℕ.≤ n
un≤ (+≤+ p) = p

-- The window bound at a given tilt.  The constants are the variables c₂, c₃ and s:
-- Agda runs out of memory when the literals occur in the types of the proof.
-- Q and T are arguments too, so that comparing the types never unfolds a literal.
window-at : ∀ c₂ c₃ s J Q T {x B} N L h → B ≡ + h → Q ≡ J * J → T ≡ B - s * (J * J * J) →
  0ℤ ≤ x → 0ℤ ≤ Q → + 1 ≤ B → + 1 ≤ s * (J * J * J) → + 4 * c₃ ≤ s * s →
  AA x B N ≤ T * ZZ x B N →
  (T - c₂ * Q) * ZZ x B N ≤ AA x B N →
  VV x B N ≤ c₃ * (Q * Q * Q) * (ZZ x B N * ZZ x B N) →
  Q ≤ B - x →
  (+ L + s * (J * J * J)) + (s * (J * J * J) + c₂ * Q) ≤ B →
  (x ≤ B) × (+ 3 * ZZ x B N * pw B L ≤ + 4 * (pw x L * pw B (N ℕ.* N)) * + D N h)
window-at c₂ c₃ s J Q T {x} {B} N L h B≡h refl refl px pQ pB1 p1t cs hA lower var qx hL = x≤B , final
  where
  t : ℤ
  t = s * (J * J * J)
  pZ : + 1 ≤ ZZ x B N
  pZ = 1≤ZZ px pB1 N
  p0Z : 0ℤ ≤ ZZ x B N
  p0Z = 0≤1 pZ
  x≤B : x ≤ B
  x≤B = le-by {z = B - x} (ex x B) (ℤ.≤-trans pQ qx)
    where ex : ∀ x B → x + (B - x) ≡ B
          ex = solve-∀
  pQ3 : 0ℤ ≤ (J * J) * (J * J) * (J * J) * (ZZ x B N * ZZ x B N)
  pQ3 = 0≤* (0≤* (0≤* pQ pQ) pQ) (0≤* p0Z p0Z)
  var4 : + 4 * V (dsv N) (mv x N) (mv B N) ≤ t * t * (ZZ x B N * ZZ x B N)
  var4 = subst (λ v → + 4 * v ≤ t * t * (ZZ x B N * ZZ x B N)) (sym (V≡Vc (dsv N) (mv x N) (mv B N)))
           (variance-fits (VV x B N) c₃ s J (ZZ x B N * ZZ x B N) pQ3 cs var)
  lowA : (+ L) * ZZ x B N + t * ZZ x B N ≤ AA x B N
  lowA = ℤ.≤-trans (ℤ.≤-reflexive (sym (ez (+ L) t (ZZ x B N))))
           (ℤ.≤-trans (mulʳ p0Z (lower-fits (+ L) t (c₂ * (J * J)) B hL)) lower)
    where ez : ∀ a b c → (a + b) * c ≡ a * c + b * c
          ez = solve-∀
  upA : AA x B N + t * ZZ x B N ≤ B * ZZ x B N
  upA = upper-fits (AA x B N) t (ZZ x B N) B hA
  win : ∀ S → (+ L) ≤ w (dsv N) S → pw B L * ω (mv x N) (mv B N) S ≤ pw x L * pw B (N ℕ.* N)
  win S l≤w = ω-window px x≤B pB1 N S L (un≤ (subst ((+ L) ≤_) (w-wN N S) l≤w))
  pcap : 0ℤ ≤ pw x L * pw B (N ℕ.* N)
  pcap = 0≤* (0≤pw px L) (0≤pw (0≤1 pB1) (N ℕ.* N))
  main = window-lower (dsv N) (mv x N) (mv B N) t (+ L) B (pw B L) (pw x L * pw B (N ℕ.* N))
           (nonneg-all px N) (nonneg-all (0≤1 pB1) N) pZ p1t var4 lowA upA (0≤pw (0≤1 pB1) L) pcap win
  final : + 3 * ZZ x B N * pw B L ≤ + 4 * (pw x L * pw B (N ℕ.* N)) * + D N h
  final = ℤ.≤-trans main (mulˡ (0≤* (nl 4) pcap) (subst (λ H → cnt H (dsv N) ≤ + D N h) (sym B≡h) (cnt≤D N h)))

fits : + 4 * + 134217728 ≤ + 25600 * + 25600
fits = +≤+ (ℕ.≤ᵇ⇒≤ 536870912 655360000 tt)

module Window (j K : ℕ) (hj : 256 ℕ.≤ j) where
  private
    hj' : 128 ℕ.≤ j
    hj' = ℕ.≤-trans (ℕ.≤ᵇ⇒≤ 128 256 tt) hj
  open Select j K hj'

  h : ℕ
  h = 256 ℕ.* (j ℕ.* j ℕ.* (j ℕ.* j))

  B≡h : B ≡ + h
  B≡h = trans (cong (+ 256 *_) inner) (ℤ.pos-distrib-* 256 (j ℕ.* j ℕ.* (j ℕ.* j)))
    where inner : J * J * (J * J) ≡ + (j ℕ.* j ℕ.* (j ℕ.* j))
          inner = trans (cong₂ _*_ (ℤ.pos-distrib-* j j) (ℤ.pos-distrib-* j j))
                    (ℤ.pos-distrib-* (j ℕ.* j) (j ℕ.* j))

  t : ℤ
  t = + 25600 * (J * J * J)

  pJ3 : + 1 ≤ J * J * J
  pJ3 = 1≤* (1≤* p1J p1J) p1J

  p1t : + 1 ≤ t
  p1t = 1≤* {+ 25600} {J * J * J} (+≤+ (s≤s z≤n)) pJ3

  -- Lemma 14: for every L with (L + t) + (t + 524288 Q) ≤ h there is a tilt x
  -- (0 ≤ x ≤ h, h − x ≤ 64 j²) with  3 · Z · h^L ≤ 4 · x^L · h^(N²) · D N h.
  window : (L : ℕ) → (+ L + t) + (t + + 524288 * Q) ≤ B →
    ∃ λ x → (0ℤ ≤ x) × (x ≤ B) × (B - x ≤ C) ×
      (+ 3 * ZZ x B N * pw B L ≤ + 4 * (pw x L * pw B (N ℕ.* N)) * + D N h)
  window L hL = go lemma15
    where
    go : Result → ∃ λ x → (0ℤ ≤ x) × (x ≤ B) × (B - x ≤ C) ×
      (+ 3 * ZZ x B N * pw B L ≤ + 4 * (pw x L * pw B (N ℕ.* N)) * + D N h)
    go (x , px , hA , lower , var , qx , xc) =
      x , px , proj₁ wa , xc , proj₂ wa
      where wa = window-at (+ 524288) (+ 134217728) (+ 25600) J Q T N L h B≡h refl refl
                 px pQ pB1 p1t fits hA lower var qx hL
