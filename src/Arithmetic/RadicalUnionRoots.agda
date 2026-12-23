{-# OPTIONS --safe --without-K #-}
-- Square roots, infinitesimals and Euclidean lengths in Rad.
--
-- Arithmetic.RadicalUnion.Rad is the union of the towers Kₙ = ℚ[√p₁]…[√pₖ]
-- over the primes p ≤ n. This module proves, in the single carrier Rad:
--
--   rad-hasRoots      HasRoots (A10Limit): every q ≥ 0 in ℚ has a nonnegative
--                     square root in Rad. Write q = a/b. In Kₙ, with n the sum
--                     of the prime factors of ab, the product of the roots of
--                     these primes (Arithmetic.PrimeRoots.roots-of) squares to
--                     ab, and √q = (1/b) √(ab) (Arithmetic.FiniteLengthTower).
--   rad-noinf         NoInfinitesimals Rad. If x ∈ Kₙ lies below every ι q,
--                     q > 0, then so does its image; Kₙ has no infinitesimals
--                     (Arithmetic.NoInfinitesimalsTower.radical-noinf) and
--                     Kₙ → Rad reflects ≤.
--   rad-total-length  every v ∈ ℚ × ℚ has a length a ∈ Rad: a ≥ 0 and a² = ι ‖v‖².
--
-- Rad is not real closed: only square roots of rationals are provided.
module Arithmetic.RadicalUnionRoots where

open import Arithmetic.A10Limit using (HasRoots; module Transport)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EuclidLength using (norm²)
open import Arithmetic.FiniteLengthTower using (pf; pf-prime; pf-product; radicand; fraction-of; HasLength; lengths-from)
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.NoInfinitesimalsTower using (radical-noinf)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PrimeRadicands using (good-primes; ℕ→ℚ-nonneg; ℕ→ℚ-pos)
open import Arithmetic.PrimeRoots using (Root; roots-of)
open import Arithmetic.RadicalLift using (OHom)
open import Arithmetic.RadicalLiftInjective using (reflects)
open import Arithmetic.RadicalTower using (ℕ→ℚ; ℕ→ℚ-*)
open import Arithmetic.RadicalTowerOrder using (Level)
open import Arithmetic.RadicalUnion
open import Arithmetic.RationalFraction using (Fraction; fraction)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Empty using (⊥-elim)
open import Arithmetic.PrimeRadicands using (prime≢0)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_*_ to _*ℕ_; _+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Nat.ListAction using (sum)
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; 1/_) renaming (_*_ to _*ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_)
import Data.Rational.Properties as Q
import Data.Rational.Tactic.RingSolver as QS
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no)

------------------------------------------------------------------------
-- Roots of rationals from roots of ab

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; _*_; 0#; _≤_; mul⁺)
  open Lemmas K
  open Embedding E
  open S using (solve; _:*_; con; _:=_)

  -- q = a/b and a root of ab give a root of q.
  root-nonzero : ∀ q (F : Fraction q) → Root K E (ℕ→ℚ (Fraction.num F *ℕ Fraction.den F)) → Root K E q
  root-nonzero q F (r , 0≤r , r²) = ι c * r , nn , sq
    where
    open Fraction F renaming (num to a; den to b)
    A B : ℚ
    A = ℕ→ℚ a
    B = ℕ→ℚ b
    b≢0′ : B ≢ 0ℚ
    b≢0′ e = proj₂ (ℕ→ℚ-pos den≢0) (sym e)
    instance _ = ℚ.≢-nonZero b≢0′
    c : ℚ
    c = 1/ B
    cB : c *ℚ B ≡ 1ℚ
    cB = Q.*-inverseˡ B
    module QL = Lemmas ℚ-domain
    c≡ : c ≡ (c *ℚ c) *ℚ B
    c≡ = trans (sym (Q.*-identityʳ c)) (trans (cong (c *ℚ_) (sym cB)) (lem c B))
      where lem : ∀ x y → x *ℚ (x *ℚ y) ≡ (x *ℚ x) *ℚ y
            lem = QS.solve-∀
    0≤c : 0ℚ ≤ℚ c
    0≤c = subst (0ℚ ≤ℚ_) (sym c≡) (OrderedDomain.mul⁺ ℚ-domain (QL.square≥0 c) (ℕ→ℚ-nonneg b))
    nn : 0# ≤ ι c * r
    nn = mul⁺ (≤-trans (≤-reflexive (sym ι-0)) (ι-≤ 0≤c)) 0≤r
    arith : (c *ℚ c) *ℚ (A *ℚ B) ≡ q
    arith = trans (cong (λ z → (c *ℚ c) *ℚ (z *ℚ B)) (sym eq))
              (trans (lem c B q) (trans (cong (q *ℚ_) (cong₂ _*ℚ_ cB cB)) (Q.*-identityʳ q)))
      where lem : ∀ c B q → (c *ℚ c) *ℚ ((q *ℚ B) *ℚ B) ≡ q *ℚ ((c *ℚ B) *ℚ (c *ℚ B))
            lem = QS.solve-∀
    sq : (ι c * r) * (ι c * r) ≡ ι q
    sq = trans (solve 2 (λ x y → (x :* y) :* (x :* y) := (x :* x) :* (y :* y)) refl (ι c) r)
           (trans (cong₂ _*_ (sym (ι-* c c)) r²)
             (trans (cong (ι (c *ℚ c) *_) (cong ι (ℕ→ℚ-* a b)))
               (trans (sym (ι-* (c *ℚ c) (A *ℚ B))) (cong ι arith))))

  root-zero : ∀ q → q ≡ 0ℚ → Root K E q
  root-zero q e = 0# , ≤-refl , trans (solve 0 (con (+ 0) :* con (+ 0) := con (+ 0)) refl) (sym (trans (cong ι e) ι-0))

  -- A root of every nonnegative rational whose ab has roots of its prime factors.
  root-of : ∀ q (F : Fraction q) →
    (Fraction.num F *ℕ Fraction.den F ≢ 0 → Root K E (ℕ→ℚ (Fraction.num F *ℕ Fraction.den F))) → Root K E q
  root-of q F rt with Fraction.num F ℕP.≟ 0
  ... | no a0 = root-nonzero q F (rt nonzero)
    where
    open Fraction F
    nonzero : num *ℕ den ≢ 0
    nonzero e with ℕP.m*n≡0⇒m≡0∨n≡0 num e
    ... | inj₁ x = a0 x
    ... | inj₂ y = den≢0 y
  ... | yes a0 = root-zero q (trans (sym (Q.*-identityʳ q))
                                 (trans (cong (q *ℚ_) (sym (Q.*-inverseʳ B)))
                                   (trans (lem q B (1/ B))
                                     (trans (cong (_*ℚ 1/ B) (trans eq (cong ℕ→ℚ a0))) (Q.*-zeroˡ (1/ B))))))
    where
    open Fraction F
    B = ℕ→ℚ den
    b≢0′ : B ≢ 0ℚ
    b≢0′ e = proj₂ (ℕ→ℚ-pos den≢0) (sym e)
    instance _ = ℚ.≢-nonZero b≢0′
    lem : ∀ x y z → x *ℚ (y *ℚ z) ≡ (x *ℚ y) *ℚ z
    lem = QS.solve-∀

------------------------------------------------------------------------
-- Every prime p ≤ n occurs in P n

∈step : ∀ n (d : Dec (Prime (suc n))) ps p → Prime p → p ≤ℕ suc n → (p ≤ℕ n → p ∈ ps) → p ∈ step n d ps
∈step n (yes _) ps p pp p≤ rec with ℕP.m≤n⇒m<n∨m≡n p≤
... | inj₁ lt = there (rec (ℕ.s≤s⁻¹ lt))
... | inj₂ e = here e
∈step n (no ¬p) ps p pp p≤ rec with ℕP.m≤n⇒m<n∨m≡n p≤
... | inj₁ lt = rec (ℕ.s≤s⁻¹ lt)
... | inj₂ e = ⊥-elim (¬p (subst Prime e pp))

∈P : ∀ n p → Prime p → p ≤ℕ n → p ∈ P n
∈P zero p pp p≤ = ⊥-elim (prime≢0 pp (ℕP.n≤0⇒n≡0 p≤))
∈P (suc n) p pp p≤ = ∈step n (prime? (suc n)) (P n) p pp p≤ (∈P n p pp)

-- every entry of a list is at most its sum
≤-sum : ∀ fs → All (_≤ℕ sum fs) fs
≤-sum [] = []
≤-sum (f ∷ fs) = ℕP.m≤m+n f (sum fs) ∷ All.map (λ h → ℕP.≤-trans h (ℕP.m≤n+m (sum fs) f)) (≤-sum fs)

covers′ : ∀ m fs → All Prime fs → All (_≤ℕ m) fs → All (_∈ P m) fs
covers′ m [] [] [] = []
covers′ m (f ∷ fs) (pf ∷ pr) (b ∷ bs) = ∈P m f pf b ∷ covers′ m fs pr bs

covers : ∀ fs → All Prime fs → All (_∈ P (sum fs)) fs
covers fs pr = covers′ (sum fs) fs pr (≤-sum fs)

------------------------------------------------------------------------
-- HasRoots, NoInfinitesimals, total length

private
  D : ℕ → OrderedDomain
  D n = Level.K (Lvl n)
  E : ∀ n → Embedding (D n)
  E n = Level.embedding (Lvl n)

-- A root in a stage is a root in Rad.
root-in-Rad : ∀ n q → Root (D n) (E n) q → Root Rad Rad-embedding q
root-in-Rad n q (r , 0≤r , sq) = Union.norm n r , nn
  , trans (sym (OHom.f-* (Union.incl n) r r)) (trans (cong (Union.norm n) sq) (Union.incl-ι n q))
  where
  nn : OrderedDomain._≤_ Rad (OrderedDomain.0# Rad) (Union.norm n r)
  nn = subst (λ z → OrderedDomain._≤_ Rad z (Union.norm n r)) (OHom.f-0 (Union.incl n))
         (OHom.f-≤ (Union.incl n) {OrderedDomain.0# (D n)} {r} 0≤r)

rad-hasRoots : HasRoots Rad Rad-embedding
rad-hasRoots q 0≤q = root-in-Rad n q (root-of (D n) (E n) q F rt)
  where
  F = fraction q 0≤q
  m = Fraction.num F *ℕ Fraction.den F
  n = sum (pf m)
  rt : m ≢ 0 → Root (D n) (E n) (ℕ→ℚ m)
  rt m≢0 = subst (λ x → Root (D n) (E n) (ℕ→ℚ x)) (pf-product m m≢0)
    (roots-of (P n) (good-primes (P n) (proj₁ (inv n)) (proj₁ (proj₂ (inv n)))) (pf m) (covers (pf m) (pf-prime m)))

rad-noinf : NoInfinitesimals (Lengths.group Rad Rad-embedding) (Embedding.ι Rad-embedding)
rad-noinf x h = Union.OrdAt.≤-bwd {n} {x} {OrderedDomain.0# Rad} {y} {OrderedDomain.0# (D n)}
  (Union.self x) (Union.Z.rep-elt n) y≤0
  where
  n = Union.lvl x
  y = Union.val x
  G = good-primes (P n) (proj₁ (inv n)) (proj₁ (proj₂ (inv n)))
  bound : ∀ q → 0ℚ <ℚ q → OrderedDomain._≤_ (D n) y (Embedding.ι (E n) q)
  bound q 0<q = Union.OrdAt.≤-fwd {n} {x} {Embedding.ι Rad-embedding q} {y} {Embedding.ι (E n) q}
    (Union.self x) (Union.I.rep-elt q n) (h q 0<q)
  y≤0 : OrderedDomain._≤_ (D n) y (OrderedDomain.0# (D n))
  y≤0 = radical-noinf (map ℕ→ℚ (P n)) G y bound

rad-total-length : ∀ v → Σ (OrderedDomain.Carrier Rad) (Lengths.IsLenK Rad Rad-embedding v)
rad-total-length v with lengths-from (P n) G (v ∷ []) (covers (pf (radicand v)) (pf-prime (radicand v)) ∷ [])
  where
  n = sum (pf (radicand v))
  G = good-primes (P n) (proj₁ (inv n)) (proj₁ (proj₂ (inv n)))
... | (a , l) ∷ [] = Union.norm n a , T.len-hom l
  where
  n = sum (pf (radicand v))
  module T = Transport (E n) Rad-embedding (Union.incl n) (Union.incl-ι n)
