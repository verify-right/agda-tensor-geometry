{-# OPTIONS --safe --without-K #-}
-- The leaves of the A.9 tree from one price law: the triangle bound.
--
-- Eto, The Integers We Thought We Knew, Lemma A.5 (Triangle bound), Corollary A.4(b) and
-- Lemma A.6(b) (the width of a triangle is half its perimeter):
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
--
-- Price law `TriplePriceLaw`: for all points a, b, c,
--     δL {a, b, c} ≤ ½ ⊙ (|ab| + |bc| + |ca|).
-- Over an ordered vector space this is Lemma A.5, 2δ ≤ perimeter, for pairwise distinct points.
-- For coincident points it is Corollary A.4(b) with k = 1, δ {x, y} ≤ |xy|.
-- `½ ⊙ −` replaces "2 · − ≤ −" because Arithmetic.OrderedGroup.Scaling has no monotonicity law.
--
-- Theorem `triple` (the field `triple` of Arithmetic.A9Induction.LeafLaws):
--   TriplePriceLaw → ∀ a b c → 0 ≤ eL {a, b, c}.
-- Proof. wL {a, b, c} = ½ ⊙ perimeter for orient a b c ≠ 0 (Arithmetic.ListWidthChain.triangle-wL) and
-- wL {p, q} = |pq|, so 0 ≤ wL − δL. A collinear {a, b, c} has the hull of an extreme pair
-- (Arithmetic.A10FlatOffline.Flat.pair-hull), and the pair is the triple {p, q, q}.
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Level using () renaming (zero to lzero)
module Arithmetic.TriplePriceLeaf where

open import Arithmetic.A10FlatOffline using (module Flat)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
import Arithmetic.ListPrice
open import Arithmetic.ListWidthChain using (module Chain)
open import Arithmetic.LexOrder using (_<ˡ_; <ˡ-cmp; <ˡ-trans; <ˡ-irrefl)
open import Arithmetic.Orientation using (orient; orient-cyclic; orient-swap; orient-same₁; orient-same₂; orient-same₃)
open import Arithmetic.PlanarHullCollinear using (Collinear; ExtremePair; extreme-pair)
open import Arithmetic.TripleCollinear using (col3)
open import Arithmetic.PolygonPerimeter using (module Width)
open import Arithmetic.WalkTelescope using (QPlane)
import Arithmetic.WidthMask as WM
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; inside; outside)
import Data.Vec.Base as V
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; _×_; Σ; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_)
import Data.Rational.Base as R
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>) renaming (Tri to Tri3)
open import Arithmetic.TripleOrder using (Order3; order3; o-abc; o-acb; o-cab; o-bac; o-bca; o-cba)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation using (¬_)

module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δL : List Point → V) (P : Arithmetic.ListPrice.ListPrice G δL) where

  open Arithmetic.ListPrice.ListPrice P
  open Over G L S D H ℓ isℓ total δL P using (eL; wL; wL-members; eL-hull; wList-indep)
  open Chain G L S D H ℓ isℓ using (wN; T; ℓ-sym; module Tri)
  open Width G L S D using (W; segment-W)
  module F = Flat G L S D H ℓ isℓ total δL P
  open Calc QPlane using (conv-mono)

  -- The price law of the triangle bound.
  TriplePriceLaw : Set
  TriplePriceLaw = ∀ a b c → δL (a ∷ b ∷ c ∷ []) ≤ W (T a b c)

  private
    nonneg-from : ∀ {w d} → d ≤ w → 0# ≤ (w - d)
    nonneg-from {w} {d} h = ≤-trans (≤-reflexive (sym (+-inverseʳ d))) (+-monoˡ-≤ (- d) h)

    diff-self : ∀ a → diff a a ≡ (0ℚ , 0ℚ)
    diff-self (a₁ , a₂) = cong₂ _,_ (Q.+-inverseʳ a₁) (Q.+-inverseʳ a₂)

    ℓ-zero : ∀ a → ℓ (diff a a) ≡ 0#
    ℓ-zero a = LengthLaws.len-unique L (isℓ (diff a a))
      (subst (λ v → LengthLaws.IsLen L v 0#) (sym (diff-self a)) (LengthLaws.len-zero L))

    -- w {p, q} = |pq|.
    pair-wL : ∀ p q → wL (p ∷ q ∷ []) ≡ ℓ (diff q p)
    pair-wL p q = trans (sym (wList-indep pos (p ∷ q ∷ [])))
      (WM2.wMask-flat G L S D H ℓ isℓ {inside V.∷ inside V.∷ V.[]} (zero , V.here) p q
        (conv-mono (λ { (zero , _ , refl) → here refl ; (suc zero , _ , refl) → there (here refl) ; (suc (suc ()) , _ , _) }))
        (conv-mono (λ { (here refl) → zero , V.here , refl ; (there (here refl)) → suc zero , V.there V.here , refl }))
        (isℓ (diff q p)))
      where
      pos : Fin 2 → Point
      pos zero = p
      pos (suc _) = q
      module WM2 = WM {2} pos

    tri-eq₁ : ∀ p q → δL (p ∷ q ∷ q ∷ []) ≡ δL (p ∷ q ∷ [])
    tri-eq₁ p q = members-inv f g
      where
      f : ∀ {y} → y ∈ p ∷ q ∷ q ∷ [] → y ∈ p ∷ q ∷ []
      f (here refl) = here refl
      f (there (here refl)) = there (here refl)
      f (there (there (here refl))) = there (here refl)
      g : ∀ {y} → y ∈ p ∷ q ∷ [] → y ∈ p ∷ q ∷ q ∷ []
      g (here refl) = here refl
      g (there (here refl)) = there (here refl)

  -- Pairs.
  pair-nonneg : TriplePriceLaw → ∀ p q → 0# ≤ eL (p ∷ q ∷ [])
  pair-nonneg law p q = nonneg-from (subst₂′ (law p q q))
    where
    a = ℓ (diff q p)
    subst₂′ : δL (p ∷ q ∷ q ∷ []) ≤ W (T p q q) → δL (p ∷ q ∷ []) ≤ wL (p ∷ q ∷ [])
    subst₂′ h = ≤-trans (≤-reflexive (sym (tri-eq₁ p q))) (≤-trans h (≤-reflexive (trans lenT (sym (pair-wL p q)))))
      where
      Teq : T p q q ≡ a + (a + 0#)
      Teq = trans (cong₂ (λ x y → a + (x + (y + 0#))) (ℓ-zero q) (ℓ-sym p q)) (cong (a +_) (+-identityˡ (a + 0#)))
      lenT : W (T p q q) ≡ a
      lenT = trans (cong W Teq) (segment-W (isℓ (diff q p)))

  -- T is invariant under cyclic permutations and transpositions.
  private
    cyc3 : ∀ u v w → u + (v + (w + 0#)) ≡ v + (w + (u + 0#))
    cyc3 u v w = trans (cong (λ t → u + (v + t)) (+-identityʳ w))
      (trans (sym (+-comm (v + w) u)) (trans (+-assoc v w u) (cong (λ t → v + (w + t)) (sym (+-identityʳ u)))))

    m3 : ∀ {A A′ B B′ C C′ : V} → A ≡ A′ → B ≡ B′ → C ≡ C′ → A + (B + (C + 0#)) ≡ A′ + (B′ + (C′ + 0#))
    m3 refl refl refl = refl

    rev3 : ∀ u v w → w + (v + (u + 0#)) ≡ u + (v + (w + 0#))
    rev3 u v w = trans (cong (λ t → w + (v + t)) (+-identityʳ u))
      (trans (sym (+-assoc w v u)) (trans (+-comm (w + v) u)
        (trans (cong (u +_) (+-comm w v)) (cong (λ t → u + (v + t)) (sym (+-identityʳ w))))))

    T-cyc : ∀ x y z → T x y z ≡ T y z x
    T-cyc x y z = cyc3 (ℓ (diff y x)) (ℓ (diff z y)) (ℓ (diff x z))

    T-swap : ∀ x y z → T x y z ≡ T x z y
    T-swap x y z = sym (trans (m3 (ℓ-sym z x) (ℓ-sym y z) (ℓ-sym x y)) (rev3 (ℓ (diff y x)) (ℓ (diff z y)) (ℓ (diff x z))))

    nz-cyc : ∀ {x y z} → ¬ (orient x y z ≡ 0ℚ) → ¬ (orient y z x ≡ 0ℚ)
    nz-cyc {x} {y} {z} n h = n (trans (orient-cyclic x y z) h)

    -- orient y x z = − orient x y z, so one vanishes with the other.
    nz-swap : ∀ {x y z} → ¬ (orient x y z ≡ 0ℚ) → ¬ (orient y x z ≡ 0ℚ)
    nz-swap {x} {y} {z} n h = n (Q.neg-injective {orient x y z} {0ℚ} (trans (sym (orient-swap x y z)) h))

    nz-swap₂ : ∀ {x y z} → ¬ (orient x y z ≡ 0ℚ) → ¬ (orient x z y ≡ 0ℚ)
    nz-swap₂ {x} {y} {z} n h = nz-swap {y} {z} {x} (nz-cyc {x} {y} {z} n) (trans (sym (orient-cyclic x z y)) h)

    perm-wL : ∀ {a b c x y z} → a ∷ b ∷ c ∷ [] ↭ x ∷ y ∷ z ∷ [] → wL (a ∷ b ∷ c ∷ []) ≡ wL (x ∷ y ∷ z ∷ [])
    perm-wL π = wL-members (λ m → ∈-resp-↭ π m) (λ m → ∈-resp-↭ (Perm.↭-sym π) m)

    -- A triangle with x <ˡ y <ˡ z and nonzero orientation.
    sign-wL : ∀ {x y z} → x <ˡ y → y <ˡ z → ¬ (orient x y z ≡ 0ℚ) →
      Tri3 (orient x y z < 0ℚ) (orient x y z ≡ 0ℚ) (0ℚ < orient x y z) → wL (x ∷ y ∷ z ∷ []) ≡ W (T x y z)
    sign-wL {x} {y} {z} o₁ o₂ n (tri< h _ _) = Tri.triangle-wL⁻ x y z o₁ o₂ h
    sign-wL {x} {y} {z} o₁ o₂ n (tri≈ _ e _) = ⊥-elim (n e)
    sign-wL {x} {y} {z} o₁ o₂ n (tri> _ _ h) = Tri.triangle-wL⁺ x y z o₁ o₂ h

    sorted-wL : ∀ {x y z} → x <ˡ y → y <ˡ z → ¬ (orient x y z ≡ 0ℚ) → wL (x ∷ y ∷ z ∷ []) ≡ W (T x y z)
    sorted-wL {x} {y} {z} o₁ o₂ n = sign-wL {x} {y} {z} o₁ o₂ n (Q.<-cmp (orient x y z) 0ℚ)

    via : ∀ {a b c x y z} → a ∷ b ∷ c ∷ [] ↭ x ∷ y ∷ z ∷ [] → x <ˡ y → y <ˡ z → ¬ (orient x y z ≡ 0ℚ) →
      T x y z ≡ T a b c → wL (a ∷ b ∷ c ∷ []) ≡ W (T a b c)
    via {a} {b} {c} {x} {y} {z} π o₁ o₂ n e = trans (perm-wL {a} {b} {c} {x} {y} {z} π) (trans (sorted-wL {x} {y} {z} o₁ o₂ n) (cong W e))

    distinct : ∀ {a b c} → ¬ (orient a b c ≡ 0ℚ) → (a ≡ b → ⊥) × (b ≡ c → ⊥) × (a ≡ c → ⊥)
    distinct {a} {b} {c} n = (λ { refl → n (orient-same₁ a c) }) , (λ { refl → n (orient-same₃ a b) }) , (λ { refl → n (orient-same₂ a b) })

    ord-wL : ∀ {a b c} → ¬ (orient a b c ≡ 0ℚ) → Order3 a b c → wL (a ∷ b ∷ c ∷ []) ≡ W (T a b c)
    ord-wL {a} {b} {c} n (o-abc ab bc) = via {a} {b} {c} {a} {b} {c} Perm.refl ab bc n refl
    ord-wL {a} {b} {c} n (o-acb ac cb) = via {a} {b} {c} {a} {c} {b} (Perm.prep a (Perm.swap b c Perm.refl)) ac cb (nz-swap₂ {a} {b} {c} n) (sym (T-swap a b c))
    ord-wL {a} {b} {c} n (o-cab ca ab) =
      via {a} {b} {c} {c} {a} {b} (Perm.trans (Perm.prep a (Perm.swap b c Perm.refl)) (Perm.swap a c Perm.refl)) ca ab
        (λ h → n (trans (orient-cyclic a b c) (trans (orient-cyclic b c a) h))) (sym (trans (T-cyc a b c) (T-cyc b c a)))
    ord-wL {a} {b} {c} n (o-bac ba ac) =
      via {a} {b} {c} {b} {a} {c} (Perm.swap a b Perm.refl) ba ac (nz-swap {a} {b} {c} n) (sym (trans (T-swap a b c) (trans (T-cyc a c b) (T-cyc c b a))))
    ord-wL {a} {b} {c} n (o-bca bc ca) =
      via {a} {b} {c} {b} {c} {a} (Perm.trans (Perm.swap a b Perm.refl) (Perm.prep b (Perm.swap a c Perm.refl))) bc ca (nz-cyc {a} {b} {c} n) (sym (T-cyc a b c))
    ord-wL {a} {b} {c} n (o-cba cb ba) =
      via {a} {b} {c} {c} {b} {a} (Perm.trans (Perm.swap a b Perm.refl) (Perm.trans (Perm.prep b (Perm.swap a c Perm.refl)) (Perm.swap b c Perm.refl)))
        cb ba (nz-swap {b} {c} {a} (nz-cyc {a} {b} {c} n)) (sym (trans (T-swap a b c) (T-cyc a c b)))

  -- The width of a triangle (Lemma A.6(b)).
  tri-wL : ∀ {a b c} → ¬ (orient a b c ≡ 0ℚ) → wL (a ∷ b ∷ c ∷ []) ≡ W (T a b c)
  tri-wL {a} {b} {c} n = ord-wL {a} {b} {c} n (order3 {a} {b} {c} (proj₁ d) (proj₁ (proj₂ d)) (proj₂ (proj₂ d)))
    where d = distinct {a} {b} {c} n

  private
    -- Collinear case: the hull of {a, b, c} is that of an extreme pair.
    collinear-case : ∀ {a b c} → Collinear (a ∷ b ∷ c ∷ []) → TriplePriceLaw → 0# ≤ eL (a ∷ b ∷ c ∷ [])
    collinear-case {a} {b} {c} col law = go (extreme-pair col (here refl))
      where
      go : Σ Point (λ p → Σ Point (λ q → ExtremePair (a ∷ b ∷ c ∷ []) p q)) → 0# ≤ eL (a ∷ b ∷ c ∷ [])
      go (p , q , ep) = ≤-trans (pair-nonneg law p q)
        (≤-reflexive (eL-hull {p ∷ q ∷ []} {a ∷ b ∷ c ∷ []} (proj₁ (F.pair-hull {a ∷ b ∷ c ∷ []} {p} {q} col ep)) (proj₂ (F.pair-hull {a ∷ b ∷ c ∷ []} {p} {q} col ep))))

    triple-dec : TriplePriceLaw → ∀ a b c → Dec (orient a b c ≡ 0ℚ) → 0# ≤ eL (a ∷ b ∷ c ∷ [])
    triple-dec law a b c (no n) = nonneg-from {wL (a ∷ b ∷ c ∷ [])} {δL (a ∷ b ∷ c ∷ [])} (≤-trans (law a b c) (≤-reflexive (sym (tri-wL {a} {b} {c} n))))
    triple-dec law a b c (yes h) = collinear-case (col3 h) law

  -- Lemma A.9 leaves from the triangle bound.
  triple : TriplePriceLaw → ∀ a b c → 0# ≤ eL (a ∷ b ∷ c ∷ [])
  triple law a b c = triple-dec law a b c (orient a b c Q.≟ 0ℚ)
