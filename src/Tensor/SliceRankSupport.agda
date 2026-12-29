{-# OPTIONS --safe --without-K #-}
-- Slice rank bounds from supports and from partitions of a 3-tensor (any semiring).
--
--   * `slice-pad`: SR(T) ≤ r and r ≤ r′ give SR(T) ≤ r′.
--   * `Rx`, `Ry`, `Rz`: let dec embed the indices of one leg injectively into a type W with decidable equality, and let L be a
--     list of values of W such that T x y z = 0 unless dec x occurs in L. Then SR(T) ≤ length L (repeats in L are allowed).
--     Proof: induction on L. For the head w, either no x has dec x = w and the x-slice is zero, or the x-slice
--     (δ(x, x₀) · T x₀ y z) removes the row x₀ and the rest is supported on the tail.
--   * `slice-classes`: if cls : (x,y,z) ↦ ℕ takes values below K, up to entries where T vanishes, and each class piece below K
--     "T restricted to cls = q" has slice rank ≤ B, then SR(T) ≤ K·B (`slice-add` and induction on K).
-- Subadditivity is `Tensor.SliceRankSum.slice-add`. Slice rank: Tao, "A symmetric formulation of the Croot–Lev–Pach–Ellenberg–
-- Gijswijt capset bound" (2016); the support bound is the first step of Tao–Sawin, "Notes on the slice rank of tensors" (2016).
open import Algebra.Bundles using (Semiring)
module Tensor.SliceRankSupport {c ℓ} (R : Semiring c ℓ) where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; s≤s) renaming (_*_ to _*ℕ_)
open import Data.Nat.Properties using (_<?_; <-irrefl) renaming (_≟_ to _≟ℕ_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (any?) renaming (_≟_ to _≟ᶠ_)
open import Data.List.Base using (List; []; _∷_; length; replicate)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; map)
open import Data.Product.Base using (_,_; ∃; Σ; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; subst) renaming (refl to ≡refl; sym to ≡-sym; trans to ≡-trans)
open Semiring R renaming (Carrier to C)
open import Tensor.SliceRank R
open import Tensor.SliceRankSum R

------------------------------------------------------------------------
-- Decision-valued coefficients

keepIf keepNot : ∀ {P : Set} → Dec P → C → C
keepIf (yes _) t = t
keepIf (no _) t = 0#
keepNot (yes _) t = 0#
keepNot (no _) t = t

ind : ∀ {P : Set} → Dec P → C
ind (yes _) = 1#
ind (no _) = 0#

------------------------------------------------------------------------
-- Padding and congruence

slice-cong : ∀ {nx ny nz r} {T S : Tensor nx ny nz} → (∀ x y z → T x y z ≈ S x y z) → SliceRank≤ S r → SliceRank≤ T r
slice-cong e (ss , p) = ss , λ x y z → trans (e x y z) (p x y z)

zero-slices : ∀ {nx ny nz} k → SliceRank≤ {nx} {ny} {nz} (λ _ _ _ → 0#) k
zero-slices zero = [] , λ _ _ _ → refl
zero-slices (suc k) with zero-slices k
... | ss , p = sx (λ _ → 0#) (λ _ _ → 0#) ∷ ss ,
  λ x y z → sym (trans (+-cong (zeroˡ 0#) (sym (p x y z))) (+-identityˡ _))

slice-pad : ∀ {nx ny nz r r′} {T : Tensor nx ny nz} → r ≤ r′ → SliceRank≤ T r → SliceRank≤ T r′
slice-pad {r = r} {r′} le s with N.m≤n⇒∃[o]m+o≡n le
... | k , ≡refl = slice-cong (λ x y z → sym (+-identityʳ _)) (slice-add s (zero-slices k))

------------------------------------------------------------------------
-- Transposition of legs

swapXY : ∀ {nx ny nz} → Tensor nx ny nz → Tensor ny nx nz
swapXY T y x z = T x y z

swapXZ : ∀ {nx ny nz} → Tensor nx ny nz → Tensor nz ny nx
swapXZ T z y x = T x y z

swap-slice-XY : ∀ {nx ny nz} → Slice nx ny nz → Slice ny nx nz
swap-slice-XY (sx f g) = sy f g
swap-slice-XY (sy f g) = sx f g
swap-slice-XY (sz f g) = sz f (λ y x → g x y)

swap-slice-XZ : ∀ {nx ny nz} → Slice nx ny nz → Slice nz ny nx
swap-slice-XZ (sx f g) = sz f (λ z y → g y z)
swap-slice-XZ (sy f g) = sy f (λ z x → g x z)
swap-slice-XZ (sz f g) = sx f (λ y x → g x y)

swapXY-slice : ∀ {nx ny nz r} {T : Tensor nx ny nz} → SliceRank≤ T r → SliceRank≤ (swapXY T) r
swapXY-slice {T = T} (ss , p) = map swap-slice-XY ss , λ y x z → trans (p x y z) (sym (tot ss x y z))
  where
  tot : ∀ {r} (ss : Vec (Slice _ _ _) r) x y z → total (map swap-slice-XY ss) y x z ≈ total ss x y z
  tot [] x y z = refl
  tot (s ∷ ss) x y z = +-cong (reflexive (v s)) (tot ss x y z)
    where
    v : ∀ s → val (swap-slice-XY s) y x z ≡ val s x y z
    v (sx f g) = ≡refl
    v (sy f g) = ≡refl
    v (sz f g) = ≡refl

swapXZ-slice : ∀ {nx ny nz r} {T : Tensor nx ny nz} → SliceRank≤ T r → SliceRank≤ (swapXZ T) r
swapXZ-slice {T = T} (ss , p) = map swap-slice-XZ ss , λ z y x → trans (p x y z) (sym (tot ss x y z))
  where
  tot : ∀ {r} (ss : Vec (Slice _ _ _) r) x y z → total (map swap-slice-XZ ss) z y x ≈ total ss x y z
  tot [] x y z = refl
  tot (s ∷ ss) x y z = +-cong (reflexive (v s)) (tot ss x y z)
    where
    v : ∀ s → val (swap-slice-XZ s) z y x ≡ val s x y z
    v (sx f g) = ≡refl
    v (sy f g) = ≡refl
    v (sz f g) = ≡refl

------------------------------------------------------------------------
-- Support bound

module _ {W : Set} (_≟W_ : (a b : W) → Dec (a ≡ b)) where

  Rx : ∀ {nx ny nz} (dec : Fin nx → W) → (∀ {x x′} → dec x ≡ dec x′ → x ≡ x′) → (T : Tensor nx ny nz) (L : List W)
    → (∀ x → ¬ (dec x ∈ L) → ∀ y z → T x y z ≈ 0#) → SliceRank≤ T (length L)
  Rx dec inj T [] H = [] , λ x y z → H x (λ ()) y z
  Rx dec inj T (w ∷ L) H = go (any? (λ x → dec x ≟W w))
    where
    T′ : Tensor _ _ _
    T′ x y z = keepNot (dec x ≟W w) (T x y z)

    H′ : ∀ x → ¬ (dec x ∈ L) → ∀ y z → T′ x y z ≈ 0#
    H′ x nin y z with dec x ≟W w
    ... | yes _ = refl
    ... | no ne = H x (λ { (here eq) → ne eq ; (there m) → nin m }) y z

    rest = Rx dec inj T′ L H′

    go : Dec (∃ λ x → dec x ≡ w) → SliceRank≤ T (suc (length L))
    go (yes (x₀ , d₀)) = sx (λ x → ind (x ≟ᶠ x₀)) (λ y z → T x₀ y z) ∷ proj₁ rest , λ x y z →
      trans (split x y z) (+-cong refl (proj₂ rest x y z))
      where
      split : ∀ x y z → T x y z ≈ ind (x ≟ᶠ x₀) * T x₀ y z + T′ x y z
      split x y z with dec x ≟W w | x ≟ᶠ x₀
      ... | yes d | yes e = trans (reflexive (cong (λ u → T u y z) e))
        (sym (trans (+-cong (*-identityˡ _) refl) (+-identityʳ _)))
      ... | yes d | no ne = ⊥-elim (ne (inj (≡-trans d (≡-sym d₀))))
      ... | no nd | yes e = ⊥-elim (nd (≡-trans (cong dec e) d₀))
      ... | no nd | no ne = sym (trans (+-cong (zeroˡ _) refl) (+-identityˡ _))
    go (no n) = sx (λ _ → 0#) (λ _ _ → 0#) ∷ proj₁ rest , λ x y z →
      trans (split x y z) (+-cong refl (proj₂ rest x y z))
      where
      split : ∀ x y z → T x y z ≈ 0# * 0# + T′ x y z
      split x y z with dec x ≟W w
      ... | yes d = ⊥-elim (n (x , d))
      ... | no _ = sym (trans (+-cong (zeroˡ _) refl) (+-identityˡ _))

  Ry : ∀ {nx ny nz} (dec : Fin ny → W) → (∀ {y y′} → dec y ≡ dec y′ → y ≡ y′) → (T : Tensor nx ny nz) (L : List W)
    → (∀ y → ¬ (dec y ∈ L) → ∀ x z → T x y z ≈ 0#) → SliceRank≤ T (length L)
  Ry dec inj T L H = slice-cong (λ x y z → refl) (swapXY-slice (Rx dec inj (swapXY T) L (λ y n x z → H y n x z)))

  Rz : ∀ {nx ny nz} (dec : Fin nz → W) → (∀ {z z′} → dec z ≡ dec z′ → z ≡ z′) → (T : Tensor nx ny nz) (L : List W)
    → (∀ z → ¬ (dec z ∈ L) → ∀ x y → T x y z ≈ 0#) → SliceRank≤ T (length L)
  Rz dec inj T L H = slice-cong (λ x y z → refl) (swapXZ-slice (Rx dec inj (swapXZ T) L (λ z n y x → H z n x y)))

------------------------------------------------------------------------
-- Partition by a class function

private
  tri : ∀ {c K} (d₁ : Dec (c < K)) (d₂ : Dec (c ≡ K)) (d₃ : Dec (c < suc K)) (t : C)
    → keepIf d₃ t ≈ keepIf d₁ t + keepIf d₂ t
  tri (yes a) (yes b) _ t = ⊥-elim (<-irrefl b a)
  tri (yes a) (no _) (yes _) t = sym (+-identityʳ t)
  tri (yes a) (no _) (no n) t = ⊥-elim (n (N.m<n⇒m<1+n a))
  tri (no _) (yes _) (yes _) t = sym (+-identityˡ t)
  tri (no _) (yes b) (no n) t = ⊥-elim (n (subst (_< suc _) (≡-sym b) (N.n<1+n _)))
  tri (no a) (no b) (yes (s≤s le)) t = ⊥-elim (a (N.≤∧≢⇒< le b))
  tri (no _) (no _) (no _) t = sym (+-identityˡ 0#)

-- If every class piece of T has slice rank ≤ B, and T vanishes outside the classes below K, then SR(T) ≤ K·B.
slice-classes : ∀ {nx ny nz} (T : Tensor nx ny nz) (cls : Fin nx → Fin ny → Fin nz → ℕ) (K B : ℕ)
  → (∀ x y z → cls x y z < K ⊎ T x y z ≈ 0#)
  → (∀ q → q < K → SliceRank≤ (λ x y z → keepIf (cls x y z ≟ℕ q) (T x y z)) B)
  → SliceRank≤ T (K *ℕ B)
slice-classes {nx} {ny} {nz} T cls K B cover piece = slice-cong fin (below K N.≤-refl)
  where
  low : ℕ → Tensor nx ny nz
  low k x y z = keepIf (cls x y z <? k) (T x y z)

  below : ∀ k → k ≤ K → SliceRank≤ (low k) (k *ℕ B)
  below zero _ = slice-cong (λ x y z → low0 (cls x y z <? 0) (T x y z)) (zero-slices 0)
    where
    low0 : ∀ {c} (d : Dec (c < 0)) t → keepIf d t ≈ 0#
    low0 (yes ())
    low0 (no _) t = refl
  below (suc k) le = slice-cong (λ x y z → tri (cls x y z <? k) (cls x y z ≟ℕ k) (cls x y z <? suc k) (T x y z))
    (slice-pad (N.≤-reflexive (N.+-comm (k *ℕ B) B) ) (slice-add (below k (N.<⇒≤ le)) (piece k le)))

  fin : ∀ x y z → T x y z ≈ low K x y z
  fin x y z with cover x y z
  ... | inj₂ z0 = trans z0 (sym (lowz (cls x y z <? K) z0))
    where
    lowz : ∀ {c} (d : Dec (c < K)) {t} → t ≈ 0# → keepIf d t ≈ 0#
    lowz (yes _) h = h
    lowz (no _) h = refl
  ... | inj₁ lt = sym (yes-case (cls x y z <? K) lt)
    where
    yes-case : ∀ {c} (d : Dec (c < K)) → c < K → keepIf d (T x y z) ≈ T x y z
    yes-case (yes _) _ = refl
    yes-case (no n) l = ⊥-elim (n l)
