{-# OPTIONS --safe --without-K #-}
-- Type-counting upper bound for the slice rank of tensor powers, over any semiring.
--
-- Let T : Fin nx → Fin ny → Fin nz → C vanish outside an injectively enumerated support φ : Fin s → Fin nx × Fin ny × Fin nz.
-- The n-th tensor power `Tpow n` has indices X : Fin (nx ^ n) read as words `wenum n X` of length n over Fin nx,
-- and Tpow n X Y Z = ∏ᵢ T(Xᵢ, Yᵢ, Zᵢ). The triple of words (X, Y, Z) has a type: the count vector j ↦ #{i | (Xᵢ,Yᵢ,Zᵢ) = φ j}.
-- For a count vector c, let m_x c a = Σ_j c j · [π_x(φ j) = a] be its x-marginal, and likewise m_y, m_z.
--
--   Theorem `slice-rank-power≤`. If for every c with Σ c = n one of multinomial(m_x c), multinomial(m_y c), multinomial(m_z c)
--   is at most B, then SR(T^{⊗n}) ≤ (n+1)^s · B.
--
-- Proof. The type of (X,Y,Z) takes (n+1)^s values; the part of T^{⊗n} of a given type c is supported where the word X is a
-- permutation of the x-marginal type, so it is a sum of at most multinomial(m_x c) x-slices (`Rx`), and likewise for y and z.
-- `Wd` lists the words of a type class with multinomial many entries (`Wd-length`, `Wd-complete`). Summing over types is
-- `slice-classes`. No real numbers are involved: the usual form max_Q min_i exp(n H(Q_i)) follows by bounding multinomial
-- coefficients by exponentials of entropy.
-- Sources: the method of types, Csiszár–Körner, Information Theory (2nd ed., 2011), Ch. 2; slice rank, Tao–Sawin,
-- "Notes on the slice rank of tensors" (2016). The statement here is proved for any semiring, without entropy.
open import Algebra.Bundles using (Semiring)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Tensor.SliceRankTypes {c ℓ} (R : Semiring c ℓ) {nx ny nz s : ℕ}
  (φ : Fin s → Fin nx × Fin ny × Fin nz) (φ-inj : ∀ {i j} → φ i ≡ φ j → i ≡ j) where

open import Data.Nat.Base using (zero; suc; _+_; _≤_; _<_; _^_) renaming (_*_ to _*ℕ_)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ℕ_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (toℕ; fromℕ<)
open import Data.Fin.Properties using (_≟_; toℕ-injective; any?)
open import Data.Vec.Base using (Vec; []; _∷_; map; toList; lookup)
import Data.Vec.Properties as VP
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Base using (List; length; tabulate)
open import Data.List.Properties using () renaming (≡-dec to list-≡-dec)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_; ∃; proj₁; proj₂)
open import Data.Product.Properties using () renaming (≡-dec to ×-≡-dec)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≢_; refl; sym; trans; cong; cong₂; subst)
open Semiring R renaming (Carrier to C; refl to ≈refl; sym to ≈sym; trans to ≈trans)
open import Tensor.SliceRank R
open import Tensor.SliceRankSupport R
open import Tensor.SliceRankSum R
open import Arithmetic.MixedRadixGraph using (sum; sum-cong)
open import Arithmetic.Multinomial using (multinomial)
open import Arithmetic.TypeClassWords using (cnt; Wd; Wd-length; Wd-complete)
open import Word.Basis using (wix; wenum; wenum-wix; wix-wenum)

D : Set
D = Fin nx × Fin ny × Fin nz

_≟D_ : (a b : D) → _
_≟D_ = ×-≡-dec _≟_ (×-≡-dec _≟_ _≟_)

open import Arithmetic.SupportTypeCounts _≟D_ φ φ-inj

dec-inj : ∀ {a} n {X Y : Fin (a ^ n)} → toList (wenum n X) ≡ toList (wenum n Y) → X ≡ Y
dec-inj n {X} {Y} h = trans (sym (wix-wenum n X)) (trans (cong wix (trans (sym (VP.cast-is-id refl (wenum n X))) (VP.toList-injective refl _ _ h))) (wix-wenum n Y))

-- A tensor vanishing outside the support.
module _ (T : Tensor nx ny nz) (supp : ∀ a b c → (∀ j → φ j ≢ (a , b , c)) → T a b c ≈ 0#) where

  Tw : ∀ {n} → Vec D n → C
  Tw [] = 1#
  Tw ((a , b , c) ∷ ts) = T a b c * Tw ts

  trip : ∀ {n} → Vec (Fin nx) n → Vec (Fin ny) n → Vec (Fin nz) n → Vec D n
  trip [] [] [] = []
  trip (a ∷ u) (b ∷ v) (c ∷ w) = (a , b , c) ∷ trip u v w

  -- The n-th tensor power, with indices read as words.
  Tpow : ∀ n → Tensor (nx ^ n) (ny ^ n) (nz ^ n)
  Tpow n X Y Z = Tw (trip (wenum n X) (wenum n Y) (wenum n Z))

  Tw-zero : ∀ {n} (ts : Vec D n) → All InΦ ts ⊎ Tw ts ≈ 0#
  Tw-zero [] = inj₁ []
  Tw-zero ((a , b , c) ∷ ts) with any? (λ j → φ j ≟D (a , b , c))
  ... | no n = inj₂ (≈trans (*-congʳ (supp a b c (λ j e → n (j , e)))) (zeroˡ _))
  ... | yes p with Tw-zero ts
  ...   | inj₁ h = inj₁ (p ∷ h)
  ...   | inj₂ z = inj₂ (≈trans (*-congˡ z) (zeroʳ _))

  cls : ∀ n → Fin (nx ^ n) → Fin (ny ^ n) → Fin (nz ^ n) → ℕ
  cls n X Y Z = class (trip (wenum n X) (wenum n Y) (wenum n Z))

  piece-zero : ∀ {n} q (ts : Vec D n) → (All InΦ ts → class ts ≡ q → ⊥)
    → keepIf (class ts ≟ℕ q) (Tw ts) ≈ 0#
  piece-zero {n} q ts Q = go (class ts ≟ℕ q)
    where
    go : (d : Dec (class ts ≡ q)) → keepIf d (Tw ts) ≈ 0#
    go (no _) = ≈refl
    go (yes e) with Tw-zero ts
    ... | inj₁ h = ⊥-elim (Q h e)
    ... | inj₂ z = z

  marg : ∀ {a} → (D → Fin a) → (Fin s → ℕ) → Fin a → ℕ
  marg π c b = sum (λ j → c j *ℕ eqF (π (φ j)) b)

  module Piece n q (q<K : q < suc n ^ s) where
    cq : Fin s → ℕ
    cq j = toℕ (lookup (wenum {suc n} s (fromℕ< q<K)) j)

    member : ∀ {a} (π : D → Fin a) (ts : Vec D n) → All InΦ ts → class ts ≡ q → toList (map π ts) ∈ Wd (marg π cq)
    member π ts h e = Wd-complete (marg π cq) _ (λ b → trans (marginal-count π b ts h)
      (sum-cong (λ j → cong (_*ℕ eqF (π (φ j)) b) (class-eq ts q q<K e j))))

    outside : ∀ {a} (π : D → Fin a) (ts : Vec D n) → ¬ (toList (map π ts) ∈ Wd (marg π cq))
      → keepIf (class ts ≟ℕ q) (Tw ts) ≈ 0#
    outside π ts nin = piece-zero q ts (λ h e → nin (member π ts h e))

    wrong-sum : sum cq ≢ n → ∀ (ts : Vec D n) → keepIf (class ts ≟ℕ q) (Tw ts) ≈ 0#
    wrong-sum ne ts = piece-zero q ts (λ h e → ne (trans (sum-cong (λ j → sym (class-eq ts q q<K e j))) (counts-sum ts h)))

  trip-π₁ : ∀ {n} (u : Vec (Fin nx) n) v w → map proj₁ (trip u v w) ≡ u
  trip-π₁ [] [] [] = refl
  trip-π₁ (a ∷ u) (b ∷ v) (c ∷ w) = cong (a ∷_) (trip-π₁ u v w)

  trip-π₂ : ∀ {n} u (v : Vec (Fin ny) n) w → map (λ t → proj₁ (proj₂ t)) (trip u v w) ≡ v
  trip-π₂ [] [] [] = refl
  trip-π₂ (a ∷ u) (b ∷ v) (c ∷ w) = cong (b ∷_) (trip-π₂ u v w)

  trip-π₃ : ∀ {n} u v (w : Vec (Fin nz) n) → map (λ t → proj₂ (proj₂ t)) (trip u v w) ≡ w
  trip-π₃ [] [] [] = refl
  trip-π₃ (a ∷ u) (b ∷ v) (c ∷ w) = cong (c ∷_) (trip-π₃ u v w)


  π₁ : D → Fin nx
  π₁ t = proj₁ t
  π₂ : D → Fin ny
  π₂ t = proj₁ (proj₂ t)
  π₃ : D → Fin nz
  π₃ t = proj₂ (proj₂ t)

  module _ (n B : ℕ)
    (H : ∀ c → sum c ≡ n → multinomial (tabulate (marg π₁ c)) ≤ B ⊎ multinomial (tabulate (marg π₂ c)) ≤ B
                          ⊎ multinomial (tabulate (marg π₃ c)) ≤ B) where

    private
      PT : ℕ → Tensor (nx ^ n) (ny ^ n) (nz ^ n)
      PT q X Y Z = keepIf (cls n X Y Z ≟ℕ q) (Tpow n X Y Z)

    piece-bound : ∀ q → q < suc n ^ s → SliceRank≤ (PT q) B
    piece-bound q q<K = decide (sum cq ≟ℕ n)
      where
      open Piece n q q<K

      lenle : ∀ {a} (π : D → Fin a) → multinomial (tabulate (marg π cq)) ≤ B → length (Wd (marg π cq)) ≤ B
      lenle π le = subst (_≤ B) (sym (Wd-length (marg π cq))) le

      by-H : multinomial (tabulate (marg π₁ cq)) ≤ B ⊎ multinomial (tabulate (marg π₂ cq)) ≤ B
           ⊎ multinomial (tabulate (marg π₃ cq)) ≤ B → SliceRank≤ (PT q) B
      by-H (inj₁ le) = slice-pad (lenle π₁ le)
        (Rx (list-≡-dec _≟_) (λ X → toList (wenum n X)) (dec-inj n) (PT q) (Wd (marg π₁ cq))
          (λ X nin Y Z → outside π₁ (trip (wenum n X) (wenum n Y) (wenum n Z))
            (λ m → nin (subst (_∈ Wd (marg π₁ cq)) (cong toList (trip-π₁ (wenum n X) (wenum n Y) (wenum n Z))) m))))
      by-H (inj₂ (inj₁ le)) = slice-pad (lenle π₂ le)
        (Ry (list-≡-dec _≟_) (λ Y → toList (wenum n Y)) (dec-inj n) (PT q) (Wd (marg π₂ cq))
          (λ Y nin X Z → outside π₂ (trip (wenum n X) (wenum n Y) (wenum n Z))
            (λ m → nin (subst (_∈ Wd (marg π₂ cq)) (cong toList (trip-π₂ (wenum n X) (wenum n Y) (wenum n Z))) m))))
      by-H (inj₂ (inj₂ le)) = slice-pad (lenle π₃ le)
        (Rz (list-≡-dec _≟_) (λ Z → toList (wenum n Z)) (dec-inj n) (PT q) (Wd (marg π₃ cq))
          (λ Z nin X Y → outside π₃ (trip (wenum n X) (wenum n Y) (wenum n Z))
            (λ m → nin (subst (_∈ Wd (marg π₃ cq)) (cong toList (trip-π₃ (wenum n X) (wenum n Y) (wenum n Z))) m))))

      decide : Dec (sum cq ≡ n) → SliceRank≤ (PT q) B
      decide (no ne) = slice-cong (λ X Y Z → wrong-sum ne (trip (wenum n X) (wenum n Y) (wenum n Z))) (zero-slices B)
      decide (yes e) = by-H (H cq e)

    -- The type-counting bound.
    slice-rank-power≤ : SliceRank≤ (Tpow n) (suc n ^ s *ℕ B)
    slice-rank-power≤ = slice-classes (Tpow n) (cls n) (suc n ^ s) B
      (λ X Y Z → inj₁ (class< (trip (wenum n X) (wenum n Y) (wenum n Z)))) piece-bound
