{-# OPTIONS --safe --without-K #-}
-- Euclidean lengths of rational vectors with values in an ordered domain K.
--
-- An `Embedding K` is a monotone ring homomorphism ι : ℚ → K that reflects 0.
-- `IsLen v a` says 0 ≤ a and a² = ι ‖v‖². The laws of Arithmetic.LengthLaws
-- (uniqueness, negation, Minkowski) and the hypotheses of
-- Arithmetic.LengthHomogeneity hold for every such K. The proof is the one of
-- Arithmetic.EuclidLength with K in place of ℚ: Cauchy–Schwarz from the
-- Lagrange identity in ℚ (transported by ι) and `sqrt-monotone` in K.
--
-- Instances: ℚ itself, and every level K[√d₁]…[√dₖ] of
-- Arithmetic.RadicalTowerOrder. Unlike Arithmetic.RadicalLength, the carrier
-- is not restricted to one adjoined root.
module Arithmetic.OrderedDomainLength where

open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.EuclidLength using (norm²; dot; lagrange)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws; neg)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; -_ to -ℚ_; _≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

record Embedding (K : OrderedDomain) : Set where
  open OrderedDomain K
  field
    ι      : ℚ → Carrier
    ι-0    : ι 0ℚ ≡ 0#
    ι-1    : ι 1ℚ ≡ 1#
    ι-+    : ∀ x y → ι (x +ℚ y) ≡ ι x + ι y
    ι-*    : ∀ x y → ι (x *ℚ y) ≡ ι x * ι y
    ι-≤    : ∀ {x y} → x ≤ℚ y → ι x ≤ ι y
    ι-inj0 : ∀ {x} → ι x ≡ 0# → x ≡ 0ℚ

module Lengths (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K
  open Lemmas K
  open Embedding E
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)
  private module QL = Lemmas ℚ-domain

  group : OrderedAbelianGroup lzero lzero
  group = record
    { Carrier = Carrier ; _≤_ = _≤_ ; _+_ = _+_ ; 0# = 0# ; -_ = -_
    ; +-assoc = +-assoc ; +-comm = +-comm ; +-identityˡ = +-identityˡ
    ; +-inverseʳ = +-inverseʳ ; ≤-reflexive = ≤-reflexive
    ; ≤-trans = ≤-trans ; ≤-antisym = ≤-antisym ; +-mono-≤ = +-mono-≤ }

  -- a is a length of v: a ≥ 0 and a² = ι ‖v‖².
  record IsLenK (v : Point) (a : Carrier) : Set where
    constructor mkLen
    field
      nonneg : 0# ≤ a
      square : a * a ≡ ι (norm² v)
  open IsLenK

  private
    ι-sq : ∀ x → ι (x *ℚ x) ≡ ι x * ι x
    ι-sq x = ι-* x x

    -- (ι ‖v‖²)(ι ‖w‖²) ≥ (ι v·w)²
    dot-sq : ∀ v w → ι (dot v w) * ι (dot v w) ≤ ι (norm² v) * ι (norm² w)
    dot-sq v@(x₁ , y₁) w@(x₂ , y₂) = ≤-trans (≤-reflexive (sym (ι-* (dot v w) (dot v w))))
      (≤-trans (ι-≤ rat) (≤-reflexive (ι-* (norm² v) (norm² w))))
      where
      rat : dot v w *ℚ dot v w ≤ℚ norm² v *ℚ norm² w
      rat = QL.nonneg-sub (Q.≤-trans (QL.square≥0 (x₁ *ℚ y₂ +ℚ -ℚ (x₂ *ℚ y₁))) (Q.≤-reflexive (sym (lagrange x₁ y₁ x₂ y₂))))

    sq-prod : ∀ a b → (a * b) * (a * b) ≡ (a * a) * (b * b)
    sq-prod = λ a b → solve 2 (λ a b → ((a :* b) :* (a :* b)) := ((a :* a) :* (b :* b))) refl a b

    cs-core : ∀ {v w a b} → IsLenK v a → IsLenK w b → 0# ≤ ι (dot v w) → ι (dot v w) ≤ a * b
    cs-core {v} {w} {a} {b} (mkLen na sa) (mkLen nb sb) h = sqrt-monotone h (mul⁺ na nb)
      (≤-trans (dot-sq v w)
        (≤-reflexive (trans (cong₂ _*_ (sym sa) (sym sb)) (sym (sq-prod a b)))))

    cauchy : ∀ {v w a b} → IsLenK v a → IsLenK w b → ι (dot v w) ≤ a * b
    cauchy {v} {w} A B with ≤-total (ι (dot v w)) 0#
    ... | inj₁ h = ≤-trans h (mul⁺ (nonneg A) (nonneg B))
    ... | inj₂ h = cs-core A B h

    norm²-add : ∀ v w → norm² (add v w) ≡ norm² v +ℚ norm² w +ℚ (dot v w +ℚ dot v w)
    norm²-add (x₁ , y₁) (x₂ , y₂) = go x₁ y₁ x₂ y₂
      where
      go : ∀ x₁ y₁ x₂ y₂ → (x₁ +ℚ x₂) *ℚ (x₁ +ℚ x₂) +ℚ (y₁ +ℚ y₂) *ℚ (y₁ +ℚ y₂)
        ≡ (x₁ *ℚ x₁ +ℚ y₁ *ℚ y₁) +ℚ (x₂ *ℚ x₂ +ℚ y₂ *ℚ y₂) +ℚ ((x₁ *ℚ x₂ +ℚ y₁ *ℚ y₂) +ℚ (x₁ *ℚ x₂ +ℚ y₁ *ℚ y₂))
      go = solve-∀

    expand : ∀ a b → (a + b) * (a + b) ≡ (a * a + b * b) + (a * b + a * b)
    expand = λ a b → solve 2 (λ a b → ((a :+ b) :* (a :+ b)) := (((a :* a) :+ (b :* b)) :+ ((a :* b) :+ (a :* b)))) refl a b

    mink : ∀ {v w a b c} → IsLenK v a → IsLenK w b → IsLenK (add v w) c → c ≤ a + b
    mink {v} {w} {a} {b} {c} A B C = sqrt-monotone (nonneg C) (add⁺ (nonneg A) (nonneg B))
      (≤-trans (≤-reflexive cc) (≤-trans (+-mono-≤ ≤-refl (+-mono-≤ (cauchy A B) (cauchy A B)))
        (≤-trans (+-mono-≤ (≤-reflexive (cong₂ _+_ (sym (square A)) (sym (square B)))) ≤-refl)
          (≤-reflexive (sym (expand a b))))))
      where
      cc : c * c ≡ ι (norm² v) + ι (norm² w) + (ι (dot v w) + ι (dot v w))
      cc = trans (square C) (trans (cong ι (norm²-add v w))
        (trans (ι-+ _ _) (cong₂ _+_ (ι-+ _ _) (ι-+ _ _))))

    uniq : ∀ {v a b} → IsLenK v a → IsLenK v b → a ≡ b
    uniq (mkLen na sa) (mkLen nb sb) = sq-eq-nonneg na nb (trans sa (sym sb))

    len-neg' : ∀ {v a} → IsLenK v a → IsLenK (neg v) a
    len-neg' {x , y} (mkLen na sa) = mkLen na (trans sa (cong ι (sym (n x y))))
      where
      n : ∀ x y → (-ℚ x) *ℚ (-ℚ x) +ℚ (-ℚ y) *ℚ (-ℚ y) ≡ x *ℚ x +ℚ y *ℚ y
      n = solve-∀

  -- Lengths in K satisfy the length laws.
  lengths : LengthLaws group
  lengths = record
    { IsLen = IsLenK
    ; len-nonneg = nonneg
    ; len-unique = uniq
    ; len-zero = mkLen ≤-refl (trans (*-zeroˡ 0#) (sym ι-0))
    ; len-neg = len-neg'
    ; len-triangle = mink }

  -- Scalar action of ℚ: t ⊙ a = ι t · a.
  scaling : Scaling group
  scaling = record
    { _⊙_ = λ t a → ι t * a
    ; ⊙-+ = λ x y a → trans (cong (_* a) (ι-+ x y)) (dist (ι x) (ι y) a)
    ; ⊙-one = λ a → trans (cong (_* a) ι-1) (proj₁ (IsCommutativeRing.*-identity isCommutativeRing) a) }
    where
    dist : ∀ x y a → (x + y) * a ≡ x * a + y * a
    dist = λ x y a → solve 3 (λ x y a → ((x :+ y) :* a) := ((x :* a) :+ (y :* a))) refl x y a

  -- ‖t v‖ = t ‖v‖ for t ≥ 0.
  homogeneous : Homogeneous group lengths scaling
  homogeneous = record { scale-len = scale-len' }
    where
    sq : ∀ t a → (t * a) * (t * a) ≡ (t * t) * (a * a)
    sq = λ t a → solve 2 (λ t a → ((t :* a) :* (t :* a)) := ((t :* t) :* (a :* a))) refl t a
    sq′ : ∀ t x y → (t *ℚ t) *ℚ (x *ℚ x +ℚ y *ℚ y) ≡ (t *ℚ x) *ℚ (t *ℚ x) +ℚ (t *ℚ y) *ℚ (t *ℚ y)
    sq′ = solve-∀
    scale-len' : ∀ {t v a} → 0ℚ ≤ℚ t → IsLenK v a → IsLenK (scale t v) (ι t * a)
    scale-len' {t} {x , y} 0≤t (mkLen na sa) = mkLen
      (mul⁺ (≤-trans (≤-reflexive (sym ι-0)) (ι-≤ 0≤t)) na)
      (trans (sq (ι t) _) (trans (cong₂ _*_ (sym (ι-* t t)) sa)
        (trans (sym (ι-* (t *ℚ t) (x *ℚ x +ℚ y *ℚ y))) (cong ι (sq′ t x y)))))
