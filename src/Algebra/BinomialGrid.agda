{-# OPTIONS --safe --without-K #-}
-- A single power comparison suffices. The polynomial alternative
-- either builds a positive catalyst or returns a rational test point.
-- BinomialMargin excludes the latter for every positive denominator.
module Algebra.BinomialGrid where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; pow; natCast)
open import Algebra.BinomialBlock using (cost; window; doubled-active)
open import Algebra.PolyCertAlternative using (alternative)
open import Algebra.PolyCertCompile using (val)
open import Algebra.PolyCertInterval using (Expr; var; lit; _⊞_; _⊠_; num; den)
open import Algebra.PolyCertSearch using (Point; point)
open import Algebra.PolyCertCorner using (Fits; Row)
open import Arithmetic.BinomialMargin using (exclude)
open import Data.Nat.Base using (ℕ; suc; zero; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Base as Nat
import Data.Vec.Base
import Data.Nat.Properties as N
open import Data.Fin.Base as F using (Fin)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.Core using (Rel)
import Relation.Binary.PropositionalEquality.Core as P

raise : ∀ {I : Set} → Expr I → ℕ → Expr I
raise e zero = lit 1
raise e (suc n) = e ⊠ raise e n

private module Numeric where
  open import Data.Nat.Base using (_+_; _*_; _^_)

  x : Expr (Fin 1)
  x = var F.zero

  source target : ℕ → Expr (Fin 1)
  source n = lit 2 ⊠ raise (lit 2 ⊞ x) n
  target n = raise (x ⊠ x) n

  row : ℕ → ℕ → Row (Fin 1)
  row k B = lit (2 ^ k * B) , raise x k

  den-raise : ∀ {I : Set} b (e : Expr I) n → den b (raise e n) P.≡ den b e ^ n
  den-raise b e zero = P.refl
  den-raise b e (suc n) = P.cong (den b e *_) (den-raise b e n)

  num-raise : ∀ {I : Set} b t (e : Expr I) n → num b t (raise e n) P.≡ num b t e ^ n
  num-raise b t e zero = P.refl
  num-raise b t e (suc n) = P.cong (num b t e *_) (num-raise b t e n)

  impossible : ∀ b t n j B → 1 ≤ b → B < 2 ^ j →
    Fits 2 b t (target n , source n) → Fits 2 b t (row (2 * (n * (2 * j))) B) → ⊥
  impossible b t n j B bp budget q r = exclude b (t F.zero) n j B bp budget r′ q′
    where
    k = 2 * (n * (2 * j))
    T = t F.zero
    r′ : 2 * (1 * T ^ k) ≤ 2 * (b ^ k * (2 ^ k * B)) + b ^ k * 1
    r′ = P.subst₂ (λ d v → 2 * (1 * v) ≤ 2 * (d * (2 ^ k * B)) + d * 1)
      (den-raise b x k) (num-raise b t x k) r
    q′ : 2 * ((b * b) ^ n * (2 * ((2 * b + T) ^ n))) ≤
      2 * ((1 * b ^ n) * ((T * T) ^ n)) + (1 * b ^ n) * ((b * b) ^ n)
    q′ = P.subst₂ (λ d v → 2 * ((b * b) ^ n * (2 * v)) ≤
        2 * ((1 * d) * ((T * T) ^ n)) + (1 * d) * ((b * b) ^ n))
      (P.trans (den-raise b (lit 2 ⊞ x) n) (P.cong (_^ n) (N.*-identityˡ b)))
      (P.trans (num-raise b t (lit 2 ⊞ x) n) (P.cong (_^ n)
        (P.cong₂ _+_ (N.*-comm b 2) (N.*-identityˡ T))))
      (P.subst₂ (λ d v → 2 * (d * num b t (source n)) ≤
        2 * (den b (source n) * v) + den b (source n) * d)
        (den-raise b (x ⊠ x) n) (num-raise b t (x ⊠ x) n) q)

open Numeric
module _ {c ℓ} (R : CommutativeSemiring c ℓ) {I : Set}
    (ρ : I → CommutativeSemiring.Carrier R) where
  open CommutativeSemiring R
  val-raise : ∀ e n → val R ρ (raise e n) ≈ pow R (val R ρ e) n
  val-raise e zero = +-identityʳ 1#
  val-raise e (suc n) = *-congˡ (val-raise e n)

module _ {c ℓ p} (R : CommutativeSemiring c ℓ)
    {_≲_ : Rel (CommutativeSemiring.Carrier R) p}
    (S : IsStrassenPreorder R _≲_) (least : ∀ a → CommutativeSemiring.0# R ≲ a)
    (X : CommutativeSemiring.Carrier R) (active : CommutativeSemiring.1# R ≲ X) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  private
    nat = natCast R
    pw = pow R
    two = nat 2
    ρ : Fin 1 → Carrier
    ρ _ = X
    v = val R ρ
    Result : ℕ → _
    Result n = ∃ λ K → (1# ≲ K) × ((pw (X * X) n * K) ≲ ((two * pw (two + X) n) * K))

  single-row : ∀ n j B → B < 2 Nat.^ j →
    let k = 2 Nat.* (n Nat.* (2 Nat.* j)) in
    pw X k ≲ nat (2 Nat.^ k Nat.* B) → Result n
  single-row n j B le proof = conclude (alternative R S ρ least 2 M (s≤s z≤n)
    (s≤s z≤n) (λ _ → active) (λ _ → high) (row k B ∷ [])
    (valid ∷ []) (source n) (target n)
    (≲-trans (doubled-active R S least X n) (≲-reflexive (sym source-ok))))
    where
    k = 2 Nat.* (n Nat.* (2 Nat.* j))
    M = suc (proj₁ (bounded X))
    high : X ≲ nat M
    high = ≲-trans (proj₂ (bounded X)) (natCast-monotone (N.n≤1+n (proj₁ (bounded X))))
    valid : v (raise x k) ≲ nat (2 Nat.^ k Nat.* B)
    valid = ≲-trans (≲-reflexive (val-raise R ρ x k)) proof
    source-ok : v (source n) ≈ (two * pw (two + X) n)
    source-ok = *-congˡ (val-raise R ρ (lit 2 ⊞ x) n)
    conclude : Point 2 M ((target n , source n) ∷ row k B ∷ []) ⊎
      (∃ λ K → (1# ≲ K) × ((v (target n) * K) ≲ (v (source n) * K))) → Result n
    conclude (inj₁ (point b bp _ ts _ _ (q ∷ r ∷ []))) =
      ⊥-elim (impossible b (Data.Vec.Base.lookup ts) n j B bp le q r)
    conclude (inj₂ (K , kp , h)) = K , kp ,
      ≲-trans (≲-reflexive (*-congʳ (sym (val-raise R ρ (x ⊠ x) n))))
        (≲-trans h (≲-reflexive (*-congʳ source-ok)))

  grid-block : ∀ h → (∀ i → pw X i ≲ nat (2 Nat.^ i Nat.* cost h i)) → ∀ n → Result n
  grid-block h rows n = use (window n h)
    where
    use : (∃ λ j → 1 ≤ j × cost h (2 Nat.* (n Nat.* (2 Nat.* j))) < 2 Nat.^ j) → Result n
    use (j , _ , le) = single-row n j (cost h k) le (rows k)
      where k = 2 Nat.* (n Nat.* (2 Nat.* j))
