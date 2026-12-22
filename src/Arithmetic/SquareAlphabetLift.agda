{-# OPTIONS --safe --without-K #-}
-- The wire price W q is at most price (square C), for every invertible q × q matrix C.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- `Arithmetic.SquareAlphabetPrice.Cost.Squares.lift` needs the comparison
--     W r ∙ W r ≤ price (square A) ∙ W (4r − 3)
-- at every size r and every matrix A with an entrywise inverse B.
-- `Arithmetic.SquareSingleAlphabet` proves it for the matrix C = Collapse.At.C of one
-- weight w on ℕ × ℕ.  Here A is padded to such a weight: outside the r × r corner both
-- entry and inverse are 1.  Then C h k ≈ A h k, so square C ≈ᵗ square A, and the
-- comparison transfers by `respect`.
--
-- The wire function is L n = W (n + 1), so `wire (n + 1) = W (n + 1)` by computation.
-- `wire-split` and `compare` are stated at r = n + 1, which `1 ≤ r` forces.
--
-- Derived here:  the padded weight, the comparison at every size, the entrywise
-- inverses `units` of the weights at q^k (from `Arithmetic.SquareAlphabet.units`),
-- the transfer of `split` to `wire`, and the lower bound `lifted`.
-- Interface fields, unchanged from SingleAlphabet:  the price laws (`kept`, `lower`,
-- `upper`, `shared`), `merge-lower`, `merge-upper`, `adj`, `split`, `diagonal-law`,
-- `split-zero`, `wire-bound`, Archimedean order, `group` of the charge, plus
--   as, sep, len   a separated alphabet of length 4q − 3 for each q = n + 1,
--   respect        the price is invariant under ≈ᵗ,
--   wgroup, mono, cancel   grouping, monotonicity and cancellation for L.
-- The fixed loss (`Wires.fixed-loss`) stays explicit inside `lift`.
open import Algebra.Bundles using (CommutativeMonoid; CommutativeRing)
open import Relation.Nullary using (¬_)
module Arithmetic.SquareAlphabetLift {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  {r ℓ} (R : CommutativeRing r ℓ)
  (one≉zero : let open CommutativeRing R using (1#; 0#) renaming (_≈_ to _≈ᴿ_)
              in ¬ (1# ≈ᴿ 0#))
  where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; toℕ; zero; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<; fromℕ<-toℕ; toℕ<n)
open import Data.List.Base using (List; length; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _∸_; _<_; _^_; s≤s; z≤n)
  renaming (_≤_ to _≤ⁿ_)
open import Data.Nat.Properties using (_<?_)
open import Data.Product.Base using (_,_) renaming (_×_ to _×ᵖ_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; subst) renaming (refl to ≡-refl; sym to ≡-sym; trans to ≡-trans)
import Data.Nat.Properties as N
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open import Arithmetic.LabelPower using (B)
open import Arithmetic.LinearOverhead M _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Archimedean; Grouping)
open import Arithmetic.SquareWeights R using (Weight; entry; inverse; *-inverse)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix)
open import Tensor.Finite (CommutativeRing.commutativeSemiring R) using (Tensor; _≈ᵗ_)
open import Tensor.Legwise using (module Ops)
open Ops (CommutativeRing.commutativeSemiring R) using (power; kron)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring R) using (Restricts)
open import Tensor.Zero (CommutativeRing.commutativeSemiring R) using (IsZero)
open import Arithmetic.CopyRestriction (CommutativeRing.commutativeSemiring R) using (⟨_⟩⊗_)
open import Arithmetic.SquareAlphabet (CommutativeRing.commutativeSemiring R)
  using (square; weights; units)
open import Arithmetic.SquareStar (CommutativeRing.semiring R) using (centre)
open import Arithmetic.SquareDiagonalPairs (CommutativeRing.commutativeSemiring R)
  using (pairₐ; pairᵦ)
open import Arithmetic.SquareRadialPrice (CommutativeRing.commutativeSemiring R) one≉zero
  using (shape5; zip5)
open import Arithmetic.SquarePriceTransport (CommutativeRing.commutativeSemiring R)
  using (module Placed)
import Arithmetic.SquareStarOrder (CommutativeRing.commutativeSemiring R) as Order
import Arithmetic.SquareActionCollapse R as Collapse
import Arithmetic.SquareSourcePrice (CommutativeRing.commutativeSemiring R) one≉zero as Source
import Arithmetic.SquareSingleAlphabet M _≤_ ≤-reflexive ≤-trans ∙-mono R one≉zero as SA
import Arithmetic.SquareValue M _≤_ ≤-reflexive ≤-trans ∙-mono as V
import Arithmetic.SquareAlphabetPrice M _≤_ ≤-reflexive ≤-trans ∙-mono as AP

private
  module K = CommutativeRing R

------------------------------------------------------------------------
-- Padding a matrix with entrywise inverse to a weight on ℕ × ℕ.

pad : ∀ {q} → (Fin q → Fin q → K.Carrier) → ℕ ×ᵖ ℕ → K.Carrier
pad {q} A (i , j) with i <? q | j <? q
... | yes p | yes p′ = A (fromℕ< p) (fromℕ< p′)
... | _ | _ = K.1#

-- The padded weight of a matrix and its entrywise inverse.
padWeight : ∀ {q} (A Bm : Matrix q q) → (∀ i j → A i j K.* Bm i j K.≈ K.1#) →
  Weight (ℕ ×ᵖ ℕ)
padWeight {q} A Bm inv = record
  { entry = pad A ; inverse = pad Bm ; *-inverse = ok }
  where
  ok : ∀ l → pad A l K.* pad Bm l K.≈ K.1#
  ok (i , j) with i <? q | j <? q
  ... | yes p | yes p′ = inv (fromℕ< p) (fromℕ< p′)
  ... | yes _ | no _ = K.*-identityˡ _
  ... | no _ | _ = K.*-identityˡ _

-- Padding does not change entries inside the matrix.
pad-entry : ∀ {q} (A : Matrix q q) (h k : Fin q) →
  pad A (toℕ h , toℕ k) K.≈ A h k
pad-entry {q} A h k with toℕ h <? q | toℕ k <? q
... | yes p | yes p′ = K.reflexive (cong₂′ (fromℕ<-toℕ h p) (fromℕ<-toℕ k p′))
  where
  cong₂′ : ∀ {a b c d} → a ≡ c → b ≡ d → A a b ≡ A c d
  cong₂′ ≡-refl ≡-refl = ≡-refl
... | no ¬p | _ = ⊥-elim (¬p (toℕ<n h))
... | yes _ | no ¬p′ = ⊥-elim (¬p′ (toℕ<n k))

-- square of a matrix agrees with square of its padded copy, entrywise.
private
  square-pad : ∀ {q} (A : Matrix q q) (C : Matrix q q) →
    (∀ h k → C h k K.≈ A h k) → square C ≈ᵗ square A
  square-pad A C eq (a , a′ , b , b′ , tt) =
    K.*-cong K.refl (K.*-cong K.refl (eq a b))
    where open import Data.Unit.Base using (tt)

-- 4q − 3 = 4n + 1 and its consequences for the alphabet of length 4q − 3.
-- (SquareSingleAlphabet.four-q-minus-3)
open SA using (four-q-minus-3)

private
  fix : ∀ n → suc (4 * suc n ∸ 3 ∸ 1) ≡ 4 * suc n ∸ 3
  fix n = ≡-trans (cong (λ t → suc (t ∸ 1)) (four-q-minus-3 n)) (≡-sym (four-q-minus-3 n))

private
  ≤-refl : ∀ {x} → x ≤ x
  ≤-refl = ≤-reflexive refl

module Prices
  (arch : Archimedean)
  (charge : ℕ → Carrier)
  (group : Grouping charge)
  (floor : ε ≤ charge 0)
  (price : ∀ {ds} → Tensor ds → Carrier)
  (kept : ∀ {ds es} {S : Tensor ds} {T : Tensor es} →
     Restricts S T → ¬ IsZero T → price T ≤ price S)
  (lower : ∀ {ds} (T : Tensor ds) k → ¬ IsZero (power T (suc k)) →
     (suc k × price T) ≤ price (power T (suc k)))
  (upper : ∀ {ds} (T : Tensor ds) k →
     price (power T (suc k)) ≤ (suc k × price T))
  (shared : ∀ {e es} (T : Tensor (e ∷ es)) n →
     price (⟨ (suc n) ^ length es ⟩⊗ T) ≤ (price T ∙ charge (B (length es) n)))
  (respect : ∀ {ds} {S T : Tensor ds} → S ≈ᵗ T → price S ≤ price T)
  where

  private module PR = SA.Prices arch charge group floor price kept lower upper shared

  module At
    (merge-lower : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)) is js →
      ¬ (S is K.≈ K.0#) → ¬ (T js K.≈ K.0#) → ∀ y →
      (PR.placed y S ∙ PR.placed y T) ≤ PR.placed y (kron zip5 S T))
    (merge-upper : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)) is js →
      ¬ (S is K.≈ K.0#) → ¬ (T js K.≈ K.0#) → ∀ y →
      PR.placed y (kron zip5 S T) ≤ (PR.placed y S ∙ PR.placed y T))
    (adj : Placed.Adjoin _≤_ (≤-refl) ≤-trans PR.placed)
    (W : ℕ → Carrier)
    (split : ∀ m n → 1 ≤ⁿ m → 1 ≤ⁿ n → (W m ∙ W n) ≤ W (m * n))
    (diagonal-law : ∀ q → Fin q →
      W (q * q) ≤ (PR.placed (Order.At.sitesLast q) (pairₐ q) ∙
                   PR.placed (Order.At.sitesLast q) (pairᵦ q)))
    (as : ℕ → List K.Carrier) (sep : ∀ n → Sep (as n))
    (len : ∀ n → length (as n) ≡ 4 * suc n ∸ 3)
    (split-zero : ∀ x y → x K.* y K.≈ K.0# → (x K.≈ K.0#) ⊎ (y K.≈ K.0#))
    where

    -- The price of the four unit wires of the source on 4q − 3 letters, at the
    -- placement (a, a′, b, b′, O).
    private module SP n = Source.At (suc n) (length (as n))

    wire-charge : ℕ → Carrier
    wire-charge n =
      PR.placed (Order.At.sitesLast (length (as n))) (SP.wire₁ n) ∙
      (PR.placed (Order.At.sitesLast (length (as n))) (SP.wire₂ n) ∙
      (PR.placed (Order.At.sitesLast (length (as n))) (SP.wire₃ n) ∙
       PR.placed (Order.At.sitesLast (length (as n))) (SP.wire₄ n)))

    -- The alphabet of length 4n + 1: the two positions used by `At`.
    private
      len′ : ∀ n → suc (4 * n) ≡ length (as n)
      len′ n = ≡-sym (≡-trans (len n) (four-q-minus-3 n))

      enough : ∀ n → 4 * n < length (as n)
      enough n = subst (4 * n <_) (len′ n) N.≤-refl

      two<L : ∀ n → 2 * n < length (as n)
      two<L n = N.<-≤-trans (s≤s (N.*-monoˡ-≤ n {2} {4} (s≤s (s≤s z≤n)))) (N.≤-reflexive (len′ n))

      rr : ∀ n → Fin (length (as n))
      rr n = fromℕ< (two<L n)

      er : ∀ n → toℕ (rr n) ≡ 2 * n
      er n = toℕ-fromℕ< (two<L n)

    module Compare (wire-bound : ∀ n → wire-charge n ≤ W (length (as n))) where

      -- The comparison at q = n + 1 for any matrix with entrywise inverse.
      compare : ∀ n (A Bm : Matrix (suc n) (suc n)) →
        (∀ i j → A i j K.* Bm i j K.≈ K.1#) →
        (W (suc n) ∙ W (suc n)) ≤ (price (square A) ∙ W (4 * suc n ∸ 3))
      compare n A Bm inv = ≤-trans single
        (∙-mono (respect (square-pad A (Collapse.At.C (as n) (sep n) n (rr n) (er n) (enough n) w) pad-C)) (≤-refl))
        where
        w = padWeight A Bm inv
        pad-C : ∀ h k → pad A (toℕ h , toℕ k) K.≈ A h k
        pad-C = pad-entry A
        z₀ : Fin (suc n)
        z₀ = zero
        nz : ¬ (pad A (toℕ z₀ , toℕ z₀) K.≈ K.0#)
        nz z = one≉zero (K.trans (K.sym (inv z₀ z₀))
          (K.trans (K.*-cong (K.trans (K.sym (pad-entry A z₀ z₀)) z) K.refl)
            (K.zeroˡ _)))
        module S = PR.At merge-lower merge-upper adj W split diagonal-law
          (as n) (sep n) n (rr n) (er n) (enough n) w split-zero z₀ z₀ nz (len n)
        single = S.Wires.single-alphabet (wire-bound n)

      -- The wire function L n = W (n + 1), with grouping, monotonicity and cancellation.
      module Lifted
        (wgroup : Grouping (λ k → W (suc k)))
        (mono : ∀ {i j} → i ≤ⁿ j → W (suc i) ≤ W (suc j))
        (cancel : ∀ {a b d} → (a ∙ d) ≤ (b ∙ d) → a ≤ b)
        where

        private
          module Cost = AP.Cost (λ k → W (suc k)) wgroup mono arch cancel
          module Sq = Cost.Squares (CommutativeRing.commutativeSemiring R)

        -- `split` for the wire function.
        wire-split : ∀ m n → 1 ≤ⁿ m → 1 ≤ⁿ n →
          (Cost.wire m ∙ Cost.wire n) ≤ Cost.wire (m * n)
        wire-split (suc m) (suc n) _ _ = split (suc m) (suc n) (s≤s z≤n) (s≤s z≤n)

        -- Comparison at every size, in the form `lift` consumes.
        wire-compare : ∀ {q} → 1 ≤ⁿ q → (A Bm : Matrix q q) →
          (∀ i j → A i j K.* Bm i j K.≈ K.1#) →
          (Cost.wire q ∙ Cost.wire q) ≤ (price (square A) ∙ Cost.wire (4 * q ∸ 3))
        wire-compare (s≤s {_} {n} _) A Bm inv =
          subst (λ t → (W (suc n) ∙ W (suc n)) ≤ (price (square A) ∙ W t))
            (≡-sym (fix n)) (compare n A Bm inv)

        -- Powers q^k have 1 ≤ q^k, so every weights C (k + 1) has the entrywise inverse
        -- `units C D inv (k + 1)`, and `lift` applies at each q^(k+1).
        lifted : ∀ n (C D : Matrix (suc n) (suc n)) →
          (∀ i j → C i j K.* D i j K.≈ K.1#) → W (suc n) ≤ price (square C)
        lifted n C D inv = Sq.lift price respect upper wire-compare (s≤s z≤n) C D inv
          (λ i → growth′ i)
          where
          growth′ : ∀ i → (suc i × W (suc n)) ≤ Cost.wire (suc n ^ suc i)
          growth′ = V.Value.growth (λ k → W (suc k)) wgroup mono arch cancel
            (CommutativeRing.commutativeSemiring R) wire-split (suc n) (s≤s z≤n)
