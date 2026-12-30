{-# OPTIONS --safe --without-K #-}
-- Delete a positive natural multiple of the target in a catalytic comparison.
--
-- Assume 0 is least. For L ≥ 1, `nat-mul L y` is y + tail, and y + tail ≳ y
-- because tail ≳ 0. The catalyst already present in Cat x (nat-mul L y) therefore
-- witnesses Cat x y. If that source is P^(n+1), the target is Q^(n+1) and P is
-- nonzero, `CatalyticSum.root` returns Cat P Q.
-- L = 0 does not delete: on ℕ, Cat 1 0 holds and Cat 1 2 does not.
-- Without a root presentation Cat (P^N) y does not give Cat P y. On ℕ,
-- Cat (2²) (1·4) holds and Cat 2 4 does not.
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)
open import Level using (_⊔_)

module Algebra.CatalyticDelete {c ℓ p} (R : CommutativeSemiring c ℓ)
  (_≳_ : Rel (CommutativeSemiring.Carrier R) p) where

open CommutativeSemiring R
open import Algebra.CatalyticOrder R _≳_
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_×_; _,_)

module _ (M : Monotone) (zero-least : ∀ a → a ≳ 0#)
         (NZ : Carrier → Set (c ⊔ ℓ ⊔ p))
         (one : NZ 1#) (mul : ∀ {a b} → NZ a → NZ b → NZ (a * b))
         (add : ∀ {a b} → NZ a → NZ (a + b)) where

  open Monotone M
  open Nonzero M NZ one mul add
  open import Algebra.CatalyticSumList R _≳_ using (nat-mul)
  open import Algebra.CatalyticSum R _≳_ using (root)
  natMul = nat-mul M NZ one mul add
  rootAt = root M NZ one mul add

  private
    -- y + tail ≳ y + 0 ≈ y.
    sum≳ : ∀ y n → (y + natMul n y) ≳ y
    sum≳ y n = chain (+-monoʳ y (zero-least (natMul n y))) (incl (+-identityʳ y))

    cat-≈ʳ : ∀ {x y y′} → y ≈ y′ → Cat x y → Cat x y′
    cat-≈ʳ eq (k , nz , h) = k , nz , chain h (incl (*-cong eq refl))

  -- L = suc n. The catalyst is the one supplied by the hypothesis.
  delete-target : ∀ {x y} n → Cat x (natMul (suc n) y) → Cat x y
  delete-target n (k , nz , h) = k , nz , chain h (*-monoˡ M k (sum≳ _ n))

  -- P ≳ 1# is the nonzero hypothesis when NZ x is x ≳ 1#.
  delete-root : ∀ {P Q y} n L → NZ P → y ≈ pow Q (suc n)
              → Cat (pow P (suc n)) (natMul (suc L) y) → Cat P Q
  delete-root n L nzP eq h = rootAt _ _ n nzP (cat-≈ʳ eq (delete-target L h))

-- The order is ≥ on ℕ, so 0 is least: x ≥ℕ y means y ≤ x.
-- Names are qualified so they do not clash with the semiring parameter.
module ℕDelete where
  open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_; _+_; _*_; z≤n; s≤s)
  open import Data.Nat.Properties as NP using (+-*-commutativeSemiring)
  open import Data.Empty using (⊥-elim)
  open import Data.Product.Base using (_×_; _,_)
  open import Relation.Nullary.Negation.Core using (¬_)
  open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; refl; sym; trans; cong)

  ℕR = +-*-commutativeSemiring
  oneℕ : ℕ
  oneℕ = 1

  infix 4 _≥ℕ_
  _≥ℕ_ : Rel ℕ _
  x ≥ℕ y = y ℕ.≤ x

  import Algebra.CatalyticOrder as CO
  module O = CO ℕR _≥ℕ_

  M : O.Monotone
  M = record
    { incl    = λ eq → NP.≤-reflexive (≡.sym eq)
    ; chain   = λ p q → NP.≤-trans q p
    ; +-monoʳ = λ a le → NP.+-monoʳ-≤ a le
    ; *-monoʳ = λ a le → NP.*-monoʳ-≤ a le
    }

  NZ : ℕ → Set
  NZ n = oneℕ ℕ.≤ n

  oneNZ : NZ oneℕ
  oneNZ = s≤s z≤n

  mulNZ : ∀ {a b} → NZ a → NZ b → NZ (a ℕ.* b)
  mulNZ {suc _} {suc _} _ _ = s≤s z≤n

  addNZ : ∀ {a b} → NZ a → NZ (a ℕ.+ b)
  addNZ {suc _} {_} _ = s≤s z≤n

  module Catℕ = O.Nonzero M NZ oneNZ mulNZ addNZ
  open Catℕ using (Cat; cat-refl)
  open import Algebra.CatalyticSumList ℕR _≥ℕ_ using (nat-mul)
  natMulℕ = nat-mul M NZ oneNZ mulNZ addNZ

  private
    two* : ∀ k → 2 ℕ.* k ≡ k ℕ.+ k
    two* k = ≡.trans (NP.*-comm 2 k) (≡.trans (NP.*-suc k 1) (≡.cong (k ℕ.+_) (NP.*-identityʳ k)))

    four* : ∀ k → 4 ℕ.* k ≡ 2 ℕ.* (2 ℕ.* k)
    four* k = NP.*-assoc 2 2 k

  ¬cat-1-2 : ¬ Cat oneℕ 2
  ¬cat-1-2 (suc k , _ , h) = NP.1+n≰n (NP.≤-trans (cancel h) z≤n)
    where
    cancel : (2 ℕ.* suc k) ℕ.≤ (oneℕ ℕ.* suc k) → suc k ℕ.≤ 0
    cancel h = NP.+-cancelˡ-≤ (suc k) (suc k) 0
      (NP.≤-trans (NP.≤-reflexive (≡.sym (two* (suc k))))
        (NP.≤-trans h (NP.≤-reflexive (≡.trans (NP.*-identityˡ (suc k)) (≡.sym (NP.+-identityʳ (suc k)))))))

  cat-1-0 : Cat oneℕ 0
  cat-1-0 = oneℕ , s≤s z≤n , z≤n

  -- nat-mul 0 2 is 0. Cat 1 0 does not give Cat 1 2.
  zero-multiple-fails : Cat oneℕ (natMulℕ 0 2) × ¬ Cat oneℕ 2
  zero-multiple-fails = cat-1-0 , ¬cat-1-2

  -- 2² = 4, so reflexivity is Cat (2²) (1·4). It is not Cat 2 4.
  has-power : Cat (O.pow 2 2) (natMulℕ 1 4)
  has-power = cat-refl {x = O.pow 2 2}

  ¬cat-2-4 : ¬ Cat 2 4
  ¬cat-2-4 (suc k , _ , h) = NP.1+n≰n (NP.≤-trans (k≤0 h) z≤n)
    where
    m≤0 : ∀ m → (2 ℕ.* m) ℕ.≤ m → m ℕ.≤ 0
    m≤0 m h = NP.+-cancelˡ-≤ m m 0
      (NP.≤-trans (NP.≤-reflexive (≡.sym (two* m)))
        (NP.≤-trans h (NP.≤-reflexive (≡.sym (NP.+-identityʳ m)))))
    k≤0 : (4 ℕ.* suc k) ℕ.≤ (2 ℕ.* suc k) → suc k ℕ.≤ 0
    k≤0 h = NP.≤-trans
      (NP.≤-trans (NP.m≤m+n (suc k) (suc k)) (NP.≤-reflexive (≡.sym (two* (suc k)))))
      (m≤0 (2 ℕ.* suc k) (NP.≤-trans (NP.≤-reflexive (≡.sym (four* (suc k)))) h))

  no-raw-root : Cat (O.pow 2 2) (natMulℕ 1 4) × ¬ Cat 2 4
  no-raw-root = has-power , ¬cat-2-4
