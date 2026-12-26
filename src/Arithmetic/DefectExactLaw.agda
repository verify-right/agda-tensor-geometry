{-# OPTIONS --safe --without-K #-}
-- The exact defect law for one composable pair, without any composition structure.
--
--     target + corr ≡ outer + source        (δ(g∘f) + corr = δ g + δ f)
--
-- `ExactLaw target corr outer source` records the four lengths of one pair.  Its consequences (subadditivity,
-- additivity iff corr = 0) do not need composition.  Instances:
--   * `shtuka`        : `Arithmetic.ShtukaExact.Exact.exact`, for any saturation data;
--   * `diagonal`      : `Arithmetic.SaturationDefect.length-additive` (diagonal maps, corr = 0);
--   * `fromCalculus`  : every pair of a `Arithmetic.DefectCalculus.DefectCalculus`.
module Arithmetic.DefectExactLaw where

open import Data.Nat.Base using (ℕ; suc; _+_; _≤_)
open import Data.Nat.Primality using (Prime)
import Data.Nat.Properties as N
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.DefectCalculus using (DefectCalculus)
import Data.Integer.Properties as Z
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_)
open import Arithmetic.Saturation using (Split)
import Arithmetic.ShtukaExact as Shtuka
import Arithmetic.SaturationDefect as Sat

record ExactLaw (target corr outer source : ℕ) : Set where
  field exact : target + corr ≡ outer + source

  subadditive : target ≤ outer + source
  subadditive = PE.subst (target ≤_) exact (N.m≤m+n target corr)

  additive⇒zero : target ≡ outer + source → corr ≡ 0
  additive⇒zero e = N.+-cancelˡ-≡ target corr 0
    (PE.trans exact (PE.trans (PE.sym e) (PE.sym (N.+-identityʳ target))))

  zero⇒additive : corr ≡ 0 → target ≡ outer + source
  zero⇒additive z = PE.trans (PE.sym (N.+-identityʳ target)) (PE.trans (PE.cong (target +_) (PE.sym z)) exact)

open ExactLaw public

-- Zero correction: an additive defect is an exact law.
additive : ∀ {target outer source} → target ≡ outer + source → ExactLaw target 0 outer source
additive e = record { exact = PE.trans (N.+-identityʳ _) e }

-- Instance: the shtuka identity.
module _ {l m n r t} {A : Matrix m n} (v : Matrix l m)
    (s : Split A r) (u : Split (v · Split.J s) t)
    (q : ℕ) (prime : Prime (suc (suc q))) where
  private module E = Shtuka.Exact v s u q prime
  shtuka : ExactLaw E.target E.corr E.outer E.source
  shtuka = record { exact = E.exact }

-- Instance: diagonal maps, length defect (composition adds exponents).
diagonal : ∀ n a b → ExactLaw (Sat.length-defect n (λ i → a i + b i)) 0 (Sat.length-defect n a) (Sat.length-defect n b)
diagonal n a b = additive (Sat.length-additive n a b)

-- Instance: every pair of a defect calculus.
fromCalculus : ∀ {o h} {Obj : Set o} {_⇒_ : Obj → Obj → Set h} (D : DefectCalculus Obj _⇒_) →
  let open DefectCalculus D in ∀ {X Y Z} (g : Y ⇒ Z) (f : X ⇒ Y) → ExactLaw (δ (g ∘ f)) (corr g f) (δ g) (δ f)
fromCalculus D g f = record { exact = DefectCalculus.exact D g f }
