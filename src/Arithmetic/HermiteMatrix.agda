{-# OPTIONS --safe --without-K #-}
-- The Hermite jet matrix on a grid of nodes with common multiplicity r, and its two-sided inverse.
-- Nodes a₀, …, a_{s−1} (pairwise differences units), multiplicity r, d = s·r. Rows are pairs (i, j) with j < r flattened by
-- `Data.Fin.remQuot`; columns are the monomials Xᵏ, k < d. The entry is the j-th Taylor coefficient of Xᵏ at aᵢ,
--     J (i,j) k = coeff (taylor aᵢ Xᵏ) j      (= C(k,j) aᵢ^(k−j), the Hasse derivative),
-- so (J c)(i,j) is the j-th Hasse derivative of the polynomial with coefficient vector c at aᵢ (`Polynomial.TabulateTaylor`).
--   * J·N = I: columns of N come from `Arithmetic.HermiteInterpolation.hermite-jobs`;
--   * J is injective: `Polynomial.JetVanishing.zero-of-jets`;
--   * hence N·J = I (`Arithmetic.SquareInverse.right⇒left`) and the n-fold tensor map is invertible (`act-iso`).
-- With r = 1 this is `Arithmetic.VandermondeInverse`.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Arithmetic.HermiteMatrix {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

open import Polynomial.ListRing.Propositional isRing using (Ring; Poly; coeff; _+ₚ_; _≈ₚ_; eval)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; remQuot; combine; fromℕ<)
import Data.List.Relation.Unary.All as All
import Data.Fin.Properties as FP
open import Polynomial.UnitNodeVanishing Ring using (Lt)
open import Polynomial.ListRing Ring using (at)
open import Arithmetic.VandermondeInverse Ring using (coeff-tabulate; Lt-tabulate; sub-zero; tabulate-coeff)
open import Polynomial.UnitNodeInterpolation Ring using (Unit-flip)
open import Data.List.Base using (List; []; _∷_; length; map; lookup; tabulate)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as ≡
open import Relation.Binary.PropositionalEquality using (_≡_)
open CommutativeRing Ring using (_+_; _*_; 0#; -_)
open import Polynomial.ListTaylor Ring using (taylor; pow; plus; compose-cong)
open import Polynomial.ListRing Ring using (X)
import Polynomial.TabulateTaylor Ring as TT
import Polynomial.JetVanishing Ring as JV
import Arithmetic.HermiteInterpolation isRing as H
open import Matrix.Base (CommutativeRing.semiring Ring) using (Matrix; sum; _·_; I; _≋_)
open import Arithmetic.SquareInverse (CommutativeRing.commutativeSemiring Ring) using (right⇒left)
open import Arithmetic.TensorInterpolation (CommutativeRing.commutativeSemiring Ring) using (uniform; act-iso)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Ring) using (Tensor; _≈ᵗ_; act)
import Data.List.Base as List

module _ (as : List A) (r : ℕ) (sep : JV.SepM (map (λ a → a , r) as)) where

  s = length as
  d = s ℕ.* r

  node : Fin s → A
  node = lookup as

  -- (i, j) ↦ coeff (taylor aᵢ Xᵏ) j.
  Jpair : Fin s × Fin r → Fin d → A
  Jpair (i , j) k = coeff (taylor (node i) (pow X (toℕ k))) (toℕ j)

  J : Matrix d d
  J ρ k = Jpair (remQuot {s} r ρ) k

  -- sum over Fin d is the recursive sum.
  sum≈csum : ∀ n (f : Fin n → A) → sum f ≡ TT.csum n f
  sum≈csum zero f = ≡.refl
  sum≈csum (suc n) f = ≡.cong (f zero +_) (sum≈csum n (λ k → f (suc k)))

  -- (J c)(i,j) is the j-th Taylor coefficient at aᵢ of the polynomial with coefficient vector c.
  J-jet : ∀ (c : Fin d → A) ρ → sum (λ k → J ρ k * c k) ≡ coeff (taylor (node (proj₁ (remQuot {s} r ρ))) (tabulate c)) (toℕ (proj₂ (remQuot {s} r ρ)))
  J-jet c ρ = ≡.trans (sum≈csum d (λ k → J ρ k * c k))
    (≡.trans (TT.csum-cong d (λ k → CommutativeRing.*-comm Ring (J ρ k) (c k))) (≡.sym (TT.taylor-tabulate (node (proj₁ (remQuot {s} r ρ))) d c (toℕ (proj₂ (remQuot {s} r ρ))))))

  Mass-map : ∀ (bs : List A) → JV.Mass (map (λ a → a , r) bs) ≡ length bs ℕ.* r
  Mass-map []       = ≡.refl
  Mass-map (b ∷ bs) = ≡.cong (r ℕ.+_) (Mass-map bs)

  -- Vanishing jets, given by node index, give the list form used by `JetVanishing`.
  jets-all : ∀ (P : Poly) (bs : List A) → (∀ (i : Fin (length bs)) j → j ℕ.< r → coeff (taylor (lookup bs i) P) j ≡ 0#) →
    JV.JetsAt P (map (λ a → a , r) bs)
  jets-all P [] z = All.[]
  jets-all P (b ∷ bs) z = (λ j j<r → z zero j j<r) All.∷ jets-all P bs (λ i j j<r → z (suc i) j j<r)

  -- The jet at (i, j), through the flattened row combine i j.
  J-jet′ : ∀ (c : Fin d → A) (i : Fin s) (j : Fin r) →
    sum (λ k → J (combine i j) k * c k) ≡ coeff (taylor (node i) (tabulate c)) (toℕ j)
  J-jet′ c i j = ≡.trans (J-jet c (combine i j))
    (≡.cong (λ p → coeff (taylor (node (proj₁ p)) (tabulate c)) (toℕ (proj₂ p))) (FP.remQuot-combine {s} {r} i j))

  -- J is injective on coefficient vectors.
  J-inj : ∀ (x y : Fin d → A) → (∀ ρ → sum (λ k → J ρ k * x k) ≡ sum (λ k → J ρ k * y k)) → ∀ k → x k ≡ y k
  J-inj x y same k = sub-zero (≡.trans (≡.sym (coeff-tabulate z k)) (≡.trans (at zero≈ (toℕ k)) ≡.refl))
    where
    z : Fin d → A
    z k = x k + -_ (y k)
    jet-zero : ∀ (i : Fin s) (j : Fin r) → coeff (taylor (node i) (tabulate z)) (toℕ j) ≡ 0#
    jet-zero i j = ≡.trans (TT.taylor-tabulate-sub (node i) d x y (toℕ j))
      (≡.trans (≡.cong₂ (λ u v → u + -_ v) (≡.sym (J-jet′ x i j)) (≡.sym (J-jet′ y i j)))
        (≡.trans (≡.cong (λ u → u + -_ (sum (λ k → J (combine i j) k * y k))) (same (combine i j)))
          (CommutativeRing.-‿inverseʳ Ring _)))
    jets : JV.JetsAt (tabulate z) (map (λ a → a , r) as)
    jets = jets-all (tabulate z) as (λ i j j<r → ≡.subst (λ m → coeff (taylor (node i) (tabulate z)) m ≡ 0#) (FP.toℕ-fromℕ< j<r) (jet-zero i (fromℕ< j<r)))
    lt = ≡.subst (λ n → Lt n (tabulate z)) (≡.sym (Mass-map as)) (Lt-tabulate z)
    zero≈ : tabulate z ≈ₚ []
    zero≈ = JV.zero-of-jets (map (λ a → a , r) as) sep (tabulate z) lt jets

  ------------------------------------------------------------------------
  -- Surjectivity: Hermite interpolation with a target per node.

  mass-eq : ∀ ns → H.Mass ns ≡ JV.Mass ns
  mass-eq []             = ≡.refl
  mass-eq ((a , m) ∷ ns) = ≡.cong (m ℕ.+_) (mass-eq ns)

  jobsOf : ∀ (bs : List A) → (Fin (length bs) → Fin r → A) → List H.Job
  jobsOf []       f = []
  jobsOf (b ∷ bs) f = ((b , r) , tabulate (f zero)) ∷ jobsOf bs (λ i → f (suc i))

  nodes-jobs : ∀ (bs : List A) (f : Fin (length bs) → Fin r → A) → map proj₁ (jobsOf bs f) ≡ map (λ a → a , r) bs
  nodes-jobs []       f = ≡.refl
  nodes-jobs (b ∷ bs) f = ≡.cong ((b , r) ∷_) (nodes-jobs bs (λ i → f (suc i)))

  sepH : ∀ ns → JV.SepM ns → H.Sep ns
  sepH [] JV.sep-nil = H.sep-nil
  sepH ((a , m) ∷ ns) (JV.sep-cons us sep′) = H.sep-cons (All.map Unit-flip us) (sepH ns sep′)

  jets-read : ∀ (bs : List A) (f : Fin (length bs) → Fin r → A) (P : Poly) → H.JetsJ P (jobsOf bs f) →
    ∀ i (j : Fin r) → coeff (taylor (lookup bs i) P) (toℕ j) ≡ f i j
  jets-read (b ∷ bs) f P (z All.∷ zs) zero j = ≡.trans (z (toℕ j) (FP.toℕ<n j)) (coeff-tabulate (f zero) j)
  jets-read (b ∷ bs) f P (z All.∷ zs) (suc i) j = jets-read bs (λ i′ → f (suc i′)) P zs i j

  solveJ : ∀ (f : Fin s → Fin r → A) → Σ (Fin d → A) (λ c → ∀ i j → coeff (taylor (node i) (tabulate c)) (toℕ j) ≡ f i j)
  solveJ f = out (H.hermite-jobs (jobsOf as f) (≡.subst H.Sep (≡.sym (nodes-jobs as f)) (sepH _ sep)))
    where
    out : Σ Poly (λ P → H.Lt (H.Mass (map proj₁ (jobsOf as f))) P × H.JetsJ P (jobsOf as f)) → Σ (Fin d → A) (λ c → ∀ i j → coeff (taylor (node i) (tabulate c)) (toℕ j) ≡ f i j)
    out (P , lt , jets) = (λ k → coeff P (toℕ k)) , λ i j →
      ≡.trans (at (compose-cong (plus (node i)) (tabulate-coeff d P lt′)) (toℕ j)) (jets-read as f P jets i j)
      where
      lt′ : Lt d P
      lt′ = ≡.subst (λ n → Lt n P) (≡.trans (≡.cong H.Mass (nodes-jobs as f)) (≡.trans (mass-eq (map (λ a → a , r) as)) (Mass-map as))) lt

  ------------------------------------------------------------------------
  -- The inverse.

  I-sym : ∀ {n} (i j : Fin n) → I i j ≡ I j i
  I-sym zero zero = ≡.refl
  I-sym zero (suc j) = ≡.refl
  I-sym (suc i) zero = ≡.refl
  I-sym (suc i) (suc j) = I-sym i j

  -- Column ρ′ of N: coefficients of the Hermite interpolant of the unit jet at row ρ′.
  N : Matrix d d
  N k ρ′ = proj₁ (solveJ (λ i j → I ρ′ (combine i j))) k

  JN : J · N ≋ I
  JN ρ ρ′ = ≡.trans (J-jet col ρ)
    (≡.trans (proj₂ (solveJ (λ i j → I ρ′ (combine i j))) (proj₁ (remQuot {s} r ρ)) (proj₂ (remQuot {s} r ρ)))
      (≡.trans (≡.cong (I ρ′) (FP.combine-remQuot {s} r ρ)) (I-sym ρ′ ρ)))
    where col = λ k → N k ρ′

  NJ : N · J ≋ I
  NJ = right⇒left J N JN J-inj

  -- Grid interpolation with multiplicity: the n-fold jet map is inverted by the n-fold N.
  grid-iso : ∀ n (T : Tensor (List.replicate n d)) → act (uniform J n) (act (uniform N n) T) ≈ᵗ T
  grid-iso = act-iso J N JN NJ
