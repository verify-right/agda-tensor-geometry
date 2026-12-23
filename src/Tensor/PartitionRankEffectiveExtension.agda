{-# OPTIONS --safe --without-K #-}
-- Descent of partition-rank certificates along an `EffectiveFiniteExtension.Extension`.
--
-- An `Extension q d Q` is F_q ⊂ F_Q with a basis of d elements and explicit coordinates. If one
-- basis element equals 1 (say the one with index `i₀`, which holds for every basis containing 1),
-- then λ(x) = coordinates x i₀ is F-linear with λ(ι 1) = 1, and `Setup d` of
-- `Tensor.PartitionRankExtension` follows. The expansion x = Σ_l ι(x_l) β_l is derived from the
-- fields `expand-add`, `expand-scale`, `coordinates-injective`, `basis-coordinate` (`expand-basis`).
-- Result: `descendι` pr_F(T) ≤ d · pr_E(ι T), and `extend` pr_E(ι T) ≤ pr_F(T).
module Tensor.PartitionRankEffectiveExtension where

open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; _*_) renaming (suc to nsuc; zero to nzero)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_; true; false)
open import Relation.Nullary using (does)
open import Relation.Nullary.Decidable using (dec-true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import LinearAlgebra.EffectiveFiniteExtension using (Extension)

module _ {q d Q} (X : Extension q d Q) where
  open Extension X

  ringF ringK : CommutativeRing 0ℓ 0ℓ
  ringF = record { Carrier = Fin q ; _≈_ = _≡_ ; _+_ = _+F_ ; _*_ = _*F_ ; -_ = -F_ ; 0# = zeroF ; 1# = oneF ; isCommutativeRing = field-F }
  ringK = record { Carrier = Fin Q ; _≈_ = _≡_ ; _+_ = _+K_ ; _*_ = _*K_ ; -_ = -K_ ; 0# = zeroK ; 1# = oneK ; isCommutativeRing = field-K }

  RF RK : _
  RF = CommutativeRing.commutativeSemiring ringF
  RK = CommutativeRing.commutativeSemiring ringK

  private
    module F = CommutativeRing ringF
    module K = CommutativeRing ringK

  open import Matrix.Base F.semiring using () renaming (sum to sumF; I to IF; delta-right to delta-rightF; sum-cong-≋ to sumF-cong)
  open import Matrix.Base K.semiring using () renaming (sum to sumK; sum-cong-≋ to sumK-cong)

  ----------------------------------------------------------------------
  -- Coordinates are F-linear

  coord-+ : ∀ x y l → coordinates (x +K y) l ≡ coordinates x l +F coordinates y l
  coord-+ x y l = trans
    (cong (λ z → coordinates z l)
      (trans (cong₂ _+K_ (sym (expand-coordinates x)) (sym (expand-coordinates y))) (sym (expand-add _ _))))
    (coordinates-expand _ l)

  coord-scale : ∀ a x l → coordinates (embed a *K x) l ≡ a *F coordinates x l
  coord-scale a x l = trans
    (cong (λ z → coordinates z l)
      (trans (cong (embed a *K_) (sym (expand-coordinates x))) (sym (expand-scale a _))))
    (coordinates-expand _ l)

  coord-0 : ∀ l → coordinates zeroK l ≡ zeroF
  coord-0 l = trans
    (cong (λ z → coordinates z l) (sym (trans (cong (_*K _) embed-zero) (K.zeroˡ zeroK))))
    (trans (coord-scale zeroF zeroK l) (F.zeroˡ _))

  coord-sum : ∀ m (f : Fin m → Fin Q) l → coordinates (sumK {m} f) l ≡ sumF {m} (λ k → coordinates (f k) l)
  coord-sum nzero    f l = coord-0 l
  coord-sum (nsuc m) f l = trans (coord-+ _ _ l) (cong (coordinates (f zero) l +F_) (coord-sum m (λ k → f (suc k)) l))

  ----------------------------------------------------------------------
  -- x = Σ_l ι(x_l) β_l

  δ≡I : ∀ {n} (i j : Fin n) → (if does (i ≟ j) then oneF else zeroF) ≡ IF i j
  δ≡I zero    zero    = refl
  δ≡I zero    (suc j) = refl
  δ≡I (suc i) zero    = refl
  δ≡I (suc i) (suc j) = δ≡I i j

  expand-basis : ∀ x → x ≡ sumK {d} (λ l → embed (coordinates x l) *K basis l)
  expand-basis x = trans (sym (expand-coordinates x)) (sym (coordinates-injective λ j →
    trans (coord-sum d (λ l → embed (coordinates x l) *K basis l) j)
    (trans (sumF-cong {d} (λ l → trans (coord-scale _ _ j) (cong (coordinates x l *F_) (trans (basis-coordinate l j) (δ≡I l j)))))
    (trans (delta-rightF j (coordinates x))
           (sym (coordinates-expand (coordinates x) j))))))

  ----------------------------------------------------------------------
  -- The `Setup` of `Tensor.PartitionRankExtension`, given a basis element equal to 1

  module _ (i₀ : Fin d) (basis-one : basis i₀ ≡ oneK) where
    import Tensor.PartitionRankExtension RF RK as Ext
    import Tensor.PartitionRank RF as PF
    import Tensor.PartitionRank RK as PE

    λ-one : coordinates (embed oneF) i₀ ≡ oneF
    λ-one = trans (cong (λ z → coordinates z i₀) (trans embed-one (sym basis-one)))
            (trans (basis-coordinate i₀ i₀) (cong (if_then oneF else zeroF) (dec-true (i₀ ≟ i₀) refl)))

    setup : Ext.Setup d
    setup = record
      { ι = embed ; ι-cong = cong embed ; ι-0 = embed-zero ; ι-+ = embed-add ; ι-* = embed-mul
      ; β = basis ; coord = coordinates ; expand = expand-basis
      ; λ′ = λ x → coordinates x i₀ ; λ-cong = λ e → cong (λ z → coordinates z i₀) e
      ; λ-+ = λ x y → coord-+ x y i₀ ; λ-scale = λ f e → coord-scale f e i₀ ; λ-1 = λ-one }

    -- pr_F(T) ≤ d · pr_E(ι T)
    descend-extension : ∀ {ds r} {T} → PE.PR {ds} r (λ i → embed (T i)) → PF.PR (r * d) T
    descend-extension = Ext.descendι setup
