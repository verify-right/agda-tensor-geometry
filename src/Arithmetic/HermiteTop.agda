{-# OPTIONS --safe --without-K #-}
-- The top-coefficient functional of the Hermite jet matrix.
-- For a coefficient vector c on d = s·r monomials, c κ = Σ_ρ N κ ρ · (J c)ρ, because N·J = I (`Arithmetic.HermiteMatrix.NJ`).
-- With κ the top index and ρ = (node a, order n), the weights λ a n = N κ (a,n) give the assumption `Top` of
-- `Arithmetic.MultiplicityOrthogonality`: coeff P (d−1) = Σ_a Σ_{n<r} λ a n · coeff (taylor a P) n for deg P < d.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Arithmetic.HermiteTop {A : Set} {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

open import Polynomial.ListRing.Propositional isRing using (Ring; Poly; coeff)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Polynomial.BoundedSum Ring using (sumN)
open import Data.Fin.Base using (Fin; toℕ; remQuot; combine) renaming (zero to fz; suc to fs)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; length; lookup)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as ≡
import Arithmetic.HermiteMatrix isRing as HM
import Polynomial.JetVanishing Ring as JV
open import Data.List.Base using (map)
open import Matrix.Base (CommutativeRing.semiring Ring) using (Matrix; sum; _·_; I)
import Arithmetic.MultiplicityOrthogonality Ring as MO
import Arithmetic.MultiplicityDuality Ring as MD
import Polynomial.DualFunctional Ring as DF
import Polynomial.MonicBasisExpansion Ring as TL
open import Polynomial.ListRing Ring using (_*ₚ_)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Ring) using (sum-combine)
open import Polynomial.ListTaylor Ring using (taylor; plus; compose-cong)
open import Polynomial.ListRing Ring using (at)
open import Polynomial.UnitNodeVanishing Ring using (Lt)
open import Arithmetic.VandermondeInverse Ring using (coeff-tabulate; tabulate-coeff)
open import Data.List.Base using (tabulate)
open import Finite.SumRing Ring using (sum-swap; sum-scale; sum-cong)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Ring) using (*-distribʳ-sum)
open CommutativeRing Ring using (_+_; _*_; 0#; 1#; _≈_)

module _ (as : List A) (r : ℕ) (sep : JV.SepM (map (λ a → a , r) as)) where

  s = length as
  d = s ℕ.* r

  -- Σ_k I κ k · c k = c κ.
  I-sum : ∀ {n} (κ : Fin n) (c : Fin n → A) → sum (λ k → I κ k * c k) ≡ c κ
  I-sum {suc n} fz c = ≡.trans (≡.cong₂ _+_ (CommutativeRing.*-identityˡ Ring (c fz)) (zeros n (λ k → c (fs k)))) (CommutativeRing.+-identityʳ Ring _)
    where
    zeros : ∀ m (e : Fin m → A) → sum (λ k → I {suc m} fz (fs k) * e k) ≡ 0#
    zeros zero e = ≡.refl
    zeros (suc m) e = ≡.trans (≡.cong₂ _+_ (CommutativeRing.zeroˡ Ring _) (zeros m (λ k → e (fs k)))) (CommutativeRing.+-identityˡ Ring _)
  I-sum {suc n} (fs κ) c = ≡.trans (≡.cong₂ _+_ (CommutativeRing.zeroˡ Ring _) (I-sum κ (λ k → c (fs k)))) (CommutativeRing.+-identityˡ Ring _)

  -- Recovering a coefficient from the jets.
  coeff-from-jets : ∀ (c : Fin d → A) κ → c κ ≡ sum (λ ρ → HM.N as r sep κ ρ * sum (λ k → HM.J as r sep ρ k * c k))
  coeff-from-jets c κ = ≡.sym (≡.trans s1 (≡.trans s2 (≡.trans s3 (I-sum κ c))))
    where
    N = HM.N as r sep
    J = HM.J as r sep
    s1 : sum (λ ρ → N κ ρ * sum (λ k → J ρ k * c k)) ≡ sum (λ ρ → sum (λ k → N κ ρ * (J ρ k * c k)))
    s1 = sum-cong (λ ρ → sum-scale (N κ ρ) (λ k → J ρ k * c k))
    s2 : sum (λ ρ → sum (λ k → N κ ρ * (J ρ k * c k))) ≡ sum (λ k → sum (λ ρ → N κ ρ * (J ρ k * c k)))
    s2 = sum-swap (λ ρ k → N κ ρ * (J ρ k * c k))
    s3 : sum (λ k → sum (λ ρ → N κ ρ * (J ρ k * c k))) ≡ sum (λ k → I κ k * c k)
    s3 = sum-cong (λ k → ≡.trans (sum-cong (λ ρ → ≡.sym (CommutativeRing.*-assoc Ring (N κ ρ) (J ρ k) (c k))))
          (≡.trans (≡.sym (*-distribʳ-sum (c k) (λ ρ → N κ ρ * J ρ k))) (≡.cong (λ x → x * c k) (HM.NJ as r sep κ k))))

  ----------------------------------------------------------------------
  -- The assumption `Top` of the orthogonality theorem.

  jetρ : Poly → Fin d → A
  jetρ P ρ = coeff (taylor (HM.node as r sep (proj₁ (remQuot {s} r ρ))) P) (toℕ (proj₂ (remQuot {s} r ρ)))

  -- The weights: row κ of N, read at (node a, order n).
  weights : Fin d → Fin s → Fin r → A
  weights κ a n = HM.N as r sep κ (combine a n)

  Λ-rows : ∀ κ P → MO.Λ s r (HM.node as r sep) (weights κ) P ≡ sum (λ ρ → HM.N as r sep κ ρ * jetρ P ρ)
  Λ-rows κ P = ≡.sym (≡.trans (sum-combine s (λ ρ → HM.N as r sep κ ρ * jetρ P ρ))
    (sum-cong (λ a → sum-cong (λ n → ≡.cong₂ (λ x y → HM.N as r sep κ (combine a n) * coeff (taylor (HM.node as r sep x) P) (toℕ y))
      (≡.cong proj₁ (FP.remQuot-combine {s} {r} a n)) (≡.cong proj₂ (FP.remQuot-combine {s} {r} a n))))))

  top-functional : ∀ κ P → Lt d P → coeff P (toℕ κ) ≡ MO.Λ s r (HM.node as r sep) (weights κ) P
  top-functional κ P lt = ≡.trans (coeff-from-jets c κ)
    (≡.trans (sum-cong (λ ρ → ≡.cong (HM.N as r sep κ ρ *_) (≡.trans (HM.J-jet as r sep c ρ) (jets-same ρ)))) (≡.sym (Λ-rows κ P)))
    where
    c : Fin d → A
    c k = coeff P (toℕ k)
    jets-same : ∀ ρ → coeff (taylor (HM.node as r sep (proj₁ (remQuot {s} r ρ))) (tabulate c)) (toℕ (proj₂ (remQuot {s} r ρ))) ≡ jetρ P ρ
    jets-same ρ = at (compose-cong (plus (HM.node as r sep (proj₁ (remQuot {s} r ρ)))) (tabulate-coeff d P lt)) (toℕ (proj₂ (remQuot {s} r ρ)))

  -- Theorem 5.6 (inclusion), one variable, box jets: with κ the top monomial index, the jets of deg f < k are orthogonal to
  -- the Leibniz pairing with λ = row κ of N, against every g with deg g < d − k.
  duality-orthogonal : ∀ κ → toℕ κ ≡ d ℕ.∸ 1 → ∀ k f g → 1 ℕ.≤ k → k ℕ.≤ d → Lt k f → Lt (d ℕ.∸ k) g →
    sum (λ a → sum (λ n → weights κ a n * sumN (suc (toℕ n)) (λ i → MO.jet s r (HM.node as r sep) (weights κ) a i f * MO.jet s r (HM.node as r sep) (weights κ) a (toℕ n ℕ.∸ i) g))) ≡ 0#
  duality-orthogonal κ κ≡ = MO.orthogonal s r (HM.node as r sep) (weights κ)
    (λ P lt → ≡.trans (≡.cong (λ n → coeff P n) (≡.sym κ≡)) (top-functional κ P lt))

  ----------------------------------------------------------------------
  -- Equality half of Theorem 5.6 (one variable, box jets): a vector orthogonal to the jets of all polynomials of degree < k is the
  -- top-coefficient pairing with some g of degree < d − k.

  jets : MD.JetFamily d
  jets = record
    { J = λ ρ P → jetρ P ρ
    ; J-cong = λ ρ e → at (compose-cong (plus (HM.node as r sep (proj₁ (remQuot {s} r ρ)))) e) (toℕ (proj₂ (remQuot {s} r ρ)))
    ; J-lin = λ ρ n co b → TL.taylor-lincomb (HM.node as r sep (proj₁ (remQuot {s} r ρ))) n co b (toℕ (proj₂ (remQuot {s} r ρ))) }

  pairing : (Fin d → A) → Poly → A
  pairing w P = sum (λ ρ → w ρ * jetρ P ρ)

  dual-representation : ∀ κ → suc (toℕ κ) ≡ d → ∀ k t → k ℕ.+ t ≡ d → ∀ (c′ : Fin d → A) →
    (∀ f → Lt k f → pairing c′ f ≡ 𝟘) →
    Σ Poly (λ g → Lt t g × ∀ P → Lt d P → pairing c′ P ≡ pairing (HM.N as r sep κ) (g *ₚ P))
  dual-representation κ top k t kt c′ ortho =
    DF.g Φ Ψ LΦ LΨ (toℕ κ) k t kt′ TOP ortho , DF.g-Lt Φ Ψ LΦ LΨ (toℕ κ) k t kt′ TOP ortho
    , (λ P lt → DF.dual-representation Φ Ψ LΦ LΨ (toℕ κ) k t kt′ TOP ortho P (≡.subst (λ n → Lt n P) (≡.sym top) lt))
    where
    Φ = pairing (HM.N as r sep κ)
    Ψ = pairing c′
    LΦ = MD.weighted jets (HM.N as r sep κ)
    LΨ = MD.weighted jets c′
    kt′ : k ℕ.+ t ≡ suc (toℕ κ)
    kt′ = ≡.trans kt (≡.sym top)
    TOP : ∀ P → Lt (suc (toℕ κ)) P → Φ P ≡ coeff P (toℕ κ)
    TOP P lt = ≡.sym (≡.trans (top-functional κ P (≡.subst (λ n → Lt n P) top lt)) (Λ-rows κ P))
