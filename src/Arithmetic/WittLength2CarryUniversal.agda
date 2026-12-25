{-# OPTIONS --safe --without-K #-}
-- The `Carry` interface of `Arithmetic.WittLength2Carry` for every prime p and every commutative ring R:
--   φ(x) = x^p,   carry(a,b) = −c_p(a,b),   c_p = `Arithmetic.WittCarryPolynomial.carryPoly`.
-- Universal argument: p is cancellable in ℤ[x₀,x₁,x₂] (`Polynomial.Cancellation.multi-cancel`), so the laws of
-- `Arithmetic.WittCarryLawsTorsionFree` hold at the variables x₀,x₁,x₂. Evaluating at (a,b,d) ∈ R³ along the canonical
-- ring homomorphism ℤ → R (`Arithmetic.IntegerTransport`) commutes with c_p (`Arithmetic.WittCarryHom`) and gives the laws in R.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.WittLength2CarryUniversal (n : ℕ) (prime : Prime (suc n)) {k ℓ} (R : CommutativeRing k ℓ) where

open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Nullary using (¬_)
import Algebra.Properties.Semiring.Mult
open import Arithmetic.IntegerTransport R using (fromℤ; fromℤ-+; fromℤ-*; fromℤ-neg)
import Polynomial.Multivariate ℤP.+-*-commutativeRing as MV
open import Polynomial.Cancellation using (multi-cancel)
open import Arithmetic.WittCarryHom using (module Cong; hom-carryPoly; hom-mult; hom-pow)
open import Arithmetic.WittCarryPolynomial using (carryPoly)
open import Arithmetic.WittLength2Carry R using (Carry)
import Polynomial.IntegerSolver R as S
open S using (_:=_; _:+_; _:*_; :-_; _:-_)

private
  module R = CommutativeRing R
  B = MV.Multi 3
  module B = CommutativeRing B
  module ZM = Algebra.Properties.Semiring.Mult (CommutativeRing.semiring ℤP.+-*-commutativeRing)
  import Arithmetic.WittCarryLawsTorsionFree n prime B as LB
  import Arithmetic.WittCarryLawsTorsionFree n prime R as LR
  module CB = Cong B
  module CR = Cong R

  fromℤ-hom : IsRingHomomorphism (CommutativeRing.rawRing ℤP.+-*-commutativeRing) R.rawRing fromℤ
  fromℤ-hom = record
    { isSemiringHomomorphism = record
      { isNearSemiringHomomorphism = record
        { +-isMonoidHomomorphism = record
          { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = λ { P.refl → R.refl } } ; homo = fromℤ-+ }
          ; ε-homo = R.refl }
        ; *-homo = fromℤ-* }
      ; 1#-homo = R.+-identityʳ _ }
    ; -‿homo = fromℤ-neg }

  module Ev = MV.Eval R fromℤ fromℤ-hom

  natℤ : ∀ m → m ZM.× (+ 1) ≡ + m
  natℤ ℕ.zero = P.refl
  natℤ (suc m) = P.cong (λ t → + 1 ℤ.+ t) (natℤ m)

  -- p·1 in B is the constant p
  module EH = IsRingHomomorphism (MV.embed-hom 3)
  module MB = Algebra.Properties.Semiring.Mult B.semiring
  pB : LB.pT B.≈ MV.embed 3 (+ suc n)
  pB = B.sym (B.trans (EH.⟦⟧-cong (P.sym (natℤ (suc n))))
    (B.trans (hom-mult ℤP.+-*-commutativeRing B (MV.embed 3) (MV.embed-hom 3) (suc n) (+ 1))
             (MB.×-congʳ (suc n) EH.1#-homo)))

  cancelB : ∀ {u v} → LB.pT B.* u B.≈ LB.pT B.* v → u B.≈ v
  cancelB {u} {v} e = multi-cancel 3 (+ suc n) (λ ()) u v (B.trans (B.*-cong (B.sym pB) B.refl) (B.trans e (B.*-cong pB B.refl)))

  asg : R.Carrier → R.Carrier → R.Carrier → Fin 3 → R.Carrier
  asg a b d F.zero = a
  asg a b d (F.suc F.zero) = b
  asg a b d (F.suc (F.suc F.zero)) = d

  i₀ i₁ i₂ : Fin 3
  i₀ = F.zero
  i₁ = F.suc F.zero
  i₂ = F.suc (F.suc F.zero)

  x₀ x₁ x₂ : MV.Poly 3
  x₀ = MV.var i₀
  x₁ = MV.var i₁
  x₂ = MV.var i₂

  evc : ∀ ρ s t {a b} → Ev.ev 3 s ρ R.≈ a → Ev.ev 3 t ρ R.≈ b → Ev.ev 3 (LB.c s t) ρ R.≈ LR.c a b
  evc ρ s t es et = R.trans (hom-carryPoly B R (λ q → Ev.ev 3 q ρ) (Ev.ev-hom 3 ρ) s t n) (CR.carryPoly-cong n es et)

  ev+ : ∀ ρ s t {a b} → Ev.ev 3 s ρ R.≈ a → Ev.ev 3 t ρ R.≈ b → Ev.ev 3 (s B.+ t) ρ R.≈ a R.+ b
  ev+ ρ s t es et = R.trans (IsRingHomomorphism.+-homo (Ev.ev-hom 3 ρ) s t) (R.+-cong es et)

  ev* : ∀ ρ s t {a b} → Ev.ev 3 s ρ R.≈ a → Ev.ev 3 t ρ R.≈ b → Ev.ev 3 (s B.* t) ρ R.≈ a R.* b
  ev* ρ s t es et = R.trans (IsRingHomomorphism.*-homo (Ev.ev-hom 3 ρ) s t) (R.*-cong es et)

  cg : ∀ ρ {s t} → s B.≈ t → Ev.ev 3 s ρ R.≈ Ev.ev 3 t ρ
  cg ρ = IsRingHomomorphism.⟦⟧-cong (Ev.ev-hom 3 ρ)

  rsym : ∀ a b → LR.c a b R.≈ LR.c b a
  rsym a b = R.trans (R.sym (evc ρ x₀ x₁ (Ev.ev-var i₀ ρ) (Ev.ev-var i₁ ρ)))
    (R.trans (cg ρ (LB.c-sym cancelB x₀ x₁)) (evc ρ x₁ x₀ (Ev.ev-var i₁ ρ) (Ev.ev-var i₀ ρ)))
    where ρ = asg a b a

  rzero : ∀ b → LR.c R.0# b R.≈ R.0#
  rzero b = R.trans (R.sym (evc ρ B.0# x₁ (IsRingHomomorphism.0#-homo (Ev.ev-hom 3 ρ)) (Ev.ev-var i₁ ρ)))
    (R.trans (cg ρ (LB.c-zero cancelB x₁)) (IsRingHomomorphism.0#-homo (Ev.ev-hom 3 ρ)))
    where ρ = asg R.0# b R.0#

  rcocycle : ∀ a b d → LR.c a b R.+ LR.c (a R.+ b) d R.≈ LR.c b d R.+ LR.c a (b R.+ d)
  rcocycle a b d = R.trans (R.sym (ev+ ρ (LB.c x₀ x₁) (LB.c (x₀ B.+ x₁) x₂) (evc ρ x₀ x₁ ea eb) (evc ρ (x₀ B.+ x₁) x₂ (ev+ ρ x₀ x₁ ea eb) ed)))
    (R.trans (cg ρ (LB.c-cocycle cancelB x₀ x₁ x₂))
             (ev+ ρ (LB.c x₁ x₂) (LB.c x₀ (x₁ B.+ x₂)) (evc ρ x₁ x₂ eb ed) (evc ρ x₀ (x₁ B.+ x₂) ea (ev+ ρ x₁ x₂ eb ed))))
    where
    ρ = asg a b d
    ea = Ev.ev-var i₀ ρ
    eb = Ev.ev-var i₁ ρ
    ed = Ev.ev-var i₂ ρ

  rhom : ∀ a b d → LR.c (a R.* b) (a R.* d) R.≈ a LR.^ LR.P R.* LR.c b d
  rhom a b d = R.trans (R.sym (evc ρ (x₀ B.* x₁) (x₀ B.* x₂) (ev* ρ x₀ x₁ ea eb) (ev* ρ x₀ x₂ ea ed)))
    (R.trans (cg ρ (LB.c-hom cancelB x₀ x₁ x₂))
      (ev* ρ (LB._^_ x₀ LR.P) (LB.c x₁ x₂) (R.trans (hom-pow B R (λ q → Ev.ev 3 q ρ) (Ev.ev-hom 3 ρ) x₀ LR.P) (CR.pow-cong LR.P ea)) (evc ρ x₁ x₂ eb ed)))
    where
    ρ = asg a b d
    ea = Ev.ev-var i₀ ρ
    eb = Ev.ev-var i₁ ρ
    ed = Ev.ev-var i₂ ρ

private
  neg-sum : ∀ u v → R.- u R.+ R.- v R.≈ R.- (u R.+ v)
  neg-sum u v = S.solve 2 (λ u v → :- u :+ :- v := :- (u :+ v)) R.refl u v

  1^ : ∀ k → LR._^_ R.1# k R.≈ R.1#
  1^ ℕ.zero = R.refl
  1^ (suc k) = R.trans (R.*-identityˡ _) (1^ k)

-- W₂(R) for every prime p and every commutative ring R.
universal-Carry : Carry
universal-Carry = record
  { p = LR.pT
  ; φ = λ x → LR._^_ x LR.P
  ; carry = λ a b → R.- LR.c a b
  ; φ-cong = CR.pow-cong LR.P
  ; carry-cong = λ ea eb → R.-‿cong (CR.carryPoly-cong n ea eb)
  ; φ-0 = LR.pow-zero
  ; φ-1 = R.trans (R.*-identityˡ _) (1^ n)
  ; φ-* = λ a b → LR.pow-* a b LR.P
  ; φ-+ = λ a b → R.trans (R.+-congˡ (S.solve 2 (λ q u → q :* :- u := :- (q :* u)) R.refl LR.pT (LR.c a b))) (R.trans (R.+-congˡ (R.-‿cong (LR.pc-eq a b))) (S.solve 2 (λ s t → s :+ :- (s :- t) := t) R.refl (LR._^_ (a R.+ b) LR.P) (LR._^_ a LR.P R.+ LR._^_ b LR.P)))
  ; c-sym = λ a b → R.-‿cong (rsym a b)
  ; c-zero = λ b → R.trans (R.-‿cong (rzero b)) (S.solve 0 (:- S.con (+ 0) := S.con (+ 0)) R.refl)
  ; c-cocycle = λ a b d → R.trans (neg-sum _ _) (R.trans (R.-‿cong (rcocycle a b d)) (R.sym (neg-sum _ _)))
  ; c-hom = λ a b d → R.trans (R.-‿cong (rhom a b d)) (S.solve 2 (λ x u → :- (x :* u) := x :* :- u) R.refl (LR._^_ a LR.P) (LR.c b d))
  }
