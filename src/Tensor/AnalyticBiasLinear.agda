{-# OPTIONS --safe --without-K #-}
-- Evaluation is linear in the coefficient tensor; consequences for zero counts.
--   evalT (Σ_i c_i T_i) y = Σ_i c_i evalT T_i y                         (`evalT-lin`)
--   F, F′ equal as tables  ⟹  Zero F = Zero F′                          (`Zero-cong`)
--   post-composition with λ : K^w → K^{w′}, (post λ F) o′ = Σ_o λ o′ o · F o:
--     Zero F ≤ Zero (post λ F)                                          (`post-zero`)
-- The last is the counting form of: composing with a linear map only enlarges the zero set
-- (Lovett, "The analytic rank of tensors and its applications", doi:10.19086/da.8390, Section 2).
-- Needs only a commutative ring.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Tensor.AnalyticBiasLinear {q : ℕ} {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙) where

open import Data.Nat.Base using (_≤_; z≤n)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; lookup)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Relation.Nullary using (does; Dec; yes; no)
open import Algebra.Bundles using (CommutativeRing)
open import Counting.Finite using (Finite; size; to; count; indicator; does-⇔)
open import Counting.CountSlices
open import Tensor.AnalyticBias isField

private
  Field : CommutativeRing _ _
  Field = record { isCommutativeRing = isField }

open CommutativeRing Field using (*-comm; *-assoc; zeroʳ)
open import Matrix.Base (CommutativeRing.semiring Field) using (sum; sum-cong-≋; sum-zero; ∑-comm; *-distribˡ-sum)
open import Tensor.Finite R using (Tensor)

swap-scalar : ∀ x c t → x ⊗ (c ⊗ t) ≡ c ⊗ (x ⊗ t)
swap-scalar x c t = trans (sym (*-assoc x c t)) (trans (cong (_⊗ t) (*-comm x c)) (*-assoc c x t))

evalT-lin : ∀ ds {n} (c : Fin n → Fin q) (T : Fin n → Tensor ds) (ys : Vecs ds) →
  evalT (λ is → sum {n} (λ i → c i ⊗ T i is)) ys ≡ sum {n} (λ i → c i ⊗ evalT (T i) ys)
evalT-lin []       c T tt       = refl
evalT-lin (d ∷ ds) {n} c T (x , ys) =
  trans (evalT-cong {ds} swap ys) (evalT-lin ds c (λ i is → sum {d} (λ k → lookup x k ⊗ T i (k , is))) ys)
  where
  swap : ∀ is → sum {d} (λ k → lookup x k ⊗ sum {n} (λ i → c i ⊗ T i (k , is)))
              ≡ sum {n} (λ i → c i ⊗ sum {d} (λ k → lookup x k ⊗ T i (k , is)))
  swap is = trans (sum-cong-≋ {d} (λ k → *-distribˡ-sum {n} (lookup x k) (λ i → c i ⊗ T i (k , is))))
           (trans (∑-comm {d} {n} (λ k i → lookup x k ⊗ (c i ⊗ T i (k , is))))
           (trans (sum-cong-≋ {n} (λ i → sum-cong-≋ {d} (λ k → swap-scalar (lookup x k) (c i) (T i (k , is)))))
                  (sum-cong-≋ {n} (λ i → sym (*-distribˡ-sum {d} (c i) (λ k → lookup x k ⊗ T i (k , is)))))))

-- Equal tables have equal zero counts.
Zero-cong : ∀ {w ds} {F F′ : Map w ds} → (∀ o i → F o i ≡ F′ o i) → Zero F ≡ Zero F′
Zero-cong {ds = ds} {F} {F′} e = count-cong (points ds) (vanishes? F) (vanishes? F′)
  (λ x → does-⇔ (λ van o → trans (sym (evalT-cong (e o) x)) (van o)) (λ van o → trans (evalT-cong (e o) x) (van o))
                (vanishes? F x) (vanishes? F′ x))


------------------------------------------------------------------------
-- Post-composition with a linear map of the outputs

post : ∀ {w w′ ds} → (Fin w′ → Fin w → Fin q) → Map w ds → Map w′ ds
post {w} λ′ F o′ is = sum {w} (λ o → λ′ o′ o ⊗ F o is)

-- Vanishing is preserved: the points where F = 0 lie among those where post λ F = 0.
count-mono : ∀ {A : Set} (E : Finite A) {p r} {P : A → Set p} {Q : A → Set r} (P? : ∀ a → Dec (P a)) (Q? : ∀ a → Dec (Q a)) →
  (∀ a → P a → Q a) → count E P? ≤ count E Q?
count-mono E P? Q? imp = sum-mono (size E) (λ i → ind-mono (P? (to E i)) (Q? (to E i)) (imp (to E i)))
  where
  ind-mono : ∀ {p r} {P : Set p} {Q : Set r} (x : Dec P) (y : Dec Q) → (P → Q) → indicator (does x) ≤ indicator (does y)
  ind-mono (yes p) (yes q) f = NP.≤-refl
  ind-mono (yes p) (no ¬q) f with ¬q (f p)
  ... | ()
  ind-mono (no ¬p) y f = z≤n

post-zero : ∀ {w w′ ds} (λ′ : Fin w′ → Fin w → Fin q) (F : Map w ds) → Zero F ≤ Zero (post λ′ F)
post-zero {w} {ds = ds} λ′ F = count-mono (points ds) (vanishes? F) (vanishes? (post λ′ F)) (λ x van o′ →
  trans (evalT-lin _ (λ′ o′) F x)
        (trans (sum-cong-≋ {w} (λ o → cong (λ′ o′ o ⊗_) (van o))) (trans (sum-cong-≋ {w} (λ o → zeroʳ (λ′ o′ o))) (sum-zero w))))
