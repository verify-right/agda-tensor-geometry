{-# OPTIONS --safe --without-K #-}
-- Restriction of diagonal integer tensors of any order ≥ 2.
--
-- Dg p b d is the tensor of shape n ∷ (d copies of n) with entry p^(b j) at (j, j, …, j) and 0 elsewhere,
-- written Dg (j, js) = p^(b j) · E j js, where E j is the indicator of the diagonal point (j, …, j) built leg by leg:
-- E j (k, ks) = [k = j] · E j ks.
--
-- Local law (`act-E`): on an indicator, the first leg of a restriction contributes the column of its matrix:
--     act (A ∷ As) (E j) (i, is) = A i j · act As (E j) is.
-- Necessity (`restricts⇒dominates`, d ≥ 1): evaluating a restriction Dg b ⟶ Dg a at (i, i′, …, i′) gives
--     diag(p^a) = A · diag(p^b) · R   with   R j i′ = act As (E j) (i′, …, i′),
-- the matrix equations of `Arithmetic.DiagonalNecessity`; hence cumulative domination.
-- Sufficiency (`dominates⇒restricts`): the matrices L, R of `Arithmetic.DiagonalCriterion` act as L on the first leg and
-- as Rᵀ on every other leg; `prod-E` shows the product of columns of Rᵀ is the indicator, by injectivity of σ.
-- So the criterion of `Arithmetic.DiagonalCriterion` is independent of the order, for integer bases p ≥ 2.
-- The proof uses only `Tensor.Finite.act`, `act-cong`, `act-scale` and their local action; no flattening is needed,
-- because evaluating at diagonal indices is flattening followed by restriction to the diagonal columns.
module Arithmetic.DiagonalTensor where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; replicate; length; lookup)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Tensor.Finite (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing)
open import Arithmetic.DiagonalNecessity using (pw; T; sum-single)
open import Arithmetic.WeightedKernel using (when≡; when-same; when-diff)
open import Arithmetic.Profile using (cum)
import Arithmetic.DiagonalCriterion as DC

------------------------------------------------------------------------
-- Indicators and diagonal tensors

E : ∀ {n} → Fin n → ∀ d → Tensor (replicate d n)
E j zero tt = ℤ.+ 1
E j (suc d) (k , ks) = when≡ k j (E j d ks)

Dg : ∀ {n} → ℕ → (Fin n → ℕ) → ∀ d → Tensor (n ∷ replicate d n)
Dg p b d (j , js) = pw p (b j) ℤ.* E j d js

-- The diagonal point (i, …, i).
pt : ∀ {n} → Fin n → ∀ d → Index (replicate d n)
pt i zero = tt
pt i (suc d) = i , pt i d

-- Case split that does not abstract the goal.
cases : ∀ {n} (k j : Fin n) → k ≡ j ⊎ k ≢ j
cases k j with k ≟ j
... | yes e = inj₁ e
... | no ne = inj₂ ne

when-mul : ∀ {n} (k j : Fin n) c → when≡ k j c ≡ when≡ k j (ℤ.+ 1) ℤ.* c
when-mul k j c = go (cases k j)
  where
  go : k ≡ j ⊎ k ≢ j → _
  go (inj₁ refl) = trans (when-same k c) (trans (sym (ZP.*-identityˡ c)) (cong (λ z → z ℤ.* c) (sym (when-same k (ℤ.+ 1)))))
  go (inj₂ ne) = trans (when-diff k j c ne) (trans (sym (ZP.*-zeroˡ c)) (cong (λ z → z ℤ.* c) (sym (when-diff k j (ℤ.+ 1) ne))))

when-idem : ∀ {n} (k j : Fin n) → when≡ k j (when≡ k j (ℤ.+ 1)) ≡ when≡ k j (ℤ.+ 1)
when-idem k j = go (cases k j)
  where
  go : k ≡ j ⊎ k ≢ j → _
  go (inj₁ refl) = when-same k _
  go (inj₂ ne) = trans (when-diff k j _ ne) (sym (when-diff k j (ℤ.+ 1) ne))

-- On the diagonal point, E is the indicator of equality (order ≥ 1).
E-pt : ∀ {n} (j i : Fin n) d → E j (suc d) (pt i (suc d)) ≡ when≡ i j (ℤ.+ 1)
E-pt j i zero = refl
E-pt j i (suc d) = trans (cong (when≡ i j) (E-pt j i d)) (when-idem i j)

------------------------------------------------------------------------
-- Local action on indicators

act-E : ∀ {m n d} {es} (A : Matrix m n) (As : Maps es (replicate d n)) (j : Fin n) (i : Fin m) is →
  act (A ∷ As) (E j (suc d)) (i , is) ≡ A i j ℤ.* act As (E j d) is
act-E {m} {n} {d} A As j i is = trans (sum-cong-≋ {n} (λ k → cong (λ z → A i k ℤ.* z) (tail k)))
                                      (trans (sum-single j _ off) end)
  where
  X = act As (E j d) is
  tail : ∀ k → act As (tail-at (E j (suc d)) k) is ≡ when≡ k j (ℤ.+ 1) ℤ.* X
  tail k = trans (act-cong {As = As} ≋ᵐ-refl (λ ks → when-mul k j (E j d ks)) is)
                 (act-scale As (when≡ k j (ℤ.+ 1)) (E j d) is)
  off : ∀ k → k ≢ j → A i k ℤ.* (when≡ k j (ℤ.+ 1) ℤ.* X) ≡ ℤ.+ 0
  off k ne = trans (cong (λ z → A i k ℤ.* (z ℤ.* X)) (when-diff k j (ℤ.+ 1) ne))
                   (trans (cong (λ z → A i k ℤ.* z) (ZP.*-zeroˡ X)) (ZP.*-zeroʳ (A i k)))
  end : A i j ℤ.* (when≡ j j (ℤ.+ 1) ℤ.* X) ≡ A i j ℤ.* X
  end = cong (λ z → A i j ℤ.* z) (trans (cong (λ z → z ℤ.* X) (when-same j (ℤ.+ 1))) (ZP.*-identityˡ X))

-- Unfolding a restriction of a diagonal tensor.
act-Dg : ∀ {m n d} {es} p (b : Fin n → ℕ) (A : Matrix m n) (As : Maps es (replicate d n)) (i : Fin m) is →
  act (A ∷ As) (Dg p b d) (i , is) ≡ sum (λ j → A i j ℤ.* (pw p (b j) ℤ.* act As (E j d) is))
act-Dg {n = n} {d} p b A As i is = sum-cong-≋ {n} (λ j → cong (λ z → A i j ℤ.* z) (act-scale As (pw p (b j)) (E j d) is))

------------------------------------------------------------------------
-- Necessity (order ≥ 2)

restricts⇒equations : ∀ {m n} d p (a : Fin m → ℕ) (b : Fin n → ℕ) →
  Restricts (Dg p b (suc d)) (Dg p a (suc d)) →
  Σ (Matrix m n) λ L → Σ (Matrix n m) λ R →
    (∀ i → T p b L R i i ≡ pw p (a i)) × (∀ i i′ → i ≢ i′ → T p b L R i i′ ≡ ℤ.+ 0)
restricts⇒equations {m} {n} d p a b (restricts (A ∷ As) wit) = A , R , dg , od
  where
  R : Matrix n m
  R j i′ = act As (E j (suc d)) (pt i′ (suc d))
  at : ∀ i i′ → T p b A R i i′ ≡ pw p (a i) ℤ.* when≡ i′ i (ℤ.+ 1)
  at i i′ = trans (sym (act-Dg p b A As i (pt i′ (suc d))))
                  (trans (wit (i , pt i′ (suc d))) (cong (λ z → pw p (a i) ℤ.* z) (E-pt i i′ d)))
  dg : ∀ i → T p b A R i i ≡ pw p (a i)
  dg i = trans (at i i) (trans (cong (λ z → pw p (a i) ℤ.* z) (when-same i (ℤ.+ 1))) (ZP.*-identityʳ _))
  od : ∀ i i′ → i ≢ i′ → T p b A R i i′ ≡ ℤ.+ 0
  od i i′ ne = trans (at i i′) (trans (cong (λ z → pw p (a i) ℤ.* z) (when-diff i′ i (ℤ.+ 1) (λ e → ne (sym e)))) (ZP.*-zeroʳ (pw p (a i))))

restricts⇒dominates : ∀ (p′ d : ℕ) (as S : List ℕ) →
  Restricts (Dg (suc (suc p′)) (lookup S) (suc d)) (Dg (suc (suc p′)) (lookup as) (suc d)) → ∀ k → cum as k ≤ cum S k
restricts⇒dominates p′ d as S r with restricts⇒equations d (suc (suc p′)) (lookup as) (lookup S) r
... | L , R , dg , od = DC.necessary p′ as S L R dg od

------------------------------------------------------------------------
-- Sufficiency (any order)

prodCol : ∀ {m n} (B : Matrix m n) (j : Fin n) d → Index (replicate d m) → ℤ
prodCol B j zero tt = ℤ.+ 1
prodCol B j (suc d) (i , is) = B i j ℤ.* prodCol B j d is

colsM : ∀ {m n} → Matrix m n → ∀ d → Maps (replicate d m) (replicate d n)
colsM B zero = []
colsM B (suc d) = B ∷ colsM B d

act-cols : ∀ {m n} (B : Matrix m n) d (j : Fin n) is → act (colsM B d) (E j d) is ≡ prodCol B j d is
act-cols B zero j tt = refl
act-cols B (suc d) j (i , is) = trans (act-E B (colsM B d) j i is) (cong (λ z → B i j ℤ.* z) (act-cols B d j is))

module Scatter {m n} p (a : Fin m → ℕ) (b : Fin n → ℕ) (σ : Fin m → Fin n) (inj : ∀ {i i′} → σ i ≡ σ i′ → i ≡ i′)
  (L : Matrix m n) (R : Matrix n m)
  (L-off : ∀ i j → j ≢ σ i → L i j ≡ ℤ.+ 0)
  (L-on : ∀ i → L i (σ i) ℤ.* pw p (b (σ i)) ≡ pw p (a i))
  (R-on : ∀ i → R (σ i) i ≡ ℤ.+ 1)
  (R-off : ∀ j i → j ≢ σ i → R j i ≡ ℤ.+ 0) where

  Rᵀ : Matrix m n
  Rᵀ i j = R j i

  -- The product of columns σ i of Rᵀ along a point is the indicator of the diagonal point i.
  prod-E : ∀ d i is → prodCol Rᵀ (σ i) d is ≡ E i d is
  prod-E zero i tt = refl
  prod-E (suc d) i (k , ks) = go (cases k i)
    where
    go : k ≡ i ⊎ k ≢ i → _
    go (inj₁ refl) = trans (cong (λ z → z ℤ.* prodCol Rᵀ (σ k) d ks) (R-on k))
                         (trans (ZP.*-identityˡ _) (trans (prod-E d k ks) (sym (when-same k _))))
    go (inj₂ ne) = trans (cong (λ z → z ℤ.* prodCol Rᵀ (σ i) d ks) (R-off (σ i) k (λ e → ne (inj (sym e)))))
                        (trans (ZP.*-zeroˡ (prodCol Rᵀ (σ i) d ks)) (sym (when-diff k i _ ne)))

  restriction : ∀ d → act (L ∷ colsM Rᵀ d) (Dg p b d) ≈ᵗ Dg p a d
  restriction d (i , is) = trans (act-Dg p b L (colsM Rᵀ d) i is) (trans (sum-single (σ i) _ off) final)
    where
    off : ∀ j → j ≢ σ i → L i j ℤ.* (pw p (b j) ℤ.* act (colsM Rᵀ d) (E j d) is) ≡ ℤ.+ 0
    off j ne = trans (cong (λ z → z ℤ.* (pw p (b j) ℤ.* act (colsM Rᵀ d) (E j d) is)) (L-off i j ne)) (ZP.*-zeroˡ (pw p (b j) ℤ.* act (colsM Rᵀ d) (E j d) is))
    final : L i (σ i) ℤ.* (pw p (b (σ i)) ℤ.* act (colsM Rᵀ d) (E (σ i) d) is) ≡ pw p (a i) ℤ.* E i d is
    final = trans (cong (λ z → L i (σ i) ℤ.* (pw p (b (σ i)) ℤ.* z)) (trans (act-cols Rᵀ d (σ i) is) (prod-E d i is)))
            (trans (sym (ZP.*-assoc (L i (σ i)) (pw p (b (σ i))) (E i d is)))
                   (cong (λ z → z ℤ.* E i d is) (L-on i)))

dominates⇒restricts : ∀ (p′ d : ℕ) (as S : List ℕ) → (∀ k → cum as k ≤ cum S k) →
  Restricts (Dg (suc (suc p′)) (lookup S) d) (Dg (suc (suc p′)) (lookup as) d)
dominates⇒restricts p′ d as S dom = restricts (D.L ∷ colsM SC.Rᵀ d) (SC.restriction d)
  where
  module D = DC.Sufficient p′ as S dom
  module SC = Scatter (suc (suc p′)) (lookup as) (lookup S) D.σF D.σF-inj D.L D.R D.L-off D.L-on D.R-on D.R-off

-- Copy cost at every order: Dg(p^as) restricts from r block copies of Dg(p^S) iff as ⊴[r] S (necessity for order ≥ 2).
open import Arithmetic.Matching using (rep)
open import Arithmetic.Domination using (_⊴[_]_)

copy-cost : ∀ (p′ d r : ℕ) (as S : List ℕ) → as ⊴[ r ] S →
  Restricts (Dg (suc (suc p′)) (lookup (rep r S)) d) (Dg (suc (suc p′)) (lookup as) d)
copy-cost p′ d r as S h = dominates⇒restricts p′ d as (rep r S) (DC.dominates⇒copies r as S h)

copy-cost⁻¹ : ∀ (p′ d r : ℕ) (as S : List ℕ) →
  Restricts (Dg (suc (suc p′)) (lookup (rep r S)) (suc d)) (Dg (suc (suc p′)) (lookup as) (suc d)) → as ⊴[ r ] S
copy-cost⁻¹ p′ d r as S x = DC.copies⇒dominates r as S (restricts⇒dominates p′ d as (rep r S) x)

-- Example: order 4, exponents (0,1) from (0,0,1), base 2.
example : Restricts (Dg 2 (lookup (0 ∷ 0 ∷ 1 ∷ []))  3) (Dg 2 (lookup (0 ∷ 1 ∷ [])) 3)
example = dominates⇒restricts 0 3 (0 ∷ 1 ∷ []) (0 ∷ 0 ∷ 1 ∷ []) dom
  where
  dom : ∀ k → cum (0 ∷ 1 ∷ []) k ≤ cum (0 ∷ 0 ∷ 1 ∷ []) k
  dom zero = ℕ.z≤n
  dom (suc zero) = ℕ.s≤s ℕ.z≤n
  dom (suc (suc k)) = ℕ.s≤s (ℕ.s≤s ℕ.z≤n)
