{-# OPTIONS --safe --without-K #-}
-- The up/down sandwich for grouping the last two legs of a tensor, with free wires.
--
-- Let T have legs d₁,…,d_k, a, b.  Its grouping γT has legs d₁,…,d_k, a·b with
-- (γT)(x, p) = T(x, α, β) for (α,β) = remQuot p, and φU appends a leg of dimension 1.  For
-- every T, with m = b+1 (b the last dimension), in the restriction algebra of
-- `Tensor.RestrictionAlgebraConcrete`:
--     T ≲ φ(γT) ⊠ ⟨m⟩        (`up-sandwich`)
--     φ(γT) ≲ T ⊠ ⟨m⟩        (`down-sandwich`)
-- Proof.  ⟨m⟩ ⊗ T restricts to Σ_{c<m} act(A_c) T for any family of matrices A_c
-- (`Arithmetic.CopyRestriction.copy-restricts`).  Down: A_c(p,α) = [α = α(p)]·[β(p) = c] on leg
-- k+1 and B_c(0,β) = [β = c] on leg k+2 give Σ_c = T(x, α(p), β(p)).  Up: the transposed
-- matrices give T from φ(γT).  The label c carries β across the grouped leg.  Both families
-- are the identity on the first k legs.
-- Combined with `Tensor.FreeWireGroupingAbstract` this gives, for every spectrum F with F⟨2⟩ = 1,
--   F T = F (φ (γ T))   and   γS ~ γT ⇒ F S = F T.
-- Source: the grouping argument of Chen–Yuan, arXiv:2611.28474v2 (statement numbers not
-- re-verified here); restriction preorder and spectra: Strassen, J. reine angew. Math. 384
-- (1988), doi:10.1515/crll.1988.384.102.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using () renaming (zero to lzero)
module Tensor.FreeWireGroupingConcrete (R : CommutativeSemiring lzero lzero) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc) renaming (_*_ to _×ₙ_)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot; inject₁)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Vec.Base using (Vec; []; _∷_; toList; replicate; zipWith)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality as E using (_≡_; cong; subst)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
open import Tensor.Legwise using (Zip; end; leg)
open Tensor.Legwise.Ops R using (kron)
open import Tensor.Restriction R using (Restricts; restricts; restricts-refl; restricts-trans; restricts-congʳ)
open import Arithmetic.CopyRestriction R using (Family; []; _∷_; at; unit; labels; copies; copy-restricts; ⟨_⟩⊗_; unit-entry; diagonal)
open import Arithmetic.IndexMaps R using (Fn; idx; restricts-fn)
open import Arithmetic.LegZip using (zipV)
open import Arithmetic.TensorKronLaws R using (K; restricts-K-comm)
open import Arithmetic.KroneckerMaps R using (restricts-kron)
open import Tensor.Decomposition R using (value)
open import Matrix.Base semiring using (delta-right)
open import Matrix.Kronecker R using (sum-combine)
open import Tensor.RestrictionSpectrum
open import Tensor.RestrictionAlgebraConcrete R
open import Tensor.FreeWireGroupingAbstract

------------------------------------------------------------------------
-- Grouping the last two legs, and appending a trivial leg

grp : ∀ k → Vec ℕ (suc (suc k)) → Vec ℕ (suc k)
grp zero    (a ∷ b ∷ []) = (a ×ₙ b) ∷ []
grp (suc k) (d ∷ v)      = d ∷ grp k v

grpT : ∀ k (v : Vec ℕ (suc (suc k))) → Tensor (toList v) → Tensor (toList (grp k v))
grpT zero    (a ∷ b ∷ []) T (p , tt) = T (proj₁ (remQuot {a} b p) , proj₂ (remQuot {a} b p) , tt)
grpT (suc k) (d ∷ v)      T (i , is) = grpT k v (tail-at T i) is

snoc1 : ∀ {n} → Vec ℕ n → Vec ℕ (suc n)
snoc1 []      = 1 ∷ []
snoc1 (d ∷ v) = d ∷ snoc1 v

φT : ∀ {n} (v : Vec ℕ n) → Tensor (toList v) → Tensor (toList (snoc1 v))
φT []      U (_ , tt) = U tt
φT (d ∷ v) U (i , is) = φT v (tail-at U i) is

lastDim : ∀ k → Vec ℕ (suc (suc k)) → ℕ
lastDim zero    (a ∷ b ∷ []) = b
lastDim (suc k) (d ∷ v)      = lastDim k v

γ : ∀ k → Obj (suc (suc k)) → Obj (suc k)
γ k (v , T) = grp k v , grpT k v T

φ : ∀ k → Obj (suc k) → Obj (suc (suc k))
φ k (v , U) = snoc1 v , φT v U

------------------------------------------------------------------------
-- Small facts about the identity matrix

I-sym : ∀ {n} (x y : Fin n) → I x y ≡ I y x
I-sym zero    zero    = E.refl
I-sym zero    (suc y) = E.refl
I-sym (suc x) zero    = E.refl
I-sym (suc x) (suc y) = I-sym x y

I-inject₁ : ∀ {n} (x y : Fin n) → I (inject₁ x) (inject₁ y) ≡ I x y
I-inject₁ zero    zero    = E.refl
I-inject₁ zero    (suc y) = E.refl
I-inject₁ (suc x) zero    = E.refl
I-inject₁ (suc x) (suc y) = I-inject₁ x y

sum-one : (f : Fin 1 → Carrier) → sum {1} f ≈ f zero
sum-one f = +-identityʳ (f zero)

mul-sum-one : ∀ x (f : Fin 1 → Carrier) → x * sum {1} f ≈ x * f zero
mul-sum-one x f = *-cong refl (sum-one f)

rearr : ∀ x y z u → (x * y) * (z * u) ≈ x * ((y * z) * u)
rearr x y z u = trans (*-assoc x y (z * u)) (*-cong refl (sym (*-assoc y z u)))

-- Σ_c δ(x,c) δ(y,c) = δ(y,x)
sum-II : ∀ {n} (x y : Fin n) → sum {n} (λ c → I x c * I y c) ≈ I y x
sum-II x y = delta-left x (I y)

-- The spectator leg: a leg with the identity matrix is split off.
spectator : ∀ {d es ds} (Ms : Maps es ds) (T : Tensor (d ∷ ds)) i xs →
  act (I {d} ∷ Ms) T (i , xs) ≈ act Ms (tail-at T i) xs
spectator Ms T i xs = delta-left i (λ j → act Ms (tail-at T j) xs)

------------------------------------------------------------------------
-- The two families of matrices

private
  π₁ : ∀ {a} b → Fin (a ×ₙ b) → Fin a
  π₁ {a} b p = proj₁ (remQuot {a} b p)
  π₂ : ∀ {a} b → Fin (a ×ₙ b) → Fin b
  π₂ {a} b p = proj₂ (remQuot {a} b p)

Fdown : ∀ k (v : Vec ℕ (suc (suc k))) →
  Family (suc (lastDim k v)) (toList (snoc1 (grp k v))) (toList v)
Fdown zero    (a ∷ b ∷ []) =
  (λ (c : Fin (suc b)) (p : Fin (a ×ₙ b)) (α : Fin a) → I (π₁ {a} b p) α * I (inject₁ (π₂ {a} b p)) c)
  ∷ (λ (c : Fin (suc b)) (q : Fin 1) (β : Fin b) → I (inject₁ β) c) ∷ []
Fdown (suc k) (d ∷ v) = (λ (_ : Fin (suc (lastDim k v))) → I {d}) ∷ Fdown k v

Fup : ∀ k (v : Vec ℕ (suc (suc k))) →
  Family (suc (lastDim k v)) (toList v) (toList (snoc1 (grp k v)))
Fup zero    (a ∷ b ∷ []) =
  (λ (c : Fin (suc b)) (α : Fin a) (p : Fin (a ×ₙ b)) → I (π₁ {a} b p) α * I (inject₁ (π₂ {a} b p)) c)
  ∷ (λ (c : Fin (suc b)) (β : Fin b) (i : Fin 1) → I (inject₁ β) c) ∷ []
Fup (suc k) (d ∷ v) = (λ (_ : Fin (suc (lastDim k v))) → I {d}) ∷ Fup k v

------------------------------------------------------------------------
-- Down: Σ_c act(A_c) T = φ(γT)

down-base : ∀ a b (T : Tensor (a ∷ b ∷ [])) (p : Fin (a ×ₙ b)) (q : Fin 1) →
  sum {suc b} (λ c → act (at (Fdown zero (a ∷ b ∷ [])) c) T (p , q , tt)) ≈
  T (π₁ {a} b p , π₂ {a} b p , tt)
down-base a b T p q = begin
  sum {suc b} (λ c → sum {a} (λ α → (I a₀ α * I (inject₁ b₀) c) * Z c α))
    ≈⟨ sum-cong-≋ {suc b} (λ c → trans
         (sum-cong-≋ {a} (λ α → *-assoc (I a₀ α) (I (inject₁ b₀) c) (Z c α)))
         (delta-left a₀ (λ α → I (inject₁ b₀) c * Z c α))) ⟩
  sum {suc b} (λ c → I (inject₁ b₀) c * Z c a₀)
    ≈⟨ sum-cong-≋ {suc b} (λ c → *-distribˡ-sum {b} (I (inject₁ b₀) c) (λ β → I (inject₁ β) c * T (a₀ , β , tt))) ⟩
  sum {suc b} (λ c → sum {b} (λ β → I (inject₁ b₀) c * (I (inject₁ β) c * T (a₀ , β , tt))))
    ≈⟨ ∑-comm {suc b} {b} (λ c β → I (inject₁ b₀) c * (I (inject₁ β) c * T (a₀ , β , tt))) ⟩
  sum {b} (λ β → sum {suc b} (λ c → I (inject₁ b₀) c * (I (inject₁ β) c * T (a₀ , β , tt))))
    ≈⟨ sum-cong-≋ {b} (λ β → trans
         (sum-cong-≋ {suc b} (λ c → sym (*-assoc (I (inject₁ b₀) c) (I (inject₁ β) c) (T (a₀ , β , tt)))))
         (trans (sym (*-distribʳ-sum (T (a₀ , β , tt)) (λ c → I (inject₁ b₀) c * I (inject₁ β) c)))
                (*-cong (trans (sum-II (inject₁ b₀) (inject₁ β)) (reflexive (I-inject₁ β b₀))) refl))) ⟩
  sum {b} (λ β → I β b₀ * T (a₀ , β , tt))
    ≈⟨ sum-cong-≋ {b} (λ β → *-comm (I β b₀) (T (a₀ , β , tt))) ⟩
  sum {b} (λ β → T (a₀ , β , tt) * I β b₀)
    ≈⟨ delta-right b₀ (λ β → T (a₀ , β , tt)) ⟩
  T (a₀ , b₀ , tt) ∎
  where
  a₀ = π₁ {a} b p
  b₀ = π₂ {a} b p
  Z : Fin (suc b) → Fin a → Carrier
  Z c α = sum {b} (λ β → I (inject₁ β) c * T (α , β , tt))

down-sum : ∀ k (v : Vec ℕ (suc (suc k))) (T : Tensor (toList v)) x →
  sum {suc (lastDim k v)} (λ c → act (at (Fdown k v) c) T x) ≈ φT (grp k v) (grpT k v T) x
down-sum zero    (a ∷ b ∷ []) T (p , q , tt) = down-base a b T p q
down-sum (suc k) (d ∷ v)      T (i , xs) =
  trans (sum-cong-≋ (λ c → spectator (at (Fdown k v) c) T i xs)) (down-sum k v (tail-at T i) xs)

------------------------------------------------------------------------
-- Up: Σ_c act(A_c) (φ(γT)) = T

up-base : ∀ a b (T : Tensor (a ∷ b ∷ [])) (α : Fin a) (β : Fin b) →
  sum {suc b} (λ c → act (at (Fup zero (a ∷ b ∷ [])) c)
    (φT (grp zero (a ∷ b ∷ [])) (grpT zero (a ∷ b ∷ []) T)) (α , β , tt)) ≈ T (α , β , tt)
up-base a b T α β = begin
  sum {suc b} (λ c → sum {a ×ₙ b} (λ p → (I (π₁ {a} b p) α * I (inject₁ (π₂ {a} b p)) c) *
                                    sum {1} (λ (i : Fin 1) → I (inject₁ β) c * U p)))
    ≈⟨ sum-cong-≋ {suc b} (λ c → sum-cong-≋ {a ×ₙ b} (λ p →
         mul-sum-one (I (π₁ {a} b p) α * I (inject₁ (π₂ {a} b p)) c) (λ (i : Fin 1) → I (inject₁ β) c * U p))) ⟩
  sum {suc b} (λ c → sum {a ×ₙ b} (λ p → (I (π₁ {a} b p) α * I (inject₁ (π₂ {a} b p)) c) * (I (inject₁ β) c * U p)))
    ≈⟨ ∑-comm {suc b} {a ×ₙ b} (λ c p → (I (π₁ {a} b p) α * I (inject₁ (π₂ {a} b p)) c) * (I (inject₁ β) c * U p)) ⟩
  sum {a ×ₙ b} (λ p → sum {suc b} (λ c → (I (π₁ {a} b p) α * I (inject₁ (π₂ {a} b p)) c) * (I (inject₁ β) c * U p)))
    ≈⟨ sum-cong-≋ {a ×ₙ b} (λ p → trans
         (sum-cong-≋ {suc b} (λ c → rearr (I (π₁ {a} b p) α) (I (inject₁ (π₂ {a} b p)) c) (I (inject₁ β) c) (U p)))
         (trans (sym (*-distribˡ-sum {suc b} (I (π₁ {a} b p) α)
                  (λ c → (I (inject₁ (π₂ {a} b p)) c * I (inject₁ β) c) * U p)))
                (*-cong refl (trans (sym (*-distribʳ-sum (U p) (λ c → I (inject₁ (π₂ {a} b p)) c * I (inject₁ β) c)))
                  (*-cong (trans (sum-II (inject₁ (π₂ {a} b p)) (inject₁ β)) (reflexive (I-inject₁ β (π₂ {a} b p)))) refl))))) ⟩
  sum {a ×ₙ b} (λ p → I (π₁ {a} b p) α * (I β (π₂ {a} b p) * U p))
    ≈⟨ sum-combine a {b} _ ⟩
  sum {a} (λ i → sum {b} (λ j → I (π₁ {a} b (combine i j)) α * (I β (π₂ {a} b (combine i j)) * U (combine i j))))
    ≈⟨ sum-cong-≋ {a} (λ i → sum-cong-≋ {b} (λ j → reflexive
         (cong (λ r → I (proj₁ r) α * (I β (proj₂ r) * T (proj₁ r , proj₂ r , tt))) (remQuot-combine {a} {b} i j)))) ⟩
  sum {a} (λ i → sum {b} (λ j → I i α * (I β j * T (i , j , tt))))
    ≈⟨ sum-cong-≋ {a} (λ i → trans (sym (*-distribˡ-sum {b} (I i α) (λ j → I β j * T (i , j , tt))))
         (*-cong refl (delta-left β (λ j → T (i , j , tt))))) ⟩
  sum {a} (λ i → I i α * T (i , β , tt))
    ≈⟨ sum-cong-≋ {a} (λ i → *-comm (I i α) (T (i , β , tt))) ⟩
  sum {a} (λ i → T (i , β , tt) * I i α)
    ≈⟨ delta-right α (λ i → T (i , β , tt)) ⟩
  T (α , β , tt) ∎
  where
  U : Fin (a ×ₙ b) → Carrier
  U p = T (π₁ {a} b p , π₂ {a} b p , tt)

up-sum : ∀ k (v : Vec ℕ (suc (suc k))) (T : Tensor (toList v)) x →
  sum {suc (lastDim k v)} (λ c → act (at (Fup k v) c) (φT (grp k v) (grpT k v T)) x) ≈ T x
up-sum zero    (a ∷ b ∷ []) T (α , β , tt) = up-base a b T α β
up-sum (suc k) (d ∷ v)      T (i , xs) =
  trans (sum-cong-≋ (λ c → spectator (at (Fup k v) c) (φT (grp (suc k) (d ∷ v)) (grpT (suc k) (d ∷ v) T)) i xs))
        (up-sum k v (tail-at T i) xs)
