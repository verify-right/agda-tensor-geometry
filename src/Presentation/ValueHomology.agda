{-# OPTIONS --safe --without-K #-}
-- Homology of the product value complex, explicitly.
--
-- Value families C(A, B) satisfying the product constraints form a complex under the differential of
-- `ProductChainDifferential.dC`. Its coefficient description (`chain-values`, `embed-differential`) is the flat complex of
-- `GradedKunnethBridge`, which contracts onto (R^{m₁·m₂}, 0). Transporting the contraction gives, for the value complex,
--   * representatives `rep` : R^{m₁m₂} → admissible cycles, the embedding of ι y,
--   * class map `cls` : admissible families → R^{m₁m₂}, π of the coefficients,
-- with cls (rep y) = y (`cls-rep`), every admissible cycle z equal to rep (cls z) plus a boundary (`witness`), and rep y a
-- boundary only if y = 0 (`rep-faithful`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.ValueHomology {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {m m′ r s n p : ℕ} (Rs : Fin m → Fin r → Fin n → Fin q) (Ss : Fin m′ → Fin s → Fin p → Fin q) where

open import Data.Fin.Properties using (_≟_; combine-remQuot)
open import Data.Fin.Base using (combine; remQuot)
open import Data.Product.Base using (_,_; _×_; Σ; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; cong; cong₂; trans; sym)
import Data.Nat.Base as N
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Matrix)
open import Presentation.FlatCoefficients isField inverse nontrivial Rs Ss
open import Presentation.GradedKunnethBridge isField inverse nontrivial Rs Ss
open import Presentation.ProductChainDifferential isField inverse nontrivial Rs Ss using (Coef; coefficient-differential; embed-differential; embedC)

-- The coefficient family of a flat vector.
cfam : (Fin (a N.* b) → Fin q) → ∀ A B → Coef A B
cfam x = unflatten (λ i j → x (combine i j))

-- The vector of a flat coefficient family is recovered pointwise.
vec-cfam : ∀ x y → vecOf (flatten (cfam x)) y ≡ x y
vec-cfam x y = trans (cong (λ t → flatten (cfam x) (proj₁ t) (proj₂ t)) refl)
  (trans (flatten-unflatten (λ i j → x (combine i j)) (proj₁ (remQuot {a} b y)) (proj₂ (remQuot {a} b y)))
    (cong x (combine-remQuot {a} b y)))

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.SpecialContraction using (SpecialContraction; _⟨$⟩_; AddMap)
import Algebra.SpecialContraction as SCM
import Presentation.TensorIntersection isField inverse nontrivial as TI
open import Presentation.ProductArrangementChains isField inverse nontrivial Rs Ss using (stackU; chain-values; values-admissible)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)
open import Presentation.DeletionMatrix Field using (Subset)
open CommutativeRing Field using (0#)
module SC = SpecialContraction product-contraction

-- Representatives and class map on value families.
rep : (Fin _ → Fin q) → ∀ (A : Subset m) (B : Subset m′) → _
rep y A B = TI.embed (stackU Rs A) (stackU Ss B) (cfam (SC.ι ⟨$⟩ y) A B)

cls : (∀ (A : Subset m) (B : Subset m′) → _) → _
cls C = SC.π ⟨$⟩ vecOf (flatten (λ A B → TI.coefficients (stackU Rs A) (stackU Ss B) (C A B)))

open import Finite.SubsetBlocks using (locate)

vec-cong : ∀ {c c′ : ∀ A B → Coef A B} → (∀ A B k l → c A B k l ≡ c′ A B k l) → ∀ y → vecOf (flatten c) y ≡ vecOf (flatten c′) y
vec-cong e y = e _ _ _ _

-- The class of a representative is the original vector.
cls-rep : ∀ y i → cls (rep y) i ≡ y i
cls-rep y i = trans (AddMap.cong SC.π (λ y′ → trans (vec-cong (λ A B k l → TI.coefficients-embed (stackU Rs A) (stackU Ss B) (cfam (SC.ι ⟨$⟩ y) A B) k l) y′)
                                                      (vec-cfam (SC.ι ⟨$⟩ y) y′)) i)
                    (SC.πι y i)

open import Presentation.ProductChainDifferential isField inverse nontrivial Rs Ss using (dC)
open import Algebra.SpecialContraction using (module Homology)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (zero-left; zero-right)
import Data.Fin.Base
open import Algebra.MatrixContraction Field using (act)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ)

module H = Homology product-contraction product-vanish

-- The embedding of the zero coefficient matrix is zero.
embed-zero : ∀ (A : Subset m) (B : Subset m′) (c : Coef A B) → (∀ i j → c i j ≡ 0#) → ∀ i j → TI.embed (stackU Rs A) (stackU Ss B) c i j ≡ 0#
embed-zero A B c z i j = zero-left {A = K (stackU Rs A) ∙ c} (K ((stackU Ss B ᵀ) ᵀ) ᵀ) (zero-right (K (stackU Rs A)) {B = c} z) i j

-- Representatives are cycles of the value complex.
rep-cycle : ∀ y A B i j → dC (rep y) A B i j ≡ 0#
rep-cycle y A B i j = trans (sym (embed-differential (cfam (SC.ι ⟨$⟩ y)) A B i j)) (embed-zero A B _ (λ k l → trans (tensor-differential (cfam (SC.ι ⟨$⟩ y)) A B k l)
    (trans (AddMap.cong (act dT) (vec-cfam (SC.ι ⟨$⟩ y)) _) (H.rep-cycle y _))) i j)

open import Presentation.ProductChainDifferential isField inverse nontrivial Rs Ss using (msum; msc; madd)
open import Presentation.DeletionMatrix Field using (D; sumV; sumV-cong)
open import Presentation.ProductSubsets Field using (σ)
open CommutativeRing Field using (_*_; _+_)

-- dC respects entrywise equality of families.
dC-cong : ∀ {C C′ : Subset m → Subset m′ → _} → (∀ A B i j → C A B i j ≡ C′ A B i j) → ∀ A B i j → dC C A B i j ≡ dC C′ A B i j
dC-cong e A B i j = cong₂ _+_
  (sumV-cong (λ A′ → cong (D A A′ *_) (e A′ B i j)))
  (sumV-cong (λ A′ → cong (σ A A′ *_) (sumV-cong (λ B′ → cong (D B B′ *_) (e A′ B′ i j)))))

open import Finite.SubsetBlocks using (inject-locate; inject)

-- The flat vector of the coefficient differential is the tensor differential of the flat vector.
vec-diff : ∀ (c : ∀ A B → Coef A B) y →
  vecOf (flatten (coefficient-differential c)) y ≡ (act dT ⟨$⟩ vecOf (flatten c)) y
vec-diff c y = trans (tensor-differential c (proj₁ (locate νA i)) (proj₁ (locate μB j)) (proj₂ (locate νA i)) (proj₂ (locate μB j)))
  (cong (λ t → (act dT ⟨$⟩ vecOf (flatten c)) t)
    (trans (cong₂ combine (inject-locate νA i) (inject-locate μB j)) (combine-remQuot {a} b y)))
  where
  i = proj₁ (remQuot {a} b y)
  j = proj₂ (remQuot {a} b y)

open import Presentation.ProductArrangementChains isField inverse nontrivial Rs Ss using (ProductConstrained)

Admissible : (Subset m → Subset m′ → _) → Set
Admissible w = ∀ A B → ProductConstrained A B (w A B)

-- Coefficients of the differential of an admissible family are the coefficient differential of its coefficients.
coefficients-dC : ∀ w → Admissible w → ∀ A B k l →
  TI.coefficients (stackU Rs A) (stackU Ss B) (dC w A B) k l
  ≡ coefficient-differential (λ A′ B′ → TI.coefficients (stackU Rs A′) (stackU Ss B′) (w A′ B′)) A B k l
coefficients-dC w adm A B k l =
  trans (TI.coefficients-cong (stackU Rs A) (stackU Ss B)
          (λ i j → trans (dC-cong (λ A′ B′ i′ j′ → sym (chain-values A′ B′ (w A′ B′) (adm A′ B′) i′ j′)) A B i j)
                         (sym (embed-differential (λ A′ B′ → TI.coefficients (stackU Rs A′) (stackU Ss B′) (w A′ B′)) A B i j))) k l)
        (TI.coefficients-embed (stackU Rs A) (stackU Ss B) _ k l)

-- A boundary of an admissible family has class zero.
cls-boundary : ∀ w → Admissible w → ∀ i → cls (dC w) i ≡ 0#
cls-boundary w adm i = trans (AddMap.cong SC.π (λ y → trans (vec-cong (coefficients-dC w adm) y) (vec-diff _ y)) i)
                             (H.π-boundary (vecOf (flatten (λ A B → TI.coefficients (stackU Rs A) (stackU Ss B) (w A B)))) i)

open import LinearAlgebra.TensorKernel isField inverse nontrivial using (∙-congˡ; ∙-congʳ)

cls-cong : ∀ {C C′ : Subset m → Subset m′ → _} → (∀ A B i j → C A B i j ≡ C′ A B i j) → ∀ i → cls C i ≡ cls C′ i
cls-cong e i = AddMap.cong SC.π (λ y → vec-cong (λ A B k l → TI.coefficients-cong (stackU Rs A) (stackU Ss B) (e A B) k l) y) i

-- A representative is a boundary of an admissible family only if its vector is zero.
rep-faithful : ∀ y w → Admissible w → (∀ A B i j → rep y A B i j ≡ dC w A B i j) → ∀ i → y i ≡ 0#
rep-faithful y w adm e i = trans (sym (cls-rep y i)) (trans (cls-cong e i) (cls-boundary w adm i))

vec-at : ∀ (c : ∀ A B → Coef A B) A B k l → vecOf (flatten c) (combine (inject νA A k) (inject μB B l)) ≡ c A B k l
vec-at c A B k l = trans (vec-combine (flatten c) (inject νA A k) (inject μB B l)) (unflatten-flatten c A B k l)

embed-cong : ∀ (A : Subset m) (B : Subset m′) {c c′ : Coef A B} → (∀ i j → c i j ≡ c′ i j) →
  ∀ i j → TI.embed (stackU Rs A) (stackU Ss B) c i j ≡ TI.embed (stackU Rs A) (stackU Ss B) c′ i j
embed-cong A B e = ∙-congˡ {A = K (stackU Rs A) ∙ _} {A′ = K (stackU Rs A) ∙ _} (K ((stackU Ss B ᵀ) ᵀ) ᵀ) (∙-congʳ (K (stackU Rs A)) e)

coefficients-zero : ∀ (A : Subset m) (B : Subset m′) (C : Matrix n p) → (∀ i j → C i j ≡ 0#) → ∀ k l → TI.coefficients (stackU Rs A) (stackU Ss B) C k l ≡ 0#
coefficients-zero A B C z k l = zero-left {A = Coord (stackU Rs A) ∙ C} (Coord ((stackU Ss B ᵀ) ᵀ) ᵀ) (zero-right (Coord (stackU Rs A)) {B = C} z) k l

Fam : Set
Fam = Subset m → Subset m′ → Matrix n p

vec-zero : ∀ (E : Fam) → (∀ A B i j → E A B i j ≡ 0#) → ∀ y → vecOf (flatten (λ A B → TI.coefficients (stackU Rs A) (stackU Ss B) (E A B))) y ≡ 0#
vec-zero E ez y = coefficients-zero (proj₁ (locate νA (proj₁ (remQuot {a} b y)))) (proj₁ (locate μB (proj₂ (remQuot {a} b y))))
  (E (proj₁ (locate νA (proj₁ (remQuot {a} b y)))) (proj₁ (locate μB (proj₂ (remQuot {a} b y)))))
  (ez _ _) (proj₂ (locate νA (proj₁ (remQuot {a} b y)))) (proj₂ (locate μB (proj₂ (remQuot {a} b y))))

-- An admissible cycle of class zero is a boundary of an admissible family.
cycle-boundary : ∀ (z : Fam) → Admissible z → (∀ A B i j → dC z A B i j ≡ 0#) → (∀ i → cls z i ≡ 0#) →
  Σ Fam λ w → Admissible w × (∀ A B i j → z A B i j ≡ dC w A B i j)
cycle-boundary z adm cyc cl0 = embedC cw , (λ A B → values-admissible A B (cfam (SC.h ⟨$⟩ x) A B)) , eq
  where
  c : ∀ A B → Coef A B
  c A B = TI.coefficients (stackU Rs A) (stackU Ss B) (z A B)
  x = vecOf (flatten c)
  cw = cfam (SC.h ⟨$⟩ x)
  cycle-x : ∀ y → (act dT ⟨$⟩ x) y ≡ 0#
  cycle-x y = trans (sym (vec-diff c y)) (trans (vec-cong (λ A B k l → sym (coefficients-dC z adm A B k l)) y) (vec-zero (dC z) cyc y))
  detects = H.π-detects x cycle-x cl0
  cdw : ∀ A B k l → coefficient-differential cw A B k l ≡ c A B k l
  cdw A B k l = trans (tensor-differential cw A B k l)
    (trans (AddMap.cong (act dT) (vec-cfam (SC.h ⟨$⟩ x)) _) (trans (sym (detects _)) (vec-at c A B k l)))
  eq : ∀ A B i j → z A B i j ≡ dC (embedC cw) A B i j
  eq A B i j = trans (sym (chain-values A B (z A B) (adm A B) i j))
    (trans (embed-cong A B (λ k l → sym (cdw A B k l)) i j) (embed-differential cw A B i j))

open import LinearAlgebra.Elimination isField _≟_ inverse using (dot; dot-add)
open import LinearAlgebra.DotAlgebra isField inverse nontrivial using (dot-+ʳ)

-- The embedding is additive.
embed-+ : ∀ (A : Subset m) (B : Subset m′) (c e : Coef A B) i j →
  TI.embed (stackU Rs A) (stackU Ss B) (λ k l → c k l + e k l) i j
  ≡ TI.embed (stackU Rs A) (stackU Ss B) c i j + TI.embed (stackU Rs A) (stackU Ss B) e i j
embed-+ A B c e i j = trans
  (∙-congˡ {A = L ∙ (λ k l → c k l + e k l)} {A′ = λ a b → (L ∙ c) a b + (L ∙ e) a b} R′
     (λ a b → dot-+ʳ (L a) (λ k → c k b) (λ k → e k b)) i j)
  (dot-add ((L ∙ c) i) ((L ∙ e) i) (λ l → R′ l j))
  where
  L = K (stackU Rs A)
  R′ = K ((stackU Ss B ᵀ) ᵀ) ᵀ

-- Every admissible cycle is its representative plus a boundary.
decomposition : ∀ (z : Fam) → Admissible z → (∀ A B i j → dC z A B i j ≡ 0#) →
  Σ Fam λ w → Admissible w × (∀ A B i j → z A B i j ≡ rep (cls z) A B i j + dC w A B i j)
decomposition z adm cyc = embedC cw , (λ A B → values-admissible A B (cfam (SC.h ⟨$⟩ x) A B)) , eq
  where
  c : ∀ A B → Coef A B
  c A B = TI.coefficients (stackU Rs A) (stackU Ss B) (z A B)
  x = vecOf (flatten c)
  cw = cfam (SC.h ⟨$⟩ x)
  r₀ = cfam (SC.ι ⟨$⟩ (SC.π ⟨$⟩ x))
  cycle-x : ∀ y → (act dT ⟨$⟩ x) y ≡ 0#
  cycle-x y = trans (sym (vec-diff c y)) (trans (vec-cong (λ A B k l → sym (coefficients-dC z adm A B k l)) y) (vec-zero (dC z) cyc y))
  split : ∀ A B k l → c A B k l ≡ r₀ A B k l + coefficient-differential cw A B k l
  split A B k l = trans (sym (vec-at c A B k l)) (trans (sym (H.witness x cycle-x _))
    (cong (r₀ A B k l +_) (trans (sym (AddMap.cong (act dT) (vec-cfam (SC.h ⟨$⟩ x)) _)) (sym (tensor-differential cw A B k l)))))
  eq : ∀ A B i j → z A B i j ≡ rep (cls z) A B i j + dC (embedC cw) A B i j
  eq A B i j = trans (sym (chain-values A B (z A B) (adm A B) i j))
    (trans (embed-cong A B (split A B) i j)
      (trans (embed-+ A B (r₀ A B) (coefficient-differential cw A B) i j)
        (cong (rep (cls z) A B i j +_) (embed-differential cw A B i j))))
