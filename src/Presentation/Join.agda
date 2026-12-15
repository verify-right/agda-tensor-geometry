{-# OPTIONS --safe --without-K #-}
-- Join of kernel-presented subspaces.
--
-- For A = ker R and B = ker S in F^n, let J = [K_R | K_S] (n × (a+b), `catC`), the column
-- concatenation of the kernel generators. By `Presentation.Image`, the annihilator Nᵀ of J presents
-- the column space of J, which is A + B:
--     v ∈ ker Nᵀ  ⇔  ∃ u ∈ A, w ∈ B. v = u + w.                 (`join-intro`, `join-elim`)
-- The sum is least: if A ⊆ C and B ⊆ C then ker Nᵀ ⊆ C (`join-least`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.Join {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc)
open import Data.Fin.Base as Fin using (splitAt; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (_≟_; splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; module Solve; Kernel)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; generators-span)
import Presentation.Image isField inverse nontrivial as Image
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Field) using (*-distribˡ-sum)
open CommutativeRing Field using (_*_; 0#; +-assoc; +-identityˡ; distribˡ) renaming (_+_ to _⊞_)

-- Column concatenation.
catC : ∀ {n a b} → Matrix n a → Matrix n b → Matrix n (a ℕ.+ b)
catC {a = a} U V i j = [ U i , V i ] (splitAt a j)

-- Sums over a concatenated index set.
sum-split : ∀ a {b} (f : Fin (a ℕ.+ b) → Fin q) →
  sum f ≡ sum (λ j → f (j ↑ˡ b)) ⊞ sum (λ j → f (a ↑ʳ j))
sum-split zero f = sym (+-identityˡ _)
sum-split (suc a) f = trans (cong (f Fin.zero ⊞_) (sum-split a (λ j → f (Fin.suc j)))) (sym (+-assoc _ _ _))

dot-cat : ∀ {n a b} (U : Matrix n a) (V : Matrix n b) i (y : Row (a ℕ.+ b)) →
  dot (catC U V i) y ≡ dot (U i) (λ j → y (j ↑ˡ b)) ⊞ dot (V i) (λ j → y (a ↑ʳ j))
dot-cat {a = a} {b} U V i y = trans (sum-split a (λ j → catC U V i j * y j))
  (cong₂ _⊞_ (sum-cong-≋ (λ j → cong (λ t → [ U i , V i ] t * y (j ↑ˡ b)) (splitAt-↑ˡ a j b)))
             (sum-cong-≋ (λ j → cong (λ t → [ U i , V i ] t * y (a ↑ʳ j)) (splitAt-↑ʳ a b j))))

open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (kernel-generators)
open CommutativeRing Field using (+-identityʳ)

dot-add-vec : ∀ {n} (r u w : Row n) → dot r (λ j → u j ⊞ w j) ≡ dot r u ⊞ dot r w
dot-add-vec {n} r u w = trans (sum-cong-≋ {n} (λ j → distribˡ (r j) (u j) (w j))) (∑-distrib-+ {n} _ _)

-- Combinations of the kernel generators of T lie in ker T.
gen-kernel : ∀ {k n} (T : Matrix k n) (y : Row (Solve.nullity T)) → Kernel T (λ l → dot (K T l) y)
gen-kernel T y i = trans (sym (Product.assoc T (K T) i y)) (Image.dot-zeroRow _ y (kernel-generators T i))

module _ {m s n : ℕ} (R : Matrix m n) (S : Matrix s n) where
  private
    KR = K R
    KS = K S
    νR = Solve.nullity R
    νS = Solve.nullity S
    J : Matrix n (νR ℕ.+ νS)
    J = catC KR KS

  -- The constraints presenting ker R + ker S.
  joinC = Image.annihilator J

  join-elim : ∀ v → Kernel joinC v →
    Σ (Row n) λ u → Σ (Row n) λ w → Kernel R u × Kernel S w × (∀ i → v i ≡ u i ⊞ w i)
  join-elim v ann with Image.annihilated⇒colspace J v ann
  ... | y , jy = u , w , gen-kernel R y₁ , gen-kernel S y₂ , λ i → trans (sym (jy i)) (dot-cat KR KS i y)
    where
    y₁ : Row νR
    y₁ j = y (j ↑ˡ νS)
    y₂ : Row νS
    y₂ j = y (νR ↑ʳ j)
    u w : Row n
    u l = dot (KR l) y₁
    w l = dot (KS l) y₂

  join-intro : ∀ u w → Kernel R u → Kernel S w → Kernel joinC (λ i → u i ⊞ w i)
  join-intro u w ku kw = Image.colspace⇒annihilated J _ (y , jy)
    where
    y : Row (νR ℕ.+ νS)
    y j = [ (λ l → dot (Coord R l) u) , (λ l → dot (Coord S l) w) ] (splitAt νR j)
    y₁≡ : ∀ j → y (j ↑ˡ νS) ≡ dot (Coord R j) u
    y₁≡ j = cong [ (λ l → dot (Coord R l) u) , (λ l → dot (Coord S l) w) ] (splitAt-↑ˡ νR j νS)
    y₂≡ : ∀ j → y (νR ↑ʳ j) ≡ dot (Coord S j) w
    y₂≡ j = cong [ (λ l → dot (Coord R l) u) , (λ l → dot (Coord S l) w) ] (splitAt-↑ʳ νR νS j)
    jy : ∀ i → dot (J i) y ≡ u i ⊞ w i
    jy i = trans (dot-cat KR KS i y)
             (cong₂ _⊞_ (trans (dot-cong (KR i) y₁≡) (generators-span R u ku i))
                        (trans (dot-cong (KS i) y₂≡) (generators-span S w kw i)))

  -- Least upper bound.
  join-least : ∀ {c} (C : Matrix c n) → (∀ x → Kernel R x → Kernel C x) → (∀ x → Kernel S x → Kernel C x) →
               ∀ v → Kernel joinC v → Kernel C v
  join-least C hR hS v ann i with join-elim v ann
  ... | u , w , ku , kw , eq = trans (dot-cong (C i) eq)
                                 (trans (dot-add-vec (C i) u w) (trans (cong₂ _⊞_ (hR u ku i) (hS w kw i)) (+-identityʳ 0#)))

  private
    zero-kernel : ∀ {k} (T : Matrix k n) → Kernel T (λ _ → 0#)
    zero-kernel T i = Image.dot-zeroVec (T i)

  join-upperˡ : ∀ x → Kernel R x → Kernel joinC x
  join-upperˡ x kx i = trans (dot-cong (joinC i) (λ j → sym (+-identityʳ (x j)))) (join-intro x (λ _ → 0#) kx (zero-kernel S) i)

  join-upperʳ : ∀ x → Kernel S x → Kernel joinC x
  join-upperʳ x kx i = trans (dot-cong (joinC i) (λ j → sym (+-identityˡ (x j)))) (join-intro (λ _ → 0#) x (zero-kernel R) kx i)
