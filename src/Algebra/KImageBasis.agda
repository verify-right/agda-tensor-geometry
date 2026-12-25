{-# OPTIONS --safe --without-K #-}
-- An explicit basis of the image of a matrix over a field K that is equivalent to a partial permutation matrix.
--
-- If U·A·V = N and N is a partial permutation matrix with r ones at (ι a, κ a), then the image of A on K^n has the
-- basis  b_a = U⁻¹ e_{ι a}  (a < r): `ImageBasis A r` records that every b_a is a value of A, that the b_a are
-- linearly independent, and that every value of A is a linear combination of them.
-- Together with `Algebra.KCokernelCoordinates` (the cokernel has m − r coordinates) this is rank–nullity with an explicit basis.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3 (rank–nullity);
--            F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. VI §2 (equivalence of matrices).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
module Algebra.KImageBasis {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K))) where

open import Level using (_⊔_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FP
open import Data.Bool.Base using (Bool; true; false)
open import Data.Sum.Base using (_⊎_)
open import Data.Empty using (⊥; ⊥-elim)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
import Algebra.FinComplement as FC
import Matrix.Base (CommutativeRing.semiring K) as KB
import Matrix.Equivalence K as EK
open import Algebra.KCoordinateDimension K zero? inv nz1
open import Algebra.KCokernelCoordinates K zero? inv nz1
open import Matrix.PartialPermutation K using (PP)
open CommutativeRing K using (Carrier; 0#; 1#; _+_; _*_; _≈_; refl; trans; sym; +-cong; *-cong; +-identityˡ; zeroˡ; zeroʳ; reflexive; *-comm)

-- `b a` (a < r) are values of A, independent, and span the values of A.
record ImageBasis {m n} (A : KB.Matrix m n) (r : ℕ) : Set (c ⊔ ℓ) where
  field
    basis : Fin r → Col m
    in-image : ∀ a → ∃ λ (x : Col n) → act A x ≋ basis a
    independent : ∀ (d : Fin r → Carrier) → colsum r (λ a → d a · basis a) ≋ O → ∀ a → d a ≈ 0#
    spanning : ∀ (x : Col n) → ∃ λ (d : Fin r → Carrier) → act A x ≋ colsum r (λ a → d a · basis a)

------------------------------------------------------------------------
-- Linear algebra of `act`

-- unit column e_j
unit : ∀ {n} → Fin n → Col n
unit j k = δ j k

δ-sym : ∀ {n} (s t : Fin n) → δ s t ≡ δ t s
δ-sym Fin.zero Fin.zero = P.refl
δ-sym Fin.zero (Fin.suc t) = P.refl
δ-sym (Fin.suc s) Fin.zero = P.refl
δ-sym (Fin.suc s) (Fin.suc t) = δ-sym s t

act-unit : ∀ {m n} (M : KB.Matrix m n) (j : Fin n) → act M (unit j) ≋ (λ i → M i j)
act-unit {n = n} M j i =
  trans (sumᴷ-cong n (λ k → *-cong refl (reflexive (δ-sym j k)))) (sumᴷ-δ (λ k → M i k) j)

act-colsum : ∀ {m n} (M : KB.Matrix m n) t (f : Fin t → Col n) → act M (colsum t f) ≋ colsum t (λ a → act M (f a))
act-colsum M ℕ.zero f i = act-O M i
act-colsum M (ℕ.suc t) f i =
  trans (act-cong M {colsum (ℕ.suc t) f} {f Fin.zero ⊞ colsum t (λ a → f (Fin.suc a))} (λ _ → refl) i)
    (trans (act-⊞ M (f Fin.zero) (colsum t (λ a → f (Fin.suc a))) i)
      (+-cong refl (act-colsum M t (λ a → f (Fin.suc a)) i)))

act-scaled-colsum : ∀ {m n} (M : KB.Matrix m n) t (d : Fin t → Carrier) (f : Fin t → Col n) →
  act M (colsum t (λ a → d a · f a)) ≋ colsum t (λ a → d a · act M (f a))
act-scaled-colsum M t d f i =
  trans (act-colsum M t (λ a → d a · f a) i) (sumᴷ-cong t (λ a → act-· M (d a) (f a) i))

------------------------------------------------------------------------
-- Image basis of a partial permutation matrix: the unit columns e_{ι a}

module _ {m n r} (N : KB.Matrix m n) (pp : PP N r) where
  open PP pp

  -- N e_{κ a} = e_{ι a}
  col-κ : ∀ a → act N (unit (κ a)) ≋ unit (ι a)
  col-κ a i = trans (act-unit N (κ a) i) (go i)
    where
    go : ∀ i → N i (κ a) ≈ δ (ι a) i
    go i with ι a FP.≟ i
    ... | yes P.refl = trans (hit a) (reflexive (P.sym (δ-refl (ι a))))
    ... | no ne = trans (miss i (κ a) (λ b eq eq′ → ne (P.trans (P.cong ι (P.sym (κ-inj eq′))) eq)))
                        (reflexive (P.sym (δ-off ne)))

  data Split (i : Fin m) : Set where
    inside : ∀ b → ι b ≡ i → Split i
    outside : (∀ a → ι a ≡ i → ⊥) → Split i

  split : ∀ i → Split i
  split i = go (FC.inImg ι ι-inj i) P.refl
    where
    go : ∀ b → FC.inImg ι ι-inj i ≡ b → Split i
    go true eq with FC.inImg⇒ ι ι-inj eq
    ... | b , e = inside b e
    go false eq = outside (λ a e → true≢false (P.trans (P.sym (P.subst (λ z → FC.inImg ι ι-inj z ≡ true) e (FC.⇒inImg ι ι-inj a))) eq))
      where
      true≢false : true ≡ false → ⊥
      true≢false ()

  eval-ι : ∀ (d : Fin r → Carrier) b → colsum r (λ a → d a · unit (ι a)) (ι b) ≈ d b
  eval-ι d b = trans (sumᴷ-cong r (λ a → *-cong refl (reflexive (δ-inj ι ι-inj a b)))) (sumᴷ-δ d b)

  eval-off : ∀ (d : Fin r → Carrier) i → (∀ a → ι a ≡ i → ⊥) → colsum r (λ a → d a · unit (ι a)) i ≈ 0#
  eval-off d i h = sumᴷ-zero r _ (λ a → trans (*-cong refl (reflexive (δ-off (h a)))) (zeroʳ _))

  act-off : ∀ i → (∀ a → ι a ≡ i → ⊥) → ∀ x → act N x i ≈ 0#
  act-off i h x = sumᴷ-zero n _ (λ j → trans (*-cong (miss i j (λ a eq _ → h a eq)) refl) (zeroˡ _))

  -- a column vanishing outside the image of ι is the sum of its entries at ι a times e_{ι a}
  expand-ι : ∀ (z : Col m) → (∀ i → (∀ a → ι a ≡ i → ⊥) → z i ≈ 0#) → z ≋ colsum r (λ a → z (ι a) · unit (ι a))
  expand-ι z off i with split i
  ... | inside b P.refl = sym (eval-ι (λ a → z (ι a)) b)
  ... | outside h = trans (off i h) (sym (eval-off (λ a → z (ι a)) i h))

------------------------------------------------------------------------
-- Transport along an equivalence N = (U · A) · V

module _ {m n r} {A N : KB.Matrix m n} (E : EK.Equivalent A N) (pp : PP N r) where
  open EK.Equivalent E renaming (left-factor to U; right-factor to V)
  open PP pp
  private
    U′ = EK.Invertible.inverse left-invertible
    V′ = EK.Invertible.inverse right-invertible
    UU′ : U KB.· U′ KB.≋ KB.I
    UU′ = EK.Invertible.right left-invertible
    U′U : U′ KB.· U KB.≋ KB.I
    U′U = EK.Invertible.left left-invertible
    VV′ : V KB.· V′ KB.≋ KB.I
    VV′ = EK.Invertible.right right-invertible

    N-act : ∀ x → act N x ≋ act U (act A (act V x))
    N-act x i = trans (sym (act≋ certificate x i))
      (trans (act-assoc (U KB.· A) V x i)
        (trans (act-assoc U A (act V x) i) refl))

    b : Fin r → Col m
    b a = act U′ (unit (ι a))

    -- U (A x) = N (V⁻¹ x)
    UA-N : ∀ x → act U (act A x) ≋ act N (act V′ x)
    UA-N x k = trans (act-cong U (λ l → act-cong A (λ p → sym (act-inv VV′ x p)) l) k) (sym (N-act (act V′ x) k))

  image-basis : ImageBasis A r
  image-basis = record
    { basis = b
    ; in-image = λ a → act V (unit (κ a)) , λ i →
        trans (sym (act-inv U′U (act A (act V (unit (κ a)))) i))
          (trans (act-cong U′ (λ k → sym (N-act (unit (κ a)) k)) i) (act-cong U′ (col-κ N pp a) i))
    ; independent = λ d h a →
        trans (sym (eval-ι N pp d a))
          (trans (sym (sumᴷ-cong r (λ s → *-cong refl (act-inv UU′ (unit (ι s)) (ι a)))))
            (trans (sym (act-scaled-colsum U r d b (ι a)))
              (trans (act-cong U h (ι a)) (act-O U (ι a)))))
    ; spanning = λ x → (λ a → act U (act A x) (ι a)) , λ i →
        trans (sym (act-inv U′U (act A x) i))
          (trans (act-cong U′ (expand-ι N pp (act U (act A x)) (λ k h → trans (UA-N x k) (act-off N pp k h _))) i)
                 (act-scaled-colsum U′ r (λ a → act U (act A x) (ι a)) (λ a → unit (ι a)) i))
    }
