{-# OPTIONS --safe --without-K #-}
-- A basis of the image of a matrix over a field K.
--
-- If U·M·V = N with U, V invertible and N a partial permutation matrix with r ones (ι a, κ a), then the r columns
--   b a = U⁻¹ e_{ι a}
-- form a basis of the column space of M:
--   * membership: b a = M x  for x = V e_{κ a};
--   * independence: Σ cₐ bₐ = 0 implies every cₐ = 0;
--   * span: M x = Σ cₐ bₐ  with  cₐ = (V⁻¹ x)(κ a).
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3 (rank–nullity);
--            F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. VI §2 (equivalence of matrices).
open import Algebra.Bundles using (CommutativeRing)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary using (¬_; Dec; yes; no)
module Algebra.KImageBasis {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K))) where

open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FP
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
import Matrix.Base (CommutativeRing.semiring K) as KB
import Matrix.Equivalence K as EK
open import Algebra.KCoordinateDimension K zero? inv nz1
open import Algebra.KCokernelCoordinates K zero? inv nz1
open CommutativeRing K using (Carrier; 0#; 1#; _+_; _*_; _≈_; refl; trans; sym; +-cong; *-cong; zeroˡ; zeroʳ; *-comm; reflexive)
open import Matrix.PartialPermutation K using (PP)

-- a matrix acts on a sum of columns termwise
act-colsum : ∀ {m n} (P : KB.Matrix m n) t (f : Fin t → Col n) →
  act P (colsum t f) ≋ colsum t (λ a → act P (f a))
act-colsum P ℕ.zero f = act-O P
act-colsum P (suc t) f i =
  trans (act-cong P {colsum (suc t) f} {f Fin.zero ⊞ colsum t (λ a → f (Fin.suc a))} (λ _ → refl) i)
  (trans (act-⊞ P (f Fin.zero) (colsum t (λ a → f (Fin.suc a))) i)
         (+-cong refl (act-colsum P t (λ a → f (Fin.suc a)) i)))

module _ {m n r} {M N : KB.Matrix m n} (E : EK.Equivalent M N) (pp : PP N r) where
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

    N-act : ∀ x → act N x ≋ act U (act M (act V x))
    N-act x i = trans (sym (act≋ certificate x i))
      (trans (act-assoc (U KB.· M) V x i) (act-assoc U M (act V x) i))

    -- M (V z) = U⁻¹ (N z)
    M-act : ∀ z → act M (act V z) ≋ act U′ (act N z)
    M-act z i = trans (sym (act-inv U′U (act M (act V z)) i))
                      (act-cong U′ (λ j → sym (N-act z j)) i)

  -- standard columns
  eι : Fin r → Col m
  eι a i = δ (ι a) i

  eκ : Fin r → Col n
  eκ a j = δ j (κ a)

  private
    row-img : ∀ a₀ j → N (ι a₀) j ≈ δ j (κ a₀)
    row-img a₀ j with j FP.≟ κ a₀
    ... | yes P.refl = trans (hit a₀) (reflexive (P.sym (δ-refl (κ a₀))))
    ... | no ne = trans (miss (ι a₀) j (λ a eq eq′ → ne (P.sym (P.subst (λ z → κ z ≡ j) (ι-inj eq) eq′))))
                        (reflexive (P.sym (δ-off ne)))

    -- N y = Σₐ y(κ a) e_{ι a}
    N-span : ∀ y → act N y ≋ colsum r (λ a → y (κ a) · eι a)
    N-span y i with FP.any? (λ a → ι a FP.≟ i)
    ... | yes (a₀ , P.refl) =
      trans (sumᴷ-cong n (λ j → trans (*-cong (row-img a₀ j) refl) (*-comm _ _)))
      (trans (sumᴷ-δ y (κ a₀))
      (trans (sym (sumᴷ-δ (λ a → y (κ a)) a₀))
             (sumᴷ-cong r (λ a → *-cong refl (reflexive (P.sym (δ-inj ι ι-inj a a₀)))))))
    ... | no ne =
      trans (sumᴷ-zero n _ (λ j → trans (*-cong (miss i j (λ a eq _ → ne (a , eq))) refl) (zeroˡ _)))
            (sym (sumᴷ-zero r _ (λ a → trans (*-cong refl (reflexive (δ-off (λ eq → ne (a , eq))))) (zeroʳ _))))

    -- N e_{κ a} = e_{ι a}
    N-column : ∀ a → act N (eκ a) ≋ eι a
    N-column a i =
      trans (N-span (eκ a) i)
      (trans (sumᴷ-cong r (λ b → trans (*-cong (reflexive (δ-inj κ κ-inj b a)) refl) (*-comm _ _)))
             (sumᴷ-δ (λ b → eι b i) a))

  -- the basis of the image of M
  image-col : Fin r → Col m
  image-col a = act U′ (eι a)

  image-membership : ∀ a → ∃ λ x → image-col a ≋ act M x
  image-membership a = act V (eκ a) , λ i →
    trans (act-cong U′ (λ j → sym (N-column a j)) i) (sym (M-act (eκ a) i))

  image-independent : ∀ (c : Fin r → Carrier) →
    colsum r (λ a → c a · image-col a) ≋ O → ∀ a → c a ≈ 0#
  image-independent c z a =
    trans (sym (sumᴷ-δ c a))
    (trans (sumᴷ-cong r (λ b → *-cong refl (reflexive (P.sym (δ-inj ι ι-inj b a)))))
           (w (ι a)))
    where
    w : colsum r (λ b → c b · eι b) ≋ O
    w i = trans (sumᴷ-cong r (λ b → sym (trans (act-· U (c b) (image-col b) i)
                                                (*-cong refl (act-inv UU′ (eι b) i)))))
          (trans (sym (act-colsum U r (λ b → c b · image-col b) i))
          (trans (act-cong U z i) (act-O U i)))

  image-span : ∀ x → ∃ λ (c : Fin r → Carrier) → act M x ≋ colsum r (λ a → c a · image-col a)
  image-span x = (λ a → act V′ x (κ a)) , λ i →
    trans (act-cong M (λ j → sym (act-inv VV′ x j)) i)
    (trans (M-act (act V′ x) i)
    (trans (act-cong U′ (N-span (act V′ x)) i)
    (trans (act-colsum U′ r (λ a → act V′ x (κ a) · eι a) i)
           (sumᴷ-cong r (λ a → act-· U′ (act V′ x (κ a)) (eι a) i)))))

-- A basis of the column space of M indexed by Fin r.
record ImageBasis {m n} (M : KB.Matrix m n) (r : ℕ) : Set (c ⊔ ℓ) where
  field
    vec        : Fin r → Col m
    membership : ∀ a → ∃ λ x → vec a ≋ act M x
    independent : ∀ (d : Fin r → Carrier) → colsum r (λ a → d a · vec a) ≋ O → ∀ a → d a ≈ 0#
    span       : ∀ x → ∃ λ (d : Fin r → Carrier) → act M x ≋ colsum r (λ a → d a · vec a)

image-basis : ∀ {m n r} {M N : KB.Matrix m n} → EK.Equivalent M N → PP N r → ImageBasis M r
image-basis E pp = record
  { vec = image-col E pp ; membership = image-membership E pp
  ; independent = image-independent E pp ; span = image-span E pp }
