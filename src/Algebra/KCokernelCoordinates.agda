{-# OPTIONS --safe --without-K #-}
-- Coordinates on the cokernel of a matrix over a field K.
--
-- For M : K^n → K^m the cokernel relation is  v ~ w  iff  v = w + M x  for some x.
-- If M is equivalent (U·M·V = N, U and V invertible) to a partial permutation matrix N of rank r, then the
-- cokernel has coordinates of length m − r: the entries of v in the rows not hit by N.
-- Together with `Algebra.KCoordinateDimension.dimension-unique`, every coordinate system of the cokernel of M has length m − r.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3 (rank–nullity);
--            F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. VI §2 (equivalence of matrices).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
module Algebra.KCokernelCoordinates {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K))) where

open import Level using (_⊔_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
import Data.Fin.Properties as FP
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Empty using (⊥; ⊥-elim)
import Algebra.FinComplement as FC
import Matrix.Base (CommutativeRing.semiring K) as KB
import Matrix.Equivalence K as EK
open import Algebra.KCoordinateDimension K zero? inv nz1
open CommutativeRing K using (Carrier; 0#; 1#; _+_; _*_; _≈_; refl; trans; sym; +-cong; *-cong; +-identityˡ; +-identityʳ; *-identityˡ; *-identityʳ; zeroˡ; zeroʳ; distribˡ; reflexive; -_; *-comm; *-assoc)
open import Matrix.PartialPermutation K using (PP)
open import Ring.IntegerSolver K using (solve; _:=_; _:+_; :-_)

------------------------------------------------------------------------
-- Finite sums

sumᴷ-add : ∀ s (f g : Fin s → Carrier) → sumᴷ s (λ i → f i + g i) ≈ sumᴷ s f + sumᴷ s g
sumᴷ-add ℕ.zero f g = sym (+-identityˡ 0#)
sumᴷ-add (suc s) f g =
  trans (+-cong refl (sumᴷ-add s (λ i → f (Fin.suc i)) (λ i → g (Fin.suc i))))
        (solve 4 (λ a b p q → ((a :+ b) :+ (p :+ q)) := ((a :+ p) :+ (b :+ q))) refl
           (f Fin.zero) (g Fin.zero) (sumᴷ s (λ i → f (Fin.suc i))) (sumᴷ s (λ i → g (Fin.suc i))))

sumᴷ-scale : ∀ s a (f : Fin s → Carrier) → sumᴷ s (λ i → a * f i) ≈ a * sumᴷ s f
sumᴷ-scale ℕ.zero a f = sym (zeroʳ a)
sumᴷ-scale (suc s) a f = trans (+-cong refl (sumᴷ-scale s a (λ i → f (Fin.suc i)))) (sym (distribˡ a _ _))

sumᴷ-scaleʳ : ∀ s a (f : Fin s → Carrier) → sumᴷ s (λ i → f i * a) ≈ sumᴷ s f * a
sumᴷ-scaleʳ s a f = trans (sumᴷ-cong s (λ i → *-comm (f i) a)) (trans (sumᴷ-scale s a f) (*-comm a _))

sumᴷ-comm : ∀ a b (f : Fin a → Fin b → Carrier) →
  sumᴷ a (λ i → sumᴷ b (λ j → f i j)) ≈ sumᴷ b (λ j → sumᴷ a (λ i → f i j))
sumᴷ-comm ℕ.zero b f = sym (sumᴷ-zero b _ (λ _ → refl))
sumᴷ-comm (suc a) b f =
  trans (+-cong refl (sumᴷ-comm a b (λ i j → f (Fin.suc i) j)))
        (sym (sumᴷ-add b (λ j → f Fin.zero j) (λ j → sumᴷ a (λ i → f (Fin.suc i) j))))

------------------------------------------------------------------------
-- Action of a matrix on columns

act : ∀ {m n} → KB.Matrix m n → Col n → Col m
act M x i = sumᴷ _ (λ j → M i j * x j)

act-cong : ∀ {m n} (M : KB.Matrix m n) {x y : Col n} → x ≋ y → act M x ≋ act M y
act-cong M e i = sumᴷ-cong _ (λ j → *-cong refl (e j))

act-⊞ : ∀ {m n} (M : KB.Matrix m n) (x y : Col n) → act M (x ⊞ y) ≋ act M x ⊞ act M y
act-⊞ {n = n} M x y i = trans (sumᴷ-cong n (λ j → distribˡ (M i j) (x j) (y j))) (sumᴷ-add n (λ j → M i j * x j) (λ j → M i j * y j))

act-· : ∀ {m n} (M : KB.Matrix m n) a (x : Col n) → act M (a · x) ≋ a · act M x
act-· {n = n} M a x i =
  trans (sumᴷ-cong n (λ j → trans (sym (*-assoc (M i j) a (x j)))
                              (trans (*-cong (*-comm (M i j) a) refl) (*-assoc a (M i j) (x j)))))
        (sumᴷ-scale n a (λ j → M i j * x j))

act-O : ∀ {m n} (M : KB.Matrix m n) → act M (λ _ → 0#) ≋ (λ _ → 0#)
act-O M i = sumᴷ-zero _ _ (λ j → zeroʳ (M i j))

act-assoc : ∀ {m k n} (P : KB.Matrix m k) (Q : KB.Matrix k n) (x : Col n) →
  act (P KB.· Q) x ≋ act P (act Q x)
act-assoc {k = k} {n} P Q x i =
  trans (sumᴷ-cong n (λ j → trans (*-cong (sym (sumᴷ≈sum k _)) refl) (sym (sumᴷ-scaleʳ k (x j) _))))
  (trans (sumᴷ-comm n k _)
         (sumᴷ-cong k (λ l → trans (sumᴷ-cong n (λ j → *-assoc (P i l) (Q l j) (x j))) (sumᴷ-scale n (P i l) _))))

------------------------------------------------------------------------
-- The cokernel relation:  v ~ w  iff  v = w + M x  for some x

Coker : ∀ {m n} → KB.Matrix m n → Col m → Col m → Set (c ⊔ ℓ)
Coker M v w = ∃ λ x → ∀ i → v i ≈ w i + act M x i

------------------------------------------------------------------------
-- Kronecker delta on Fin, in propositional equality

δ-refl : ∀ {n} (s : Fin n) → δ s s ≡ 1#
δ-refl Fin.zero = P.refl
δ-refl (Fin.suc s) = δ-refl s

δ-off : ∀ {n} {s t : Fin n} → ¬ (s ≡ t) → δ s t ≡ 0#
δ-off {s = Fin.zero} {Fin.zero} ne = ⊥-elim (ne P.refl)
δ-off {s = Fin.zero} {Fin.suc t} ne = P.refl
δ-off {s = Fin.suc s} {Fin.zero} ne = P.refl
δ-off {s = Fin.suc s} {Fin.suc t} ne = δ-off (λ e → ne (P.cong Fin.suc e))

δ-inj : ∀ {r n} (f : Fin r → Fin n) → (∀ {a b} → f a ≡ f b → a ≡ b) → ∀ a b → δ (f a) (f b) ≡ δ a b
δ-inj f inj a b with a FP.≟ b
... | yes P.refl = P.trans (δ-refl (f a)) (P.sym (δ-refl a))
... | no ne = P.trans (δ-off (λ e → ne (inj e))) (P.sym (δ-off ne))

private
  true≢false : true ≡ false → ⊥
  true≢false ()

  not-true : ∀ b → not b ≡ true → b ≡ false
  not-true false _ = P.refl
  not-true true ()

------------------------------------------------------------------------
-- Cokernel of a partial permutation matrix: the rows outside the image of ι are free coordinates

module _ {m n r} (N : KB.Matrix m n) (pp : PP N r) where
  open PP pp

  private
    img : Fin m → Bool
    img = FC.inImg ι ι-inj

    out : Fin m → Bool
    out x = not (img x)

  -- the number of coordinates
  coker-len : ℕ
  coker-len = FC.cnt out

  coker-len+r : coker-len ℕ.+ r ≡ m
  coker-len+r = FC.cnt-complement ι ι-inj

  private
    row-out : ∀ {i} → img i ≡ false → ∀ j → N i j ≈ 0#
    row-out {i} h j = miss i j (λ a eq _ →
      true≢false (P.trans (P.sym (P.subst (λ z → img z ≡ true) eq (FC.⇒inImg ι ι-inj a))) h))

    act-out : ∀ {i} → img i ≡ false → ∀ x → act N x i ≈ 0#
    act-out h x = sumᴷ-zero _ _ (λ j → trans (*-cong (row-out h j) refl) (zeroˡ _))

    row-img : ∀ a₀ j → N (ι a₀) j ≈ δ j (κ a₀)
    row-img a₀ j with j FP.≟ κ a₀
    ... | yes P.refl = trans (hit a₀) (reflexive (P.sym (δ-refl (κ a₀))))
    ... | no ne = trans (miss (ι a₀) j (λ a eq eq′ → ne (P.sym (P.subst (λ z → κ z ≡ j) (ι-inj eq) eq′))))
                        (reflexive (P.sym (δ-off ne)))

    -- the column of preimages realising the differences d on the rows ι a
    pre : (Fin r → Carrier) → Col n
    pre d j = sumᴷ r (λ a → d a * δ (κ a) j)

    act-ι : ∀ d a₀ → act N (pre d) (ι a₀) ≈ d a₀
    act-ι d a₀ =
      trans (sumᴷ-cong n (λ j → trans (*-cong (row-img a₀ j) refl) (*-comm _ _)))
      (trans (sumᴷ-δ (pre d) (κ a₀))
      (trans (sumᴷ-cong r (λ a → *-cong refl (reflexive (δ-inj κ κ-inj a a₀))))
             (sumᴷ-δ d a₀)))

    cover : ∀ {v w : Col m} → (∀ k → v (FC.enum out k) ≈ w (FC.enum out k)) → Coker N v w
    cover {v} {w} h = pre d , λ i → step i (img i) P.refl
      where
      d : Fin r → Carrier
      d a = v (ι a) + (- w (ι a))

      step : ∀ i b → img i ≡ b → v i ≈ w i + act N (pre d) i
      step i true eq with FC.inImg⇒ ι ι-inj eq
      ... | a₀ , P.refl =
        trans (solve 2 (λ p q → p := (q :+ (p :+ :- q))) refl (v (ι a₀)) (w (ι a₀)))
              (+-cong refl (sym (act-ι d a₀)))
      step i false eq with FC.enum-surj out i (P.subst (λ b → not b ≡ true) (P.sym eq) P.refl)
      ... | k , P.refl =
        trans (h k) (trans (sym (+-identityʳ _)) (+-cong refl (sym (act-out eq (pre d)))))

  pp-sys : Sys (Coker N) coker-len
  pp-sys = record
    { coord = λ v k → v (FC.enum out k)
    ; rel-≋ = λ {v} {w} e → (λ _ → 0#) ,
        (λ i → trans (e i) (sym (trans (+-cong refl (act-O N i)) (+-identityʳ _))))
    ; iff⇒ = λ {v} {w} → λ { (x , h) k →
        trans (h (FC.enum out k))
          (trans (+-cong refl (act-out (not-true _ (FC.enum-p out k)) x)) (+-identityʳ _)) }
    ; iff⇐ = cover
    ; add = λ v w s → refl
    ; hom = λ v a s → refl
    ; onto = λ y → (λ i → sumᴷ coker-len (λ k → y k * δ (FC.enum out k) i)) ,
        (λ l → trans (sumᴷ-cong coker-len (λ k → *-cong refl (reflexive (δ-inj (FC.enum out) (FC.enum-inj out) k l))))
                     (sumᴷ-δ y l))
    }

------------------------------------------------------------------------
-- Transport along an equivalence N = (U · A) · V

act≋ : ∀ {m n} {M M′ : KB.Matrix m n} → M KB.≋ M′ → ∀ x → act M x ≋ act M′ x
act≋ e x i = sumᴷ-cong _ (λ j → *-cong (e i j) refl)

I≡δ : ∀ {n} (i j : Fin n) → KB.I i j ≡ δ j i
I≡δ Fin.zero Fin.zero = P.refl
I≡δ Fin.zero (Fin.suc j) = P.refl
I≡δ (Fin.suc i) Fin.zero = P.refl
I≡δ (Fin.suc i) (Fin.suc j) = I≡δ i j

act-I : ∀ {n} (x : Col n) → act KB.I x ≋ x
act-I {n} x i =
  trans (sumᴷ-cong n (λ j → trans (*-cong (reflexive (I≡δ i j)) refl) (*-comm _ _)))
        (sumᴷ-δ x i)

-- An inverse pair of matrices acts as inverse maps.
act-inv : ∀ {m} {P Q : KB.Matrix m m} → P KB.· Q KB.≋ KB.I → ∀ x → act P (act Q x) ≋ x
act-inv {P = P} {Q} e x i = trans (sym (act-assoc P Q x i)) (trans (act≋ e x i) (act-I x i))

module _ {m n} {A N : KB.Matrix m n} (E : EK.Equivalent A N) where
  open EK.Equivalent E renaming (left-factor to U; right-factor to V)
  private
    U′ = EK.Invertible.inverse left-invertible
    V′ = EK.Invertible.inverse right-invertible
    UU′ : U KB.· U′ KB.≋ KB.I
    UU′ = EK.Invertible.right left-invertible
    U′U : U′ KB.· U KB.≋ KB.I
    U′U = EK.Invertible.left left-invertible
    VV′ : V KB.· V′ KB.≋ KB.I
    VV′ = EK.Invertible.right right-invertible

    -- N x = U (A (V x))
    N-act : ∀ x → act N x ≋ act U (act A (act V x))
    N-act x i = trans (sym (act≋ certificate x i))
      (trans (act-assoc (U KB.· A) V x i)
        (trans (act-assoc U A (act V x) i) refl))

  coker-forward : ∀ {v w} → Coker A v w → Coker N (act U v) (act U w)
  coker-forward {v} {w} (x , h) = act V′ x , λ i →
    trans (sumᴷ-cong _ (λ j → *-cong refl (h j)) )
    (trans (act-⊞ U w (act A x) i)
      (+-cong refl
        (trans (act-cong U (λ k → act-cong A (λ l → sym (act-inv VV′ x l)) k) i)
               (sym (N-act (act V′ x) i)))))
    where _ = refl

  coker-backward : ∀ {v w} → Coker N (act U v) (act U w) → Coker A v w
  coker-backward {v} {w} (x , h) = act V x , λ i →
    trans (sym (act-inv U′U v i))
    (trans (act-cong U′ h i)
    (trans (act-⊞ U′ (act U w) (act N x) i)
      (+-cong (act-inv U′U w i)
        (trans (act-cong U′ (N-act x) i) (act-inv U′U (act A (act V x)) i)))))

  -- Coordinates of coker A, pulled back from coordinates of coker N along v ↦ U v.
  transport-sys : ∀ {ℓ′} → Sys (Coker N) ℓ′ → Sys (Coker A) ℓ′
  transport-sys S = record
    { coord = λ v s → coord (act U v) s
    ; rel-≋ = λ {v} {w} e → (λ _ → 0#) , λ i →
        trans (e i) (sym (trans (+-cong refl (act-O A i)) (+-identityʳ _)))
    ; iff⇒ = λ r s → iff⇒ (coker-forward r) s
    ; iff⇐ = λ h → coker-backward (iff⇐ h)
    ; add = λ v w s → trans (cong₀ (act-⊞ U v w)) (add (act U v) (act U w) s)
    ; hom = λ v a s → trans (cong₀ (act-· U a v)) (hom (act U v) a s)
    ; onto = λ y → let v′ = proj₁ (onto y) ; h = proj₂ (onto y) in
        act U′ v′ , λ s → trans (cong₀ (act-inv UU′ v′)) (h s)
    }
    where
    open Sys S
    cong₀ : ∀ {v w} → v ≋ w → ∀ {s} → coord v s ≈ coord w s
    cong₀ e {s} = iff⇒ (rel-≋ e) s
