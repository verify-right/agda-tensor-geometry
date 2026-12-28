{-# OPTIONS --safe --without-K #-}
-- Restrictions of T_w = Σ_e w_e a_e ⊗ ε_e ⊗ b_e to the unit diagonal of size j, for integer matrices A, B and
-- weights w, over a commutative ring R with a ring homomorphism φ : ℤ → R.
--
-- A selection is a set K of j columns, sets I, J of j rows of A and of B. It is good for p when p does not divide
-- ∏_{e∈K} w_e · det A_{I,K} · det B_{J,K}.
--
--   `restriction`   a good selection gives T_w ≥ Δ_j over R, when integers prime to p are units of R;
--   `selection`     T_w ≥ Δ_j over R gives a good selection, when p is prime, φ p does not divide 1 in R and
--                   divisibility by φ p is decidable.
--
-- The second part needs no domain: Cauchy–Binet writes det I = 1 as a sum of terms, so some term is not divisible
-- by φ p. Source: M. Tomov, Arithmetic tensor geometry and algebraic topology, Theorem 6.1, formula (6.2),
-- https://hexagonmath.org/pdf/2612.06018v1 .
open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
import Data.Integer.Properties as Z
module Tensor.PairedRestriction {c ℓ} (R : CommutativeRing c ℓ) (φ : ℤ → CommutativeRing.Carrier R)
  (φ-hom : IsRingHomomorphism (CommutativeRing.rawRing Z.+-*-commutativeRing) (CommutativeRing.rawRing R) φ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; suc; _^_)
import Data.Nat.Divisibility as ND
open import Data.Nat.Primality using (Prime; euclidsLemma; ¬prime[1])
open import Data.Fin.Base using (Fin; finToFun; funToFin)
open import Data.Fin.Properties using (any?; finToFun-funToFin)
import Data.Fin.Properties
open import Data.Integer.Base using (+_; ∣_∣) renaming (_*_ to _*ℤ_)
open import Data.Integer.Divisibility.Signed using (∣ᵤ⇒∣) renaming (_∣_ to _∣ℤ_; divides to dividesℤ)
open import Data.Vec.Base using (Vec; lookup; tabulate; allFin)
open import Data.Vec.Properties using (lookup-allFin; lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Data.List.Base using (_∷_; [])
open import Data.Unit.Base using (tt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Product.Base using (Σ-syntax; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_×?_; ¬?)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)
open import Tensor.Finite (CommutativeRing.commutativeSemiring R)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring R)
open import Matrix.Base (CommutativeRing.semiring R) using (·-assoc)
import Tensor.WeightedDiagonal R as WD
open import Tensor.DiagonalContraction R using (slice; contraction)
open import Arithmetic.PairedContent R using (weighted; weighted-cauchy-binet; _∣_)
open import Arithmetic.SymbolicMinorContent R using (Σinc-divisible)
open import Matrix.Determinant R using (det; det-cong; det-identity; ∏)
open import Matrix.Determinant Z.+-*-commutativeRing using () renaming (det to detℤ; ∏ to ∏ℤ)
open import Matrix.Determinant.Hom Z.+-*-commutativeRing R φ φ-hom using (det-hom)
open import Matrix.Determinant.Transpose R using (det-transpose)
open import Matrix.Determinant.Sign R using (Increasing; increasing?)
open import Matrix.Adjugate R using (adj; adjugate-diagonal; adjugate-off)
open import Matrix.Compound R using (minor; minor-det; minor-product; Σinc)
open import Matrix.Compound Z.+-*-commutativeRing using () renaming (minor to minorℤ; minor-det to minorℤ-det)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using () renaming (Increasing to Increasingℤ)

private
  module H = IsRingHomomorphism φ-hom

  variable m n j : ℕ

  word : ∀ n j → Fin (n ^ j) → Vec (Fin n) j
  word n j i = tabulate (finToFun i)

  index : Vec (Fin n) j → Fin (n ^ j)
  index v = funToFin (lookup v)

  word-index : (v : Vec (Fin n) j) → word n j (index v) ≡ v
  word-index v = P.trans (tabulate-cong (finToFun-funToFin (lookup v))) (tabulate∘lookup v)

  -- A search over all words.
  find : ∀ {q} (Q : Vec (Fin n) j → Set q) → (∀ v → Dec (Q v)) → Dec (∃ Q)
  find {n} {j} Q q? with any? (λ i → q? (word n j i))
  ... | yes (i , h) = yes (word n j i , h)
  ... | no none = no λ (v , h) → none (index v , P.subst Q (P.sym (word-index v)) h)

  -- Increasing is the same predicate over every ring.
  toℤ : ∀ {k j} l (K : Vec (Fin k) j) → Increasing l K → Increasingℤ l K
  toℤ l Vec.[] h = h
  toℤ l (a Vec.∷ K) (le , h) = le , toℤ _ K h

  ∏-hom : ∀ {j} (f : Fin j → ℤ) → φ (∏ℤ f) ≈ ∏ (λ i → φ (f i))
  ∏-hom {ℕ.zero} f = H.1#-homo
  ∏-hom {suc j} f = trans (H.*-homo _ _) (*-cong refl (∏-hom (λ i → f (Fin.suc i))))

module Pencil {dA dB k j : ℕ} (A : Fin dA → Fin k → ℤ) (B : Fin dB → Fin k → ℤ) (w : Fin k → ℤ) (p : ℕ) where

  term : Vec (Fin dA) j → Vec (Fin dB) j → Vec (Fin k) j → ℤ
  term I J K = (minorℤ A I K *ℤ ∏ℤ (λ b → w (lookup K b))) *ℤ minorℤ B J K

  Good : Vec (Fin dA) j → Vec (Fin dB) j → Vec (Fin k) j → Set
  Good I J K = ¬ (p ND.∣ ∣ term I J K ∣)

  private
    Aφ : Matrix dA k
    Aφ i e = φ (A i e)
    Bφ : Matrix dB k
    Bφ i e = φ (B i e)
    wφ : Fin k → Carrier
    wφ e = φ (w e)

  T = WD.Tw Aφ Bφ wφ
  Δ = WD.Δ₃ {j} 1#

  ----------------------------------------------------------------------
  -- A good selection gives a restriction

  private
    I-diag : ∀ {n} (a : Fin n) → I a a ≈ 1#
    I-diag Fin.zero = refl
    I-diag (Fin.suc a) = I-diag a

    I-sym : ∀ {n} (a c : Fin n) → I a c ≈ I c a
    I-sym Fin.zero Fin.zero = refl
    I-sym Fin.zero (Fin.suc c) = refl
    I-sym (Fin.suc a) Fin.zero = refl
    I-sym (Fin.suc a) (Fin.suc c) = I-sym a c

    I-off : ∀ {n} (a c : Fin n) → ¬ (a ≡ c) → I a c ≈ 0#
    I-off Fin.zero Fin.zero ne = ⊥-elim (ne P.refl)
    I-off Fin.zero (Fin.suc c) ne = refl
    I-off (Fin.suc a) Fin.zero ne = refl
    I-off (Fin.suc a) (Fin.suc c) ne = I-off a c (λ e → ne (P.cong Fin.suc e))

    adjugate : ∀ {n} (M : Matrix n n) c a → (M · adj M) c a ≈ det M * I c a
    adjugate M c a with c Data.Fin.Properties.≟ a
    ... | yes P.refl = trans (adjugate-diagonal M c) (sym (trans (*-congˡ (I-diag c)) (*-identityʳ _)))
    ... | no ne = trans (adjugate-off M c a ne) (sym (trans (*-congˡ (I-off c a ne)) (zeroʳ _)))

    -- A left inverse of the columns K of C, using the rows I, from an inverse u of that minor.
    module Inverse {d} (C : Matrix d k) (I′ : Vec (Fin d) j) (K : Vec (Fin k) j)
      (u : Carrier) (unit : u * det (λ a b → C (lookup I′ a) (lookup K b)) ≈ 1#) where

      M Mt N : Matrix j j
      M a b = C (lookup I′ a) (lookup K b)
      Mt a b = M b a
      N a b = u * adj Mt b a

      S : Matrix j d
      S b i = I (lookup I′ b) i

      L : Matrix j d
      L = N · S

      private
        N·M : ∀ a c → (N · M) a c ≈ I a c
        N·M a c = begin
          sum (λ b → (u * adj Mt b a) * M b c)
            ≈⟨ sum-cong-≋ {j} (λ b → trans (*-assoc u _ _) (*-congˡ (*-comm _ _))) ⟩
          sum (λ b → u * (Mt c b * adj Mt b a))
            ≈⟨ sym (*-distribˡ-sum {j} u (λ b → Mt c b * adj Mt b a)) ⟩
          u * (Mt · adj Mt) c a
            ≈⟨ *-congˡ (trans (adjugate Mt c a) (*-congʳ (det-transpose M))) ⟩
          u * (det M * I c a)
            ≈⟨ sym (*-assoc u _ _) ⟩
          (u * det M) * I c a
            ≈⟨ trans (*-congʳ unit) (*-identityˡ _) ⟩
          I c a
            ≈⟨ I-sym c a ⟩
          I a c ∎

      left : ∀ a c → (L · C) a (lookup K c) ≈ I a c
      left a c = trans (·-assoc N S C a (lookup K c))
        (trans (sum-cong-≋ {j} (λ b → *-congˡ (delta-left (lookup I′ b) (λ i → C i (lookup K c))))) (N·M a c))

    ∣-abs : ∀ x y → p ND.∣ ∣ x ∣ → p ND.∣ ∣ x *ℤ y ∣
    ∣-abs x y h = P.subst (p ND.∣_) (P.sym (Z.abs-* x y)) (ND.∣m⇒∣m*n ∣ y ∣ h)

    ∣-abs′ : ∀ x y → p ND.∣ ∣ y ∣ → p ND.∣ ∣ x *ℤ y ∣
    ∣-abs′ x y h = P.subst (p ND.∣_) (P.sym (Z.abs-* x y)) (ND.∣n⇒∣m*n ∣ x ∣ h)

    ∣-∏ : ∀ {n} (f : Fin n → ℤ) b → p ND.∣ ∣ f b ∣ → p ND.∣ ∣ ∏ℤ f ∣
    ∣-∏ f Fin.zero h = ∣-abs (f Fin.zero) _ h
    ∣-∏ f (Fin.suc b) h = ∣-abs′ (f Fin.zero) _ (∣-∏ (λ i → f (Fin.suc i)) b h)

    minor-φ : ∀ {d} (C : Fin d → Fin k → ℤ) (I′ : Vec (Fin d) j) (K : Vec (Fin k) j) →
      φ (minorℤ C I′ K) ≈ det (λ a b → φ (C (lookup I′ a) (lookup K b)))
    minor-φ C I′ K = trans (H.⟦⟧-cong (minorℤ-det C I′ K)) (det-hom (λ a b → C (lookup I′ a) (lookup K b)))

  restriction : (units : ∀ z → ¬ (p ND.∣ ∣ z ∣) → Σ[ u ∈ Carrier ] u * φ z ≈ 1#) →
    ∀ I J K → Good I J K → Restricts T Δ
  restriction units I′ J′ K good = restricts (LA.L ∷ mid ∷ LB.L ∷ []) wit
    where
    W : ℤ
    W = ∏ℤ (λ b → w (lookup K b))
    detA : Σ[ u ∈ Carrier ] u * det (λ a b → Aφ (lookup I′ a) (lookup K b)) ≈ 1#
    detA = let u , e = units (minorℤ A I′ K) (λ h → good (∣-abs (minorℤ A I′ K *ℤ W) (minorℤ B J′ K) (∣-abs (minorℤ A I′ K) W h)))
           in u , trans (*-congˡ (sym (minor-φ A I′ K))) e
    detB : Σ[ u ∈ Carrier ] u * det (λ a b → Bφ (lookup J′ a) (lookup K b)) ≈ 1#
    detB = let u , e = units (minorℤ B J′ K) (λ h → good (∣-abs′ (minorℤ A I′ K *ℤ W) (minorℤ B J′ K) h))
           in u , trans (*-congˡ (sym (minor-φ B J′ K))) e
    weight : ∀ b → Σ[ u ∈ Carrier ] u * wφ (lookup K b) ≈ 1#
    weight b = units (w (lookup K b)) (λ h → good (∣-abs (minorℤ A I′ K *ℤ W) (minorℤ B J′ K)
      (∣-abs′ (minorℤ A I′ K) W (∣-∏ (λ b → w (lookup K b)) b h))))
    module LA = Inverse Aφ I′ K (proj₁ detA) (proj₂ detA)
    module LB = Inverse Bφ J′ K (proj₁ detB) (proj₂ detB)
    mid : Matrix j k
    mid b e = I (lookup K b) e * proj₁ (weight b)
    wit : act (LA.L ∷ mid ∷ LB.L ∷ []) T ≈ᵗ Δ
    wit (a , b , c , tt) = begin
      act (LA.L ∷ mid ∷ LB.L ∷ []) T (a , b , c , tt)
        ≈⟨ slice Aφ Bφ wφ LA.L mid LB.L a b c ⟩
      sum (λ e → (mid b e * wφ e) * ((LA.L · Aφ) a e * (LB.L · Bφ) c e))
        ≈⟨ sum-cong-≋ {k} (λ e → trans (*-assoc _ _ _) (*-assoc _ _ _)) ⟩
      sum (λ e → I (lookup K b) e * (proj₁ (weight b) * (wφ e * ((LA.L · Aφ) a e * (LB.L · Bφ) c e))))
        ≈⟨ delta-left (lookup K b) (λ e → proj₁ (weight b) * (wφ e * ((LA.L · Aφ) a e * (LB.L · Bφ) c e))) ⟩
      proj₁ (weight b) * (wφ (lookup K b) * ((LA.L · Aφ) a (lookup K b) * (LB.L · Bφ) c (lookup K b)))
        ≈⟨ trans (sym (*-assoc _ _ _)) (trans (*-congʳ (proj₂ (weight b))) (*-identityˡ _)) ⟩
      (LA.L · Aφ) a (lookup K b) * (LB.L · Bφ) c (lookup K b)
        ≈⟨ *-cong (LA.left a b) (trans (LB.left c b) (sym (*-identityʳ _))) ⟩
      I a b * (I c b * 1#) ∎

  ----------------------------------------------------------------------
  -- A restriction gives a good selection

  private
    π : Carrier
    π = φ (+ p)

    resp : ∀ {x y} → x ≈ y → π ∣ x → π ∣ y
    resp e (q , h) = q , trans h e

    left-multiple : ∀ {x} y → π ∣ x → π ∣ (x * y)
    left-multiple y (q , h) = q * y , trans (sym (*-assoc _ _ _)) (*-congʳ h)

    right-multiple : ∀ x {y} → π ∣ y → π ∣ (x * y)
    right-multiple x h = resp (*-comm _ _) (left-multiple x h)

    ∏-multiple : ∀ {n} (f : Fin n → Carrier) b → π ∣ f b → π ∣ ∏ f
    ∏-multiple f Fin.zero h = left-multiple _ h
    ∏-multiple f (Fin.suc b) h = right-multiple _ (∏-multiple (λ i → f (Fin.suc i)) b h)

    image : ∀ z → p ND.∣ ∣ z ∣ → π ∣ φ z
    image z h with ∣ᵤ⇒∣ {+ p} {z} h
    ... | dividesℤ q e = φ q , trans (*-comm _ _) (trans (sym (H.*-homo q (+ p))) (H.⟦⟧-cong (P.sym e)))

  selection : Prime p → (∀ x → Dec (π ∣ x)) → ¬ (π ∣ 1#) → Restricts T Δ →
    ∃ λ I → ∃ λ J → ∃ λ K → Increasing 0 K × Good I J K
  selection pp π∣? nonunit (restricts (LA ∷ M ∷ LB ∷ []) wit) =
    I′ , J′ , K , inc , λ h → split (euclidsLemma _ _ pp (P.subst (p ND.∣_) (Z.abs-* (minorℤ A I′ K *ℤ ∏ℤ (λ b → w (lookup K b))) (minorℤ B J′ K)) h))
    where
    A′ = LA · Aφ
    B′ = LB · Bφ
    v : Fin k → Carrier
    v e = sum (λ b → M b e) * wφ e
    one : π ∣ det (weighted A′ B′ v) → ⊥
    one h = nonunit (resp (trans (det-cong (λ a c → trans (contraction Aφ Bφ wφ LA M LB wit a c) (*-identityʳ _))) (det-identity j)) h)

    -- Some increasing word has a summand not divisible by π.
    nonzero : (F : Vec (Fin n) j → Carrier) → (π ∣ Σinc F → ⊥) → ∃ λ K → Increasing 0 K × (π ∣ F K → ⊥)
    nonzero F h with find (λ K → Increasing 0 K × ¬ (π ∣ F K)) (λ K → increasing? 0 K ×? ¬? (π∣? (F K)))
    ... | yes r = r
    ... | no none = ⊥-elim (h (Σinc-divisible each))
      where
      each : ∀ K → Increasing 0 K → π ∣ F K
      each K inc with π∣? (F K)
      ... | yes d = d
      ... | no nd = ⊥-elim (none (K , inc , nd))

    F : Vec (Fin k) j → Carrier
    F K = (minor A′ (allFin j) K * ∏ (λ b → v (lookup K b))) * minor B′ (allFin j) K

    pick = nonzero F (λ h → one (resp (sym (weighted-cauchy-binet A′ B′ v)) h))
    K = proj₁ pick
    inc = proj₁ (proj₂ pick)
    bad = proj₂ (proj₂ pick)

    rows : ∀ {d} (L : Matrix j d) (C : Fin d → Fin k → ℤ) →
      (π ∣ minor (L · (λ i e → φ (C i e))) (allFin j) K → ⊥) →
      ∃ λ (I′ : Vec (Fin d) j) → p ND.∣ ∣ minorℤ C I′ K ∣ → ⊥
    rows L C h =
      let pick = nonzero (λ I′ → minor L (allFin j) I′ * minor (λ i e → φ (C i e)) I′ K)
                   (λ d → h (resp (sym (minor-product L (λ i e → φ (C i e)) (allFin j) K)) d))
          I′ = proj₁ pick
      in I′ , λ d → proj₂ (proj₂ pick) (right-multiple _
           (resp (trans (minor-φ C I′ K) (sym (minor-det (λ i e → φ (C i e)) I′ K))) (image (minorℤ C I′ K) d)))

    rowsA = rows LA A (λ h → bad (left-multiple _ (left-multiple _ h)))
    rowsB = rows LB B (λ h → bad (right-multiple _ h))
    I′ = proj₁ rowsA
    J′ = proj₁ rowsB

    weights : ∀ {n} (f : Fin n → ℤ) → (∀ b → p ND.∣ ∣ f b ∣ → ⊥) → p ND.∣ ∣ ∏ℤ f ∣ → ⊥
    weights {ℕ.zero} f h d = ¬prime[1] (P.subst Prime (ND.∣1⇒≡1 d) pp)
    weights {suc n} f h d = [ h Fin.zero , weights (λ i → f (Fin.suc i)) (λ b → h (Fin.suc b)) ]′
      (euclidsLemma _ _ pp (P.subst (p ND.∣_) (Z.abs-* (f Fin.zero) (∏ℤ (λ i → f (Fin.suc i)))) d))

    no-weight : ∀ b → p ND.∣ ∣ w (lookup K b) ∣ → ⊥
    no-weight b d = bad (left-multiple _ (right-multiple _ (∏-multiple (λ b → v (lookup K b)) b
      (right-multiple _ (image (w (lookup K b)) d)))))

    split : p ND.∣ ∣ minorℤ A I′ K *ℤ ∏ℤ (λ b → w (lookup K b)) ∣ ⊎ p ND.∣ ∣ minorℤ B J′ K ∣ → ⊥
    split (inj₂ d) = proj₂ rowsB d
    split (inj₁ d) = [ proj₂ rowsA , weights (λ b → w (lookup K b)) no-weight ]′
      (euclidsLemma _ _ pp (P.subst (p ND.∣_) (Z.abs-* (minorℤ A I′ K) (∏ℤ (λ b → w (lookup K b)))) d))
