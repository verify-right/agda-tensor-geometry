{-# OPTIONS --safe --without-K #-}
-- The two homology torsion factors of a set I of i-simplices, i = j+1.
--
-- Let K be a finite simplicial complex, A = ∂_i, B = ∂_{i+1}ᵗ, and I a decidable set of i-simplices of K. Put
--
--     K_I = K^{(i−1)} ∪ I,          K_{E∖I} = K^{(i−1)} ∪ (E ∖ I),      E the set of all i-simplices.
--
-- Then |Tor H_{i−1}(K_I)| is the gcd of the r×r minors of A_I (the columns I of A), and
-- |Tor H_i(K^{(i+1)}, K_{E∖I})| is the gcd of the s×s minors of B_Iᵗ (the rows I of ∂_{i+1}); r and s are the ranks
-- of the incidence matrices of the two pairs.
--
--   `lower-torsion`   the statement for H_{i−1}(K_I);
--   `upper-torsion`   the statement for H_i(K^{(i+1)}, K_{E∖I});
--   `lower-order`, `upper-order`  for a set of t simplices with a nonzero t×t minor, the rank is t;
--   `minors-gcd-≡`    two matrices whose entries are reindexings of each other have the same minor gcds.
--
-- A face with s vertices has dimension s − 1, so i-simplices have j+2 vertices.
--
-- Source: M. Tomov, Arithmetic tensor geometry and algebraic topology, Theorem 6.1 and Appendix N.1,
-- https://hexagonmath.org/pdf/2612.06018v1 . This is the homological identification used there;
-- `Arithmetic.PairedTorsionFormula` assembles the gcd formula (6.1).
module Arithmetic.PairedSimplicialTorsion where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; suc; _≤_; s≤s; s≤s⁻¹; z≤n)
import Data.Nat.Properties as NP
import Data.Nat.Divisibility as ND
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; _⊆_; ∣_∣; ⊥)
open import Data.Fin.Subset.Properties using (p⊆q⇒∣p∣≤∣q∣; drop-∷-⊆; ∣⊥∣≡0; _⊆?_)
open import Data.Vec.Base using ([]; _∷_; here)
open import Data.Integer.Base using (ℤ) renaming (∣_∣ to abs)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_×?_; _⊎?_; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
import Data.Integer.Properties as Z
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det-cong)
open import Arithmetic.SubsetComplex using (Complex; mem; empty; down)
open import Arithmetic.TorsionDeterminantalDivisor using (minors-gcd; minors-gcd-divides; minors-gcd-greatest)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank)
open import Arithmetic.RationalRankEntry using (rank-rows; rank-cols)
open import Arithmetic.MinorGcdLaws using (nonzero-minors)
open import Group.Torsion using (TorsionOrder)
open import Presentation.DeletionMatrix Z.+-*-commutativeRing using (D)
open import Arithmetic.RelativeSimplicialHomology using (module Pair; point-free)

private
  variable v m n p q : ℕ

------------------------------------------------------------------------
-- Minor gcds under reindexing

private
  reindex : (A : Matrix m n) (B : Matrix p q) (ρ : Fin p → Fin m) (σ : Fin q → Fin n) →
    (∀ a b → B a b ≡ A (ρ a) (σ b)) → ∀ k → minors-gcd A k ND.∣ minors-gcd B k
  reindex A B ρ σ e k = minors-gcd-greatest B k λ i l →
    subst (minors-gcd A k ND.∣_) (cong abs (det-cong (λ a b → sym (e (i a) (l b)))))
      (minors-gcd-divides A k (λ a → ρ (i a)) (λ b → σ (l b)))

minors-gcd-≡ : (A : Matrix m n) (B : Matrix p q)
  (ρ : Fin p → Fin m) (σ : Fin q → Fin n) → (∀ a b → B a b ≡ A (ρ a) (σ b)) →
  (ρ′ : Fin m → Fin p) (σ′ : Fin n → Fin q) → (∀ a b → A a b ≡ B (ρ′ a) (σ′ b)) →
  ∀ k → minors-gcd A k ≡ minors-gcd B k
minors-gcd-≡ A B ρ σ e ρ′ σ′ e′ k = ND.∣-antisym (reindex A B ρ σ e k) (reindex B A ρ′ σ′ e′ k)

------------------------------------------------------------------------
-- A subset of q with at least as many elements as q is q.

private
  ⊆-full : {U V : Subset v} → U ⊆ V → ∣ V ∣ ≤ ∣ U ∣ → U ≡ V
  ⊆-full {U = []} {[]} _ _ = refl
  ⊆-full {U = false ∷ U} {false ∷ V} i c = cong (false ∷_) (⊆-full (drop-∷-⊆ i) c)
  ⊆-full {U = true ∷ U} {true ∷ V} i c = cong (true ∷_) (⊆-full (drop-∷-⊆ i) (s≤s⁻¹ c))
  ⊆-full {U = false ∷ U} {true ∷ V} i c = ⊥-elim (NP.<-irrefl refl (NP.≤-trans c (p⊆q⇒∣p∣≤∣q∣ (drop-∷-⊆ i))))
  ⊆-full {U = true ∷ U} {false ∷ V} i _ with i here
  ... | ()

  nonempty : {U : Subset v} → ∣ U ∣ ≡ suc n → ¬ (U ⊆ ⊥)
  nonempty {v} {n} {U} c i = NP.<-irrefl refl (NP.≤-trans (s≤s z≤n)
    (NP.≤-trans (NP.≤-reflexive (sym c)) (NP.≤-trans (p⊆q⇒∣p∣≤∣q∣ i) (NP.≤-reflexive (∣⊥∣≡0 v)))))

------------------------------------------------------------------------
-- The complexes

module Paired (K : Complex v) (K? : ∀ U → Dec (mem K U)) (j : ℕ)
  (I : Subset v → Set) (I? : ∀ U → Dec (I U)) (I⊆E : ∀ U → I U → mem K U × ∣ U ∣ ≡ suc (suc j)) where

  private
    Low : Subset v → Set
    Low U = mem K U × ∣ U ∣ ≤ suc j

    low? : ∀ U → Dec (Low U)
    low? U = K? U ×? (∣ U ∣ NP.≤? suc j)

    low-empty : Low ⊥
    low-empty = empty K , subst (_≤ suc j) (sym (∣⊥∣≡0 v)) z≤n

    low-down : ∀ {U V} → U ⊆ V → Low V → Low U
    low-down i (k , c) = down K i k , NP.≤-trans (p⊆q⇒∣p∣≤∣q∣ i) c

    -- A face of an i-simplex is that simplex or has dimension < i.
    face-of : ∀ {U V} → U ⊆ V → mem K V → ∣ V ∣ ≡ suc (suc j) → Low U ⊎ U ≡ V
    face-of {U} i k c with ∣ U ∣ NP.≤? suc j
    ... | yes le = inj₁ (down K i k , le)
    ... | no gt = inj₂ (⊆-full i (subst (_≤ ∣ U ∣) (sym c) (NP.≰⇒> gt)))

  -- K_I = K^{(i−1)} ∪ I.
  K-I : Complex v
  K-I = record { mem = λ U → Low U ⊎ I U ; empty = inj₁ low-empty ; down = shrink }
    where
    shrink : ∀ {U V} → U ⊆ V → Low V ⊎ I V → Low U ⊎ I U
    shrink i (inj₁ l) = inj₁ (low-down i l)
    shrink i (inj₂ h) with face-of i (proj₁ (I⊆E _ h)) (proj₂ (I⊆E _ h))
    ... | inj₁ l = inj₁ l
    ... | inj₂ e = inj₂ (subst I (sym e) h)

  private
    Other : Subset v → Set
    Other U = (mem K U × ∣ U ∣ ≡ suc (suc j)) × ¬ I U

  -- K_{E∖I} = K^{(i−1)} ∪ (E ∖ I).
  K-co : Complex v
  K-co = record { mem = λ U → Low U ⊎ Other U ; empty = inj₁ low-empty ; down = shrink }
    where
    shrink : ∀ {U V} → U ⊆ V → Low V ⊎ Other V → Low U ⊎ Other U
    shrink i (inj₁ l) = inj₁ (low-down i l)
    shrink i (inj₂ ((k , c) , o)) with face-of i k c
    ... | inj₁ l = inj₁ l
    ... | inj₂ e = inj₂ (subst Other (sym e) ((k , c) , o))

  -- K^{(i+1)}.
  K-top : Complex v
  K-top = record
    { mem = λ U → mem K U × ∣ U ∣ ≤ suc (suc (suc j))
    ; empty = empty K , subst (_≤ suc (suc (suc j))) (sym (∣⊥∣≡0 v)) z≤n
    ; down = λ i (k , c) → down K i k , NP.≤-trans (p⊆q⇒∣p∣≤∣q∣ i) c }

  module All = Pair K (point-free v) K? (λ U → U ⊆? ⊥)
  module Lower = Pair K-I (point-free v) (λ U → low? U ⊎? I? U) (λ U → U ⊆? ⊥)
  module Upper = Pair K-top K-co (λ U → K? U ×? (∣ U ∣ NP.≤? suc (suc (suc j))))
    (λ U → low? U ⊎? ((K? U ×? (∣ U ∣ NP.≟ suc (suc j))) ×? ¬? (I? U)))

  ----------------------------------------------------------------------
  -- The cells of the two pairs

  lower-row : ∀ U → Lower.Cell (suc j) U → All.Cell (suc j) U
  lower-row U ((inj₁ (k , _) , c) , o) = (k , c) , o
  lower-row U ((inj₂ h , c) , o) = (proj₁ (I⊆E U h) , c) , o

  lower-row⁻ : ∀ U → All.Cell (suc j) U → Lower.Cell (suc j) U
  lower-row⁻ U ((k , c) , o) = (inj₁ (k , NP.≤-reflexive c) , c) , o

  lower-I : ∀ U → Lower.Cell (suc (suc j)) U → I U
  lower-I U ((inj₁ (_ , le) , c) , _) = ⊥-elim (NP.<-irrefl refl (subst (_≤ suc j) c le))
  lower-I U ((inj₂ h , _) , _) = h

  upper-I : ∀ U → Upper.Cell (suc (suc j)) U → I U
  upper-I U (((k , _) , c) , o) with I? U
  ... | yes h = h
  ... | no h = ⊥-elim (o (inj₂ ((k , c) , h)))

  upper-col : ∀ U → Upper.Cell (suc (suc (suc j))) U → All.Cell (suc (suc (suc j))) U
  upper-col U (((k , _) , c) , _) = (k , c) , nonempty c

  upper-col⁻ : ∀ U → All.Cell (suc (suc (suc j))) U → Upper.Cell (suc (suc (suc j))) U
  upper-col⁻ U ((k , c) , _) = ((k , NP.≤-reflexive c) , c) , outside
    where
    outside : ¬ mem K-co U
    outside (inj₁ (_ , le)) = NP.<-irrefl refl (NP.≤-trans (NP.n≤1+n _) (subst (_≤ suc j) c le))
    outside (inj₂ ((_ , c′) , _)) = NP.<-irrefl (trans (sym c′) c) NP.≤-refl

  -- The i-simplex of K at a cell of the pair.
  lower-E : ∀ b → All.Cell (suc (suc j)) (Lower.face (suc (suc j)) b)
  lower-E b = let U = Lower.face (suc (suc j)) b
                  h = lower-I U (Lower.face-cell (suc (suc j)) b)
              in I⊆E U h , nonempty (proj₂ (I⊆E U h))

  upper-E : ∀ b → All.Cell (suc (suc j)) (Upper.face (suc (suc j)) b)
  upper-E b = let U = Upper.face (suc (suc j)) b
                  h = upper-I U (Upper.face-cell (suc (suc j)) b)
              in I⊆E U h , nonempty (proj₂ (I⊆E U h))

  -- The columns I of A = ∂_i, and the rows I of ∂_{i+1}.
  lower-column : Fin (Lower.cells (suc (suc j))) → Fin (All.cells (suc (suc j)))
  lower-column b = proj₁ (All.locate (suc (suc j)) _ (lower-E b))

  upper-row : Fin (Upper.cells (suc (suc j))) → Fin (All.cells (suc (suc j)))
  upper-row a = proj₁ (All.locate (suc (suc j)) _ (upper-E a))

  A-I : Matrix (All.cells (suc j)) (Lower.cells (suc (suc j)))
  A-I a b = All.boundary (suc j) a (lower-column b)

  Bᵗ-I : Matrix (Upper.cells (suc (suc j))) (All.cells (suc (suc (suc j))))
  Bᵗ-I a b = All.boundary (suc (suc j)) (upper-row a) b

  D-faces : ∀ {U U′ W W′ : Subset v} → U ≡ U′ → W ≡ W′ → D U W ≡ D U′ W′
  D-faces refl refl = refl

  lower-gcd : ∀ k → minors-gcd (Lower.boundary (suc j)) k ≡ minors-gcd A-I k
  lower-gcd = minors-gcd-≡ (Lower.boundary (suc j)) A-I
    (λ a → proj₁ (Lower.locate (suc j) _ (lower-row⁻ _ (All.face-cell (suc j) a)))) (λ b → b)
    (λ a b → D-faces (sym (proj₂ (Lower.locate (suc j) _ (lower-row⁻ _ (All.face-cell (suc j) a)))))
                     (proj₂ (All.locate (suc (suc j)) _ (lower-E b))))
    (λ a → proj₁ (All.locate (suc j) _ (lower-row _ (Lower.face-cell (suc j) a)))) (λ b → b)
    (λ a b → D-faces (sym (proj₂ (All.locate (suc j) _ (lower-row _ (Lower.face-cell (suc j) a)))))
                     (sym (proj₂ (All.locate (suc (suc j)) _ (lower-E b)))))

  upper-gcd : ∀ k → minors-gcd (Upper.boundary (suc (suc j))) k ≡ minors-gcd Bᵗ-I k
  upper-gcd = minors-gcd-≡ (Upper.boundary (suc (suc j))) Bᵗ-I
    (λ a → a) (λ b → proj₁ (Upper.locate (suc (suc (suc j))) _ (upper-col⁻ _ (All.face-cell (suc (suc (suc j))) b))))
    (λ a b → D-faces (proj₂ (All.locate (suc (suc j)) _ (upper-E a)))
                     (sym (proj₂ (Upper.locate (suc (suc (suc j))) _ (upper-col⁻ _ (All.face-cell (suc (suc (suc j))) b))))))
    (λ a → a) (λ b → proj₁ (All.locate (suc (suc (suc j))) _ (upper-col _ (Upper.face-cell (suc (suc (suc j))) b))))
    (λ a b → D-faces (sym (proj₂ (All.locate (suc (suc j)) _ (upper-E a))))
                     (sym (proj₂ (All.locate (suc (suc (suc j))) _ (upper-col _ (Upper.face-cell (suc (suc (suc j))) b))))))

  lower-column-face : ∀ b → All.face (suc (suc j)) (lower-column b) ≡ Lower.face (suc (suc j)) b
  lower-column-face b = proj₂ (All.locate (suc (suc j)) _ (lower-E b))

  upper-row-face : ∀ b → All.face (suc (suc j)) (upper-row b) ≡ Upper.face (suc (suc j)) b
  upper-row-face b = proj₂ (All.locate (suc (suc j)) _ (upper-E b))

  ----------------------------------------------------------------------
  -- Theorem

  lower-torsion : ∃ λ r → Rank (λ a b → ι (Lower.boundary (suc j) a b)) r ×
    TorsionOrder (Lower.H j) (minors-gcd A-I r)
  lower-torsion = let r , ρ , t = Lower.relative-torsion j
                  in r , ρ , subst (TorsionOrder (Lower.H j)) (lower-gcd r) t

  upper-torsion : ∃ λ s → Rank (λ a b → ι (Upper.boundary (suc (suc j)) a b)) s ×
    TorsionOrder (Upper.H (suc j)) (minors-gcd Bᵗ-I s)
  upper-torsion = let s , σ , t = Upper.relative-torsion (suc j)
                  in s , σ , subst (TorsionOrder (Upper.H (suc j))) (upper-gcd s) t

  ----------------------------------------------------------------------
  -- The torsion orders for a t-element set I, read off any matrix C with the minor gcds of A_I or B_Iᵗ

  -- If the rank of M is at most t and the t×t minors of C do not all vanish, the rank is t.
  private
    pin : ∀ {m n p q c d} (T : ℕ → Set) (M : Matrix m n) (N : Matrix p q) (C : Matrix c d) →
      (∀ k → minors-gcd M k ≡ minors-gcd N k) → (∀ k → minors-gcd C k ≡ minors-gcd N k) → ∀ t →
      (∀ {r} → Rank (λ i j → ι (M i j)) r → r ≤ t) → minors-gcd C t ≢ 0 →
      (∃ λ r → Rank (λ i j → ι (M i j)) r × T (minors-gcd N r)) → T (minors-gcd C t)
    pin T M N C mn cn t small nz (r , ρ , o) = subst T (trans (sym (cn r)) (cong (minors-gcd C) r≡t)) o
      where
      r≡t : r ≡ t
      r≡t = NP.≤-antisym (small ρ) (nonzero-minors M ρ λ z → nz (trans (cn t) (trans (sym (mn t)) z)))

  lower-order : ∀ t {c d} (C : Matrix c d) → (∀ k → minors-gcd C k ≡ minors-gcd A-I k) →
    Lower.cells (suc (suc j)) ≤ t → minors-gcd C t ≢ 0 → TorsionOrder (Lower.H j) (minors-gcd C t)
  lower-order t C cn small nz = pin (λ h → TorsionOrder (Lower.H j) h) (Lower.boundary (suc j)) A-I C lower-gcd cn t
    (λ ρ → NP.≤-trans (rank-cols ρ) small) nz lower-torsion

  upper-order : ∀ t {c d} (C : Matrix c d) → (∀ k → minors-gcd C k ≡ minors-gcd Bᵗ-I k) →
    Upper.cells (suc (suc j)) ≤ t → minors-gcd C t ≢ 0 → TorsionOrder (Upper.H (suc j)) (minors-gcd C t)
  upper-order t C cn small nz = pin (λ h → TorsionOrder (Upper.H (suc j)) h) (Upper.boundary (suc (suc j))) Bᵗ-I C
    upper-gcd cn t (λ ρ → NP.≤-trans (rank-rows ρ) small) nz upper-torsion
