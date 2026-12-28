{-# OPTIONS --safe --without-K #-}
-- Torsion of the relative simplicial homology H_i(K,L) with integer coefficients, for finite complexes K, L on
-- the vertices {0,…,v−1}.
--
-- A face with s vertices has dimension s − 1. The chain group `C s` is C_{s−1}(K)/C_{s−1}(L) itself: an element
-- is an integer function supported on the s-element faces of K, and two of them are equal when they agree at
-- every subset outside L. The boundary is the signed vertex deletion `Algebra.DeletionComplex.∂`. Both complexes
-- contain ∅, so C 0 is trivial, and
--
--     `H i` = ker(C (i+1) → C i) / im(C (i+2) → C (i+1)) = H_i(K,L),
--
-- ordinary (not reduced) homology. For L = {∅} (`point-free`) it is H_i(K).
--
-- The faces of K outside L with s vertices are listed by `face s`, and `boundary s` is the integer incidence matrix
-- between the lists for s and s + 1. Proved:
--
--   `boundary²`           boundary s · boundary (s+1) = 0;
--   `coordinates`         C s ≅ ℤ^(cells s), and the boundary becomes the matrix (`square`);
--   `homology-matrix`     ker/im of the matrices ≅ H_i(K,L);
--   `relative-torsion`    |Tor H_i(K,L)| = gcd of the r×r minors of `boundary (i+1)`, r its rational rank;
--   `torsion-by-minors`   the same for every rank r and every torsion count h.
--
-- L need not be contained in K; the group is then that of the pair (K, K ∩ L).
--
-- Sources: A. Hatcher, Algebraic Topology, §2.1 (relative homology), https://pi.math.cornell.edu/~hatcher/AT/AT.pdf ;
-- M. Tomov, Arithmetic tensor geometry and algebraic topology, Theorem 6.1 and Appendices D and N.1,
-- https://hexagonmath.org/pdf/2612.06018v1 .
module Arithmetic.RelativeSimplicialHomology where

open import Agda.Primitive using (lzero)
open import Data.Bool.Base using (Bool; true; false; _∧_; not)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base as N using (ℕ; zero; suc; _^_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; _⊆_; ∣_∣; ⊥)
open import Data.Fin.Subset.Properties using (⊆-refl; ⊥⊆; s⊆s; out⊆)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; -_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Nullary using (Dec; yes; no; ¬_; does)
open import Relation.Nullary.Decidable using (_×?_; ¬?; dec-true; dec-false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Finite.Enum using (Enumeration; enum; step)
open import Presentation.DeletionMatrix Z.+-*-commutativeRing using (D; δ; sumV; sumV-cong; sumV-0; apply; apply-∂; DD)
open import Presentation.SubsetIndex using (enc; dec; dec-enc; enc-dec; module Sums)
open Sums Z.+-*-commutativeRing using (sum-dec)
import Algebra.DeletionComplex (CommutativeRing.+-abelianGroup Z.+-*-commutativeRing) as DC
open import Arithmetic.SubsetComplex using (Complex; mem; empty; down)
open import Arithmetic.MatrixIndex using (columns; action)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank)
open import Arithmetic.TorsionDeterminantalDivisor using (minors-gcd)
open import Group.Torsion using (Iso; TorsionOrder)
open import Group.SubquotientHomology using (Hom; homology; homology-iso)
import Arithmetic.HomologyTorsion as HT

private
  variable v : ℕ

------------------------------------------------------------------------
-- Support of the incidence matrix: D V W ≠ 0 only when V is W without one vertex.

δ-support : (V W : Subset v) → V ≡ W ⊎ δ V W ≡ + 0
δ-support [] [] = inj₁ refl
δ-support (false ∷ V) (true ∷ W) = inj₂ refl
δ-support (true ∷ V) (false ∷ W) = inj₂ refl
δ-support (false ∷ V) (false ∷ W) with δ-support V W
... | inj₁ e = inj₁ (cong (false ∷_) e)
... | inj₂ z = inj₂ z
δ-support (true ∷ V) (true ∷ W) with δ-support V W
... | inj₁ e = inj₁ (cong (true ∷_) e)
... | inj₂ z = inj₂ z

D-support : (V W : Subset v) → (V ⊆ W × ∣ W ∣ ≡ suc ∣ V ∣) ⊎ D V W ≡ + 0
D-support [] [] = inj₂ refl
D-support (true ∷ V) (false ∷ W) = inj₂ refl
D-support (false ∷ V) (true ∷ W) with δ-support V W
... | inj₁ refl = inj₁ (out⊆ ⊆-refl , refl)
... | inj₂ z = inj₂ z
D-support (false ∷ V) (false ∷ W) with D-support V W
... | inj₁ (i , c) = inj₁ (s⊆s i , c)
... | inj₂ z = inj₂ z
D-support (true ∷ V) (true ∷ W) with D-support V W
... | inj₁ (i , c) = inj₁ (s⊆s i , cong suc c)
... | inj₂ z = inj₂ (cong -_ z)

------------------------------------------------------------------------
-- A sum over Fin m of a function supported on S is the sum over the listing of S.

sum-enum : ∀ {m} (S : Fin m → Bool) (f : Fin m → ℤ) → (∀ y → S y ≡ false → f y ≡ + 0) →
  sum f ≡ sum (λ k → f (Enumeration.elt (enum S) k))
sum-enum {zero} S f off = refl
sum-enum {suc m} S f off = go (S zero) refl
  where
  tail = enum (λ y → S (suc y))
  rest : sum (λ y → f (suc y)) ≡ sum (λ k → f (suc (Enumeration.elt tail k)))
  rest = sum-enum (λ y → S (suc y)) (λ y → f (suc y)) (λ y → off (suc y))
  go : ∀ b (e : S zero ≡ b) → sum f ≡ sum (λ k → f (Enumeration.elt (step S tail b e) k))
  go true e = cong (λ z → f zero + z) rest
  go false e = trans (cong (_+ sum (λ y → f (suc y))) (off zero e)) (trans (Z.+-identityˡ _) rest)

------------------------------------------------------------------------
-- The complex {∅}

point-free : ∀ v → Complex v
point-free v = record { mem = _⊆ ⊥ ; empty = ⊆-refl ; down = λ i j x → j (i x) }

------------------------------------------------------------------------
-- The pair (K, L)

module Pair (K L : Complex v) (K? : ∀ U → Dec (mem K U)) (L? : ∀ U → Dec (mem L U)) where

  Chain : Set
  Chain = Subset v → ℤ

  -- c vanishes away from the s-element faces of K.
  Supported : ℕ → Chain → Set
  Supported s c = ∀ V → ¬ (mem K V × ∣ V ∣ ≡ s) → c V ≡ + 0

  -- C_{s−1}(K) / C_{s−1}(L).
  C : ℕ → AbelianGroup lzero lzero
  C s = record
    { Carrier = ∃ (Supported s)
    ; _≈_ = λ c d → ∀ V → ¬ mem L V → proj₁ c V ≡ proj₁ d V
    ; _∙_ = λ c d → (λ V → proj₁ c V + proj₁ d V) , λ V o → cong₂ _+_ (proj₂ c V o) (proj₂ d V o)
    ; ε = (λ _ → + 0) , λ _ _ → refl
    ; _⁻¹ = λ c → (λ V → - proj₁ c V) , λ V o → cong -_ (proj₂ c V o)
    ; isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record
              { isEquivalence = record
                { refl = λ _ _ → refl ; sym = λ e V o → sym (e V o) ; trans = λ e f V o → trans (e V o) (f V o) }
              ; ∙-cong = λ e f V o → cong₂ _+_ (e V o) (f V o) }
            ; assoc = λ c d e V _ → Z.+-assoc (proj₁ c V) (proj₁ d V) (proj₁ e V) }
          ; identity = (λ c V _ → Z.+-identityˡ (proj₁ c V)) , (λ c V _ → Z.+-identityʳ (proj₁ c V)) }
        ; inverse = (λ c V _ → Z.+-inverseˡ (proj₁ c V)) , (λ c V _ → Z.+-inverseʳ (proj₁ c V))
        ; ⁻¹-cong = λ e V o → cong -_ (e V o) }
      ; comm = λ c d V _ → Z.+-comm (proj₁ c V) (proj₁ d V) }
    }

  -- The boundary of a chain on (s+1)-faces of K is a chain on s-faces of K.
  ∂-supported : ∀ s c → Supported (suc s) c → Supported s (DC.∂ c)
  ∂-supported s c h V o = trans (sym (apply-∂ c V)) (trans (sumV-cong {v} term) (sumV-0 {v}))
    where
    term : ∀ W → D V W * c W ≡ + 0
    term W with D-support V W
    ... | inj₂ z = trans (cong (_* c W) z) (Z.*-zeroˡ (c W))
    ... | inj₁ (i , n) = trans (cong (D V W *_)
            (h W (λ (k , w) → o (down K i k , NP.suc-injective (trans (sym n) w))))) (Z.*-zeroʳ (D V W))

  -- Chains that agree outside L have boundaries that agree outside L, because L is closed under subsets.
  ∂-relative : ∀ (c d : Chain) → (∀ V → ¬ mem L V → c V ≡ d V) → ∀ V → ¬ mem L V → DC.∂ c V ≡ DC.∂ d V
  ∂-relative c d e V o = trans (sym (apply-∂ c V)) (trans (sumV-cong {v} term) (apply-∂ d V))
    where
    term : ∀ W → D V W * c W ≡ D V W * d W
    term W with D-support V W
    ... | inj₂ z = trans (cong (_* c W) z) (trans (Z.*-zeroˡ (c W)) (sym (trans (cong (_* d W) z) (Z.*-zeroˡ (d W)))))
    ... | inj₁ (i , _) = cong (D V W *_) (e W (λ l → o (down L i l)))

  ∂ : ∀ s → Hom (C (suc s)) (C s)
  ∂ s = record
    { ⟦_⟧ = λ c → DC.∂ (proj₁ c) , ∂-supported s (proj₁ c) (proj₂ c)
    ; isGroupHomomorphism = record
      { isMonoidHomomorphism = record
        { isMagmaHomomorphism = record
          { isRelHomomorphism = record { cong = λ {c} {d} → ∂-relative (proj₁ c) (proj₁ d) }
          ; homo = λ c d V _ → DC.∂-add (proj₁ c) (proj₁ d) V }
        ; ε-homo = λ V _ → DC.∂-zero V }
      ; ⁻¹-homo = λ c V _ → DC.∂-inverse (proj₁ c) V }
    }

  -- H_i(K, L; ℤ).
  H : ℕ → AbelianGroup lzero lzero
  H i = homology (C (suc (suc i))) (C (suc i)) (C i) (∂ (suc i)) (∂ i)

  ----------------------------------------------------------------------
  -- The listed faces of K outside L with s vertices

  Cell : ℕ → Subset v → Set
  Cell s V = (mem K V × ∣ V ∣ ≡ s) × ¬ mem L V

  cell? : ∀ s V → Dec (Cell s V)
  cell? s V = (K? V ×? (∣ V ∣ NP.≟ s)) ×? ¬? (L? V)

  private
    select : ∀ s → Fin (2 ^ v) → Bool
    select s i = does (cell? s (dec i))

    module E s = Enumeration (enum (select s))

    truth : ∀ {A : Set} (d : Dec A) → does d ≡ true → A
    truth (yes a) _ = a
    truth (no _) ()

    falsity : ∀ {A : Set} (d : Dec A) → does d ≡ false → ¬ A
    falsity (no n) _ = n
    falsity (yes _) ()

  cells : ℕ → ℕ
  cells s = E.n s

  face : ∀ s → Fin (cells s) → Subset v
  face s a = dec (E.elt s a)

  face-cell : ∀ s a → Cell s (face s a)
  face-cell s a = truth (cell? s (face s a)) (E.in-S s a)

  locate : ∀ s V → Cell s V → ∃ λ a → face s a ≡ V
  locate s V c = let a , e = E.index s (enc V) (dec-true (cell? s (dec (enc V))) (subst (Cell s) (sym (dec-enc V)) c))
                 in a , trans (cong dec e) (dec-enc V)

  face-injective : ∀ s {a b} → face s a ≡ face s b → a ≡ b
  face-injective s {a} {b} e = E.inj s
    (trans (sym (enc-dec {v} (E.elt s a))) (trans (cong enc e) (enc-dec {v} (E.elt s b))))

  -- A sum over all subsets of a function supported on the cells is the sum over their list.
  sum-cells : ∀ s (g : Chain) → (∀ V → ¬ Cell s V → g V ≡ + 0) → sumV g ≡ sum (λ a → g (face s a))
  sum-cells s g off = trans (sumV-cong {v} (λ V → cong g (sym (dec-enc V))))
    (trans (sym (sum-dec {v} (λ i → g (dec i))))
      (sum-enum (select s) (λ i → g (dec i)) (λ i e → off (dec i) (falsity (cell? s (dec i)) e))))

  ----------------------------------------------------------------------
  -- The incidence matrices

  -- Rows: cells with s vertices. Columns: cells with s + 1 vertices.
  boundary : ∀ s → Matrix (cells s) (cells (suc s))
  boundary s a b = D (face s a) (face (suc s) b)

  -- A sum D V W · g W over all W is a sum over the listed cells, for V outside L and g supported on faces of K.
  expand : ∀ s V → ¬ mem L V → (g : Chain) → Supported (suc s) g →
    sumV (λ W → D V W * g W) ≡ sum (λ b → D V (face (suc s) b) * g (face (suc s) b))
  expand s V o g h = sum-cells (suc s) (λ W → D V W * g W) term
    where
    term : ∀ W → ¬ Cell (suc s) W → D V W * g W ≡ + 0
    term W n with D-support V W
    ... | inj₂ z = trans (cong (_* g W) z) (Z.*-zeroˡ (g W))
    ... | inj₁ (i , _) = trans (cong (D V W *_) (h W (λ k → n (k , λ l → o (down L i l))))) (Z.*-zeroʳ (D V W))

  boundary² : ∀ s → boundary s · boundary (suc s) ≋ O
  boundary² s a b = trans (sym (expand s U (proj₂ (face-cell s a)) (λ V → D V W) supported)) (DD U W)
    where
    U = face s a
    W = face (suc (suc s)) b
    supported : Supported (suc s) (λ V → D V W)
    supported V n with D-support V W
    ... | inj₂ z = z
    ... | inj₁ (i , c) = ⊥-elim (n (down K i (proj₁ (proj₁ w)) , NP.suc-injective (trans (sym c) (proj₂ (proj₁ w)))))
      where w = face-cell (suc (suc s)) b

  ----------------------------------------------------------------------
  -- Coordinates of relative chains

  extend : ∀ s → Matrix (cells s) 1 → Chain
  extend s x V = value (cell? s V)
    where
    value : Dec (Cell s V) → ℤ
    value (yes c) = x (proj₁ (locate s V c)) zero
    value (no _) = + 0

  extend-off : ∀ s x V → ¬ Cell s V → extend s x V ≡ + 0
  extend-off s x V n with cell? s V
  ... | yes c = ⊥-elim (n c)
  ... | no _ = refl

  extend-face : ∀ s x a → extend s x (face s a) ≡ x a zero
  extend-face s x a with cell? s (face s a)
  ... | yes c = cong (λ b → x b zero) (face-injective s (proj₂ (locate s (face s a) c)))
  ... | no n = ⊥-elim (n (face-cell s a))

  coordinates : ∀ s → Iso (C s) (columns (cells s))
  coordinates s = record
    { hom = record
      { ⟦_⟧ = λ c a _ → proj₁ c (face s a)
      ; isGroupHomomorphism = record
        { isMonoidHomomorphism = record
          { isMagmaHomomorphism = record
            { isRelHomomorphism = record { cong = λ e a _ → e (face s a) (proj₂ (face-cell s a)) }
            ; homo = λ _ _ _ _ → refl }
          ; ε-homo = λ _ _ → refl }
        ; ⁻¹-homo = λ _ _ _ → refl } }
    ; reflect = λ {c} {d} e V o → agree c d e V o (cell? s V)
    ; onto = λ x → (extend s x , λ V n → extend-off s x V (λ c → n (proj₁ c))) ,
        λ { a zero → sym (extend-face s x a) }
    }
    where
    agree : ∀ (c d : ∃ (Supported s)) → (∀ a (j : Fin 1) → proj₁ c (face s a) ≡ proj₁ d (face s a)) →
      ∀ V → ¬ mem L V → Dec (Cell s V) → proj₁ c V ≡ proj₁ d V
    agree c d e V o (yes p) = let a , q = locate s V p in subst (λ V → proj₁ c V ≡ proj₁ d V) q (e a zero)
    agree c d e V o (no n) = trans (proj₂ c V (λ k → n (k , o))) (sym (proj₂ d V (λ k → n (k , o))))

  private
    module X s = Iso (coordinates s)

  -- In coordinates the boundary map is the incidence matrix.
  square : ∀ s (c : ∃ (Supported (suc s))) →
    (λ a (_ : Fin 1) → DC.∂ (proj₁ c) (face s a)) ≋ boundary s · X.⟦_⟧ (suc s) c
  square s c a _ = trans (sym (apply-∂ (proj₁ c) (face s a)))
    (expand s (face s a) (proj₂ (face-cell s a)) (proj₁ c) (proj₂ c))

  ----------------------------------------------------------------------
  -- Homology and its torsion

  homology-matrix : ∀ i → Iso (H i) (HT.H (boundary (suc i)) (boundary i) (boundary² i))
  homology-matrix i = homology-iso (∂ (suc i)) (∂ i) (action (boundary (suc i))) (action (boundary i))
    (coordinates (suc (suc i))) (coordinates (suc i)) (coordinates i) (square (suc i)) (square i)

  -- Some r is the rational rank of the incidence matrix, and Tor H_i(K,L) has gcd-of-r×r-minors many elements.
  relative-torsion : ∀ i → ∃ λ r → Rank (λ a b → ι (boundary (suc i) a b)) r ×
    TorsionOrder (H i) (minors-gcd (boundary (suc i)) r)
  relative-torsion i = HT.transferred (boundary (suc i)) (boundary i) (boundary² i) (homology-matrix i)

  torsion-by-minors : ∀ i {r h} → Rank (λ a b → ι (boundary (suc i) a b)) r → TorsionOrder (H i) h →
    h ≡ minors-gcd (boundary (suc i)) r
  torsion-by-minors i = HT.transferred-minors (boundary (suc i)) (boundary i) (boundary² i) (homology-matrix i)
