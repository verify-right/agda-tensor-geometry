{-# OPTIONS --safe --without-K #-}
-- Rigidity in the equality case of the squared covolume floor: W is a coordinate A_c after a unimodular change of basis.
--
-- Let W be a c×r integer matrix with zero row sums and det (W Wᵀ) = c+1. By `Arithmetic.RootLatticeFloor.covolume-equality`
-- some column word w₁ has Δ(w₁) = ε = ±1 (`normalizing-word`). Write B for the c×c minor of W on w₁ and set
--   Uᵢₐ = ε · D(columns of W on w₁, with entry i replaced by the unit row a),     V = U · W.
-- Linearity of D in position i gives V i k = ε · Δ(w₁[i→k]) for every column k (`product`). Therefore
--   * V i (w₁ l) = δᵢₗ, since replacing by a column of w₁ repeats a column;
--   * V i k = 0 for k outside w₁ and k ≠ kᵢ (`Arithmetic.RootLatticeColumns.outside-unique`);
--   * Σₖ V i k = 0, so V i kᵢ = −1.
-- All kᵢ agree (`Arithmetic.RootLatticeColumns.shared-column`); call the common column `apex`. Row i of V is e_{w₁ i} − e_apex
-- (`normal-form`), so V Vᵀ = I + J (`gram`), the Gram matrix of the coordinate lattice A_c. Also U·B = I and det U = ±1:
-- U is unimodular, so V is W in another basis of the same lattice.
-- Example: W = [[1,0,−1],[0,1,−1]] (A₂), w₁ = (0,1): U = I and V Vᵀ = [[2,1],[1,2]].
-- References: adjugate, S. Lang, Algebra, rev. 3rd ed., XIII Prop. 4.16; the lattice A_c, Conway–Sloane, Sphere Packings,
-- Lattices and Groups, Ch. 4 §6.1.
module Arithmetic.RootLatticeNormalForm where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; any?; suc-injective)
open import Data.Vec.Base using (Vec; lookup; map)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; -_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (decidable-stable)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Z.+-*-commutativeRing) using (sum; sum-cong-≋)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Z.+-*-commutativeRing) using (*-distribˡ-sum)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_; _ᵀ; I; _≋_; ·-assoc; ·-cong; ≋-refl; ≋-sym; ≋-trans)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; D; det-mul; det-cong; det-identity)
open import Matrix.Determinant.Multilinear Z.+-*-commutativeRing using (D-multilinear)
open import Arithmetic.ColumnReplacement
import Arithmetic.RootLatticeFloor as RL
open import Arithmetic.RootLatticeColumns using (outside-unique; shared-column)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (sort)

private variable c r : ℕ

------------------------------------------------------------------------
-- Difference rows and their Gram matrix

-- The two-case selector: 1 at the first, −1 at the second, otherwise 0.
sh : ∀ {A B : Set} → Dec A → Dec B → ℤ
sh (yes _) _ = + 1
sh (no _) (yes _) = -[1+ 0 ]
sh (no _) (no _) = + 0

-- e_p − e_q.
difference-row : Fin r → Fin r → Fin r → ℤ
difference-row p q m = sh (m ≟ p) (m ≟ q)

dr-p : ∀ (p q : Fin r) → difference-row p q p ≡ + 1
dr-p p q = go (p ≟ p) (p ≟ q)
  where
  go : (d : Dec (p ≡ p)) (d′ : Dec (p ≡ q)) → sh d d′ ≡ + 1
  go (yes _) _ = refl
  go (no ¬p) _ = ⊥-elim (¬p refl)

dr-q : ∀ (p q : Fin r) → p ≢ q → difference-row p q q ≡ -[1+ 0 ]
dr-q p q ne = go (q ≟ p) (q ≟ q)
  where
  go : (d : Dec (q ≡ p)) (d′ : Dec (q ≡ q)) → sh d d′ ≡ -[1+ 0 ]
  go (yes eq) _ = ⊥-elim (ne (sym eq))
  go (no _) (yes _) = refl
  go (no _) (no ¬q) = ⊥-elim (¬q refl)

dr-0 : ∀ (p q m : Fin r) → m ≢ p → m ≢ q → difference-row p q m ≡ + 0
dr-0 p q m np nq = go (m ≟ p) (m ≟ q)
  where
  go : (d : Dec (m ≡ p)) (d′ : Dec (m ≡ q)) → sh d d′ ≡ + 0
  go (yes eq) _ = ⊥-elim (np eq)
  go (no _) (yes eq) = ⊥-elim (nq eq)
  go (no _) (no _) = refl

-- Σ over two points.
sum-two : ∀ {n} (f : Fin n → ℤ) a b → a ≢ b → (∀ m → m ≢ a → m ≢ b → f m ≡ + 0) → sum f ≡ f a ℤ.+ f b
sum-two f zero zero ne h = ⊥-elim (ne refl)
sum-two f zero (suc b) ne h =
  cong (λ y → f zero ℤ.+ y) (sum-point (λ m → f (suc m)) b (λ m ne′ → h (suc m) (λ ()) (λ q → ne′ (suc-injective q))))
sum-two f (suc a) zero ne h =
  trans (cong (λ y → f zero ℤ.+ y) (sum-point (λ m → f (suc m)) a (λ m ne′ → h (suc m) (λ q → ne′ (suc-injective q)) (λ ()))))
    (Z.+-comm (f zero) (f (suc a)))
sum-two f (suc a) (suc b) ne h =
  trans (cong (λ y → y ℤ.+ sum (λ m → f (suc m))) (h zero (λ ()) (λ ())))
    (trans (Z.+-identityˡ _) (sum-two (λ m → f (suc m)) a b (λ q → ne (cong suc q))
      (λ m na nb → h (suc m) (λ q → na (suc-injective q)) (λ q → nb (suc-injective q)))))

-- Gram value of the coordinate lattice A_c: 2 on the diagonal, 1 elsewhere.
gd : ∀ {A : Set} → Dec A → ℤ
gd (yes _) = + 2
gd (no _) = + 1

gd-iff : ∀ {A B : Set} (d : Dec A) (d′ : Dec B) → (A → B) → (B → A) → gd d ≡ gd d′
gd-iff (yes _) (yes _) _ _ = refl
gd-iff (yes a) (no ¬b) f _ = ⊥-elim (¬b (f a))
gd-iff (no ¬a) (yes b) _ g = ⊥-elim (¬a (g b))
gd-iff (no _) (no _) _ _ = refl

-- ⟨e_p − e_q, e_p′ − e_q⟩ = 1 + δ_{pp′} when p, p′ ≠ q.
gram-difference : ∀ (p p′ q : Fin r) → p ≢ q → p′ ≢ q →
  sum (λ m → difference-row p q m ℤ.* difference-row p′ q m) ≡ gd (p ≟ p′)
gram-difference {r} p p′ q pq p′q = go (p ≟ p′)
  where
  go : (d : Dec (p ≡ p′)) → sum (λ m → difference-row p q m ℤ.* difference-row p′ q m) ≡ gd d
  go (yes refl) = trans (sum-two f p q pq off) (cong₂ ℤ._+_ (cong₂ ℤ._*_ (dr-p p q) (dr-p p q)) (cong₂ ℤ._*_ (dr-q p q pq) (dr-q p q pq)))
    where
    f : Fin r → ℤ
    f m = difference-row p q m ℤ.* difference-row p q m
    off : ∀ m → m ≢ p → m ≢ q → f m ≡ + 0
    off m np nq = trans (cong (λ y → y ℤ.* difference-row p q m) (dr-0 p q m np nq)) (Z.*-zeroˡ (difference-row p q m))
  go (no ne) = trans (sum-point f q off) (cong₂ ℤ._*_ (dr-q p q pq) (dr-q p′ q p′q))
    where
    f : Fin r → ℤ
    f m = difference-row p q m ℤ.* difference-row p′ q m
    off : ∀ m → m ≢ q → f m ≡ + 0
    off m nq = by m nq (m ≟ p)
      where
      by : ∀ m → m ≢ q → Dec (m ≡ p) → f m ≡ + 0
      by m nq (yes refl) = trans (cong (difference-row p q m ℤ.*_) (dr-0 p′ q m ne nq)) (Z.*-zeroʳ (difference-row p q m))
      by m nq (no np) = trans (cong (λ y → y ℤ.* difference-row p′ q m) (dr-0 p q m np nq)) (Z.*-zeroˡ (difference-row p′ q m))

------------------------------------------------------------------------
-- The identity matrix and unit determinants

I-same : ∀ {n} (i : Fin n) → I i i ≡ + 1
I-same zero = refl
I-same (suc i) = I-same i

I-diff : ∀ {n} {i m : Fin n} → i ≢ m → I i m ≡ + 0
I-diff {i = zero} {zero} ne = ⊥-elim (ne refl)
I-diff {i = zero} {suc m} ne = refl
I-diff {i = suc i} {zero} ne = refl
I-diff {i = suc i} {suc m} ne = I-diff (λ q → ne (cong suc q))

unit-left : ∀ a b → a ℤ.* b ≡ + 1 → a ≡ + 1 ⊎ a ≡ -[1+ 0 ]
unit-left a b e = go a (ℕP.m*n≡1⇒m≡1 ℤ.∣ a ∣ ℤ.∣ b ∣ (trans (sym (Z.abs-* a b)) (cong ℤ.∣_∣ e)))
  where
  go : ∀ a → ℤ.∣ a ∣ ≡ 1 → a ≡ + 1 ⊎ a ≡ -[1+ 0 ]
  go (+ .1) refl = inj₁ refl
  go -[1+ .0 ] refl = inj₂ refl

neg-from-sum : ∀ x y → x ℤ.+ y ≡ + 0 → y ≡ - x
neg-from-sum x y h =
  trans (sym (Z.+-identityˡ y)) (trans (cong (λ t → t ℤ.+ y) (sym (Z.+-inverseˡ x)))
    (trans (Z.+-assoc (- x) x y) (trans (cong (λ t → - x ℤ.+ t) h) (Z.+-identityʳ (- x)))))

unit-square : ∀ y → y ≡ + 1 ⊎ y ≡ -[1+ 0 ] → y ℤ.* y ≡ + 1
unit-square _ (inj₁ refl) = refl
unit-square _ (inj₂ refl) = refl

unit-nonzero : ∀ y → y ≡ + 1 ⊎ y ≡ -[1+ 0 ] → y ≢ + 0
unit-nonzero _ (inj₁ refl) ()
unit-nonzero _ (inj₂ refl) ()

------------------------------------------------------------------------
-- The change of basis

module _ (W : Matrix c r) (rowsum : ∀ a → sum (λ k → W a k) ≡ + 0) (w₀ : Vec (Fin r) c)
  (unit₀ : Δ W w₀ ≡ + 1 ⊎ Δ W w₀ ≡ -[1+ 0 ]) (e : det (W · (W ᵀ)) ≡ + suc c) where

  private
    ε₀ : ℤ
    ε₀ = Δ W w₀
    nz : Δ W w₀ ≢ + 0
    nz = unit-nonzero ε₀ unit₀
    x : Fin c → Fin r
    x = lookup w₀
    k : Fin c → Fin r
    k = RL.k W rowsum w₀ nz
    k-fresh : ∀ j l → k j ≢ x l
    k-fresh = RL.k-fresh W rowsum w₀ nz
    dist : ∀ {a b} → a ≢ b → x a ≢ x b
    dist = RL.distinct-letters W rowsum w₀ nz
    T : Fin c → Fin r → ℤ
    T i k′ = Δ W (upd w₀ i k′)

  -- The cofactor row of position i, signed by the unit ε₀.
  U : Matrix c c
  U i a = ε₀ ℤ.* D (upd (map (cols W) w₀) i (I a))

  private
    V : Fin c → Fin r → ℤ
    V i k′ = ε₀ ℤ.* T i k′

    -- Linearity of D in row i: (U · W) = ε₀ · T.
    product : ∀ i k′ → (U · W) i k′ ≡ V i k′
    product i k′ = trans (sum-cong-≋ {c} pointwise)
      (sym (trans (cong (ε₀ ℤ.*_) (trans (Δ-upd W w₀ i k′) (pos-linear D-multilinear i (map (cols W) w₀) (cols W k′))))
        (*-distribˡ-sum {c} ε₀ (λ a → cols W k′ a ℤ.* D (upd (map (cols W) w₀) i (I a))))))
      where
      pointwise : ∀ a → U i a ℤ.* W a k′ ≡ ε₀ ℤ.* (cols W k′ a ℤ.* D (upd (map (cols W) w₀) i (I a)))
      pointwise a = trans (Z.*-assoc ε₀ (D (upd (map (cols W) w₀) i (I a))) (W a k′))
        (cong (ε₀ ℤ.*_) (Z.*-comm (D (upd (map (cols W) w₀) i (I a))) (W a k′)))

    -- Columns outside w₀ other than k i have zero replacement minor.
    T-outside : ∀ i k′ → (∀ l → k′ ≢ x l) → k′ ≢ k i → T i k′ ≡ + 0
    T-outside i k′ out ne = decidable-stable (T i k′ Z.≟ + 0)
      (λ nzT → ne (outside-unique W rowsum w₀ nz e i k′ out nzT))

    T-other : ∀ i k′ → k′ ≢ x i → k′ ≢ k i → T i k′ ≡ + 0
    T-other i k′ nx nk = by (any? (λ l → k′ ≟ x l))
      where
      by : Dec (∃ λ l → k′ ≡ x l) → T i k′ ≡ + 0
      by (yes (l , refl)) = replacement-repeat W w₀ i l (λ q → nx (cong x q))
      by (no ¬in) = T-outside i k′ (λ l q → ¬in (l , q)) nk

    T-same : ∀ i → T i (x i) ≡ ε₀
    T-same i = cong (Δ W) (upd-lookup w₀ i)

    T-k : ∀ i → T i (k i) ≡ - ε₀
    T-k i = neg-from-sum ε₀ (T i (k i)) total
      where
      two : sum (T i) ≡ T i (x i) ℤ.+ T i (k i)
      two = sum-two (T i) (x i) (k i) (λ q → k-fresh i i (sym q)) (λ m nx nk → T-other i m nx nk)
      total : ε₀ ℤ.+ T i (k i) ≡ + 0
      total = trans (cong (λ y → y ℤ.+ T i (k i)) (sym (T-same i))) (trans (sym two) (replacement-sum W rowsum w₀ i))

    V-shape : ∀ i m → V i m ≡ difference-row (x i) (k i) m
    V-shape i m = by (m ≟ x i) (m ≟ k i)
      where
      by : (d : Dec (m ≡ x i)) (d′ : Dec (m ≡ k i)) → V i m ≡ sh d d′
      by (yes refl) _ = trans (cong (ε₀ ℤ.*_) (T-same i)) (unit-square ε₀ unit₀)
      by (no _) (yes refl) = trans (cong (ε₀ ℤ.*_) (T-k i)) (trans (sym (Z.neg-distribʳ-* ε₀ ε₀)) (cong -_ (unit-square ε₀ unit₀)))
      by (no nx) (no nk) = trans (cong (ε₀ ℤ.*_) (T-other i m nx nk)) (Z.*-zeroʳ ε₀)

  -- The common column k of all rows.
  apex : Fin c → Fin r
  apex = RL.k W rowsum w₀ (unit-nonzero (Δ W w₀) unit₀)

  apex-shared : ∀ i j → apex i ≡ apex j
  apex-shared = shared-column W rowsum w₀ (unit-nonzero (Δ W w₀) unit₀) e

  -- In the basis U, row i of W is e_{w₀ i} − e_apex.
  normal-form : ∀ i m → (U · W) i m ≡ difference-row (lookup w₀ i) (apex i) m
  normal-form i m = trans (product i m) (V-shape i m)

  -- U is a left inverse of the minor B on w₀.
  left-inverse : (U · (λ a m → W a (lookup w₀ m))) ≋ I
  left-inverse i m = trans (normal-form i (lookup w₀ m)) (by (i ≟ m))
    where
    by : Dec (i ≡ m) → difference-row (lookup w₀ i) (apex i) (lookup w₀ m) ≡ I i m
    by (yes refl) = trans (dr-p (lookup w₀ i) (apex i)) (sym (I-same i))
    by (no ne) = trans (dr-0 (lookup w₀ i) (apex i) (lookup w₀ m) (λ q → distinct-letters-ne ne q) (λ q → fresh i m (sym q)))
      (sym (I-diff ne))
      where
      distinct-letters-ne : ∀ {a b} → a ≢ b → lookup w₀ b ≢ lookup w₀ a
      distinct-letters-ne ne′ q = RL.distinct-letters W rowsum w₀ (unit-nonzero (Δ W w₀) unit₀) (λ z → ne′ (sym z)) q
      fresh : ∀ j l → apex j ≢ lookup w₀ l
      fresh = RL.k-fresh W rowsum w₀ (unit-nonzero (Δ W w₀) unit₀)

  unimodular : det U ≡ + 1 ⊎ det U ≡ -[1+ 0 ]
  unimodular = unit-left (det U) (det (λ a m → W a (lookup w₀ m)))
    (trans (sym (det-mul U (λ a m → W a (lookup w₀ m)))) (trans (det-cong left-inverse) (det-identity c)))

  -- The Gram matrix of the rows of U·W is I + J.
  gram : ∀ i j → ((U · W) · ((U · W) ᵀ)) i j ≡ gd (i ≟ j)
  gram i j = trans (sum-cong-≋ {r} pointwise)
    (trans (gram-difference (lookup w₀ i) (lookup w₀ j) (apex i) (λ q → fresh i i (sym q)) (λ q → fresh i j (sym q)))
      (gd-iff (lookup w₀ i ≟ lookup w₀ j) (i ≟ j) (λ q → decidable-stable (i ≟ j) (λ ne → RL.distinct-letters W rowsum w₀ (unit-nonzero (Δ W w₀) unit₀) ne q)) (cong (lookup w₀))))
    where
    fresh : ∀ j l → apex j ≢ lookup w₀ l
    fresh = RL.k-fresh W rowsum w₀ (unit-nonzero (Δ W w₀) unit₀)
    pointwise : ∀ m → (U · W) i m ℤ.* (U · W) j m ≡ difference-row (lookup w₀ i) (apex i) m ℤ.* difference-row (lookup w₀ j) (apex i) m
    pointwise m = cong₂ ℤ._*_ (normal-form i m) (trans (normal-form j m) (cong (λ q → difference-row (lookup w₀ j) q m) (sym (apex-shared i j))))

-- Some minor of W on a word of the equality case is ±1: the sorted version of any word with a nonzero minor.
normalizing-word : (W : Matrix c r) (rowsum : ∀ a → sum (λ k → W a k) ≡ + 0) (w₀ : Vec (Fin r) c) (nz : Δ W w₀ ≢ + 0) →
  det (W · (W ᵀ)) ≡ + suc c → Δ W (sort w₀) ≡ + 1 ⊎ Δ W (sort w₀) ≡ -[1+ 0 ]
normalizing-word W rowsum w₀ nz e = from (RL.covolume-equality W rowsum w₀ nz e)
  where
  from : (∃ λ (h : Fin (suc _) → Vec (Fin _) _) → (∀ {a b} → h a ≡ h b → a ≡ b) × h zero ≡ sort w₀ ×
    (∀ i → _ × (Δ W (h i) ≡ + 1 ⊎ Δ W (h i) ≡ -[1+ 0 ]))) → Δ W (sort w₀) ≡ + 1 ⊎ Δ W (sort w₀) ≡ -[1+ 0 ]
  from (h , _ , hz , unit) = subst (λ w → Δ W w ≡ + 1 ⊎ Δ W w ≡ -[1+ 0 ]) hz (proj₂ (unit zero))

-- Gram matrices transform by congruence: (A W)(A W)ᵀ = A (W Wᵀ) Aᵀ.
gram-congruence : ∀ {n} (A : Matrix n n) (W : Matrix n r) → ((A · W) · ((A · W) ᵀ)) ≋ (A · ((W · (W ᵀ)) · (A ᵀ)))
gram-congruence {n} {r} A W =
  ≋-trans (·-cong {A = A · W} ≋-refl transpose-product)
    (≋-trans (·-assoc A W ((W ᵀ) · (A ᵀ))) (·-cong {A = A} ≋-refl (≋-sym (·-assoc W (W ᵀ) (A ᵀ)))))
  where
  transpose-product : ((A · W) ᵀ) ≋ ((W ᵀ) · (A ᵀ))
  transpose-product i j = sum-cong-≋ {r} (λ l → Z.*-comm (A j l) (W l i))

-- End to end: zero row sums, a nonzero maximal minor and det (W Wᵀ) = c+1 give a unimodular U with
-- U·W having rows e_{w₁ i} − e_apex and Gram matrix I + J; Gram(U W) = U Gram(W) Uᵀ.
root-lattice-rigidity : (W : Matrix c r) (rowsum : ∀ a → sum (λ k → W a k) ≡ + 0) (w₀ : Vec (Fin r) c) (nz : Δ W w₀ ≢ + 0) →
  det (W · (W ᵀ)) ≡ + suc c →
  ∃ λ (w₁ : Vec (Fin r) c) → ∃ λ (U : Matrix c c) → ∃ λ (apex : Fin c → Fin r) →
    (det U ≡ + 1 ⊎ det U ≡ -[1+ 0 ]) × (∀ i j → apex i ≡ apex j) ×
    (∀ i m → (U · W) i m ≡ difference-row (lookup w₁ i) (apex i) m) ×
    (∀ i j → ((U · W) · ((U · W) ᵀ)) i j ≡ gd (i ≟ j)) ×
    (((U · W) · ((U · W) ᵀ)) ≋ (U · ((W · (W ᵀ)) · (U ᵀ))))
root-lattice-rigidity W rowsum w₀ nz e =
  sort w₀ , U W rowsum (sort w₀) un e , apex W rowsum (sort w₀) un e , unimodular W rowsum (sort w₀) un e ,
  apex-shared W rowsum (sort w₀) un e , normal-form W rowsum (sort w₀) un e , gram W rowsum (sort w₀) un e ,
  gram-congruence (U W rowsum (sort w₀) un e) W
  where
  un = normalizing-word W rowsum w₀ nz e
