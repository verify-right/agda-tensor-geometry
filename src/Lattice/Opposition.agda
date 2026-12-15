{-# OPTIONS --safe --without-K #-}
-- Opposition of two graded flags.
--
-- Data: a joint multiplicity table m (`Lattice.JointGrade`) on p rows and q columns, and integer grades a (rows),
-- b (columns). The flags are *opposed* if every cell with positive multiplicity has opposite grades:
--     m i j > 0 ⇒ aᵢ + bⱼ = 0.                                          (`Opposed`)
-- Theorem `opposed⇔defect-zero`: opposition holds iff  Σᵢⱼ mᵢⱼ (aᵢ + bⱼ)² = 0. The terms are nonnegative, so the
-- sum vanishes iff every term does; this is the equality case of the polarization identity (`Lattice.Polarization`)
-- for the grades (a, −b). The sum is computed in ℕ with |aᵢ + bⱼ|, and `defect-cast` identifies it with the ℤ sum.
-- Consequences for tables with row marginals Rᵢ and column marginals Sⱼ (`Lattice.Polarization` hypotheses):
--   * `first-moments`: Σᵢ Rᵢ aᵢ + Σⱼ Sⱼ bⱼ = 0;
--   * `equal-norms`:   Σᵢ Rᵢ aᵢ² = Σⱼ Sⱼ bⱼ²;
--   * `pairing`:       Σᵢⱼ mᵢⱼ aᵢ bⱼ = − Σᵢ Rᵢ aᵢ², and Σᵢ Rᵢ aᵢ² ≥ 0.
-- So the grade distribution of one flag is the reflection of the other.
-- Source: RationalAbc/LocalEstimate/FiltrationOpposition.lean (alpoge-lean-deobfuscated); finite counterpart for tables.
module Lattice.Opposition where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_; 0ℤ; -_; ∣_∣; -[1+_])
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl; sym; trans; cong; cong₂)
open import Finite.SumZ
open import Lattice.JointGrade using (sumN)
import Lattice.Polarization

private
  sumZ-pos : ∀ n (f : ℕ → ℕ) → sumZ n (λ j → + f j) ≡ + sumN n f
  sumZ-pos zero f = refl
  sumZ-pos (suc n) f = trans (cong (_+ + f n) (sumZ-pos n f)) (sym (ZP.pos-+ (sumN n f) (f n)))

  -- A ℕ-sum vanishes iff every term in range does.
  sumN-zero⇒ : ∀ n (f : ℕ → ℕ) → sumN n f ≡ 0 → ∀ i → i <ₙ n → f i ≡ 0
  sumN-zero⇒ zero f _ i ()
  sumN-zero⇒ (suc n) f z i i<sn with NP.m<1+n⇒m<n∨m≡n i<sn
  ... | inj₂ refl = NP.m+n≡0⇒n≡0 (sumN n f) z
  ... | inj₁ i<n = sumN-zero⇒ n f (NP.m+n≡0⇒m≡0 (sumN n f) z) i i<n

  ⇒-sumN-zero : ∀ n (f : ℕ → ℕ) → (∀ i → i <ₙ n → f i ≡ 0) → sumN n f ≡ 0
  ⇒-sumN-zero zero f _ = refl
  ⇒-sumN-zero (suc n) f h = trans (cong (ℕ._+ f n) (⇒-sumN-zero n f (λ i i<n → h i (NP.m<n⇒m<1+n i<n)))) (h n (NP.n<1+n n))

  sq-abs : ∀ x → x * x ≡ + (∣ x ∣ ℕ.* ∣ x ∣)
  sq-abs (+ n) = sym (ZP.pos-* n n)
  sq-abs -[1+ n ] = refl

module _ (p q : ℕ) (m : ℕ → ℕ → ℕ) (a b : ℕ → ℤ) where

  sum2 : (ℕ → ℕ → ℤ) → ℤ
  sum2 f = sumZ p (λ i → sumZ q (f i))

  Opposed : Set
  Opposed = ∀ i j → i <ₙ p → j <ₙ q → 0 <ₙ m i j → a i + b j ≡ 0ℤ

  -- Σᵢⱼ mᵢⱼ (aᵢ + bⱼ)², in ℤ and in ℕ.
  defect : ℤ
  defect = sum2 (λ i j → + m i j * ((a i + b j) * (a i + b j)))

  cell : ℕ → ℕ → ℕ
  cell i j = m i j ℕ.* (∣ a i + b j ∣ ℕ.* ∣ a i + b j ∣)

  defectℕ : ℕ
  defectℕ = sumN p (λ i → sumN q (cell i))

  defect-cast : defect ≡ + defectℕ
  defect-cast = trans (sumZ-cong p (λ i _ → trans (sumZ-cong q (λ j _ → cast i j)) (sumZ-pos q (cell i)))) (sumZ-pos p (λ i → sumN q (cell i)))
    where
    cast : ∀ i j → + m i j * ((a i + b j) * (a i + b j)) ≡ + cell i j
    cast i j = trans (cong (λ z → + m i j * z) (sq-abs (a i + b j))) (sym (ZP.pos-* (m i j) (∣ a i + b j ∣ ℕ.* ∣ a i + b j ∣)))

  opposed⇒defect-zero : Opposed → defectℕ ≡ 0
  opposed⇒defect-zero op = ⇒-sumN-zero p _ (λ i i<p → ⇒-sumN-zero q _ (λ j j<q → zero-cell i j i<p j<q))
    where
    zero-cell : ∀ i j → i <ₙ p → j <ₙ q → cell i j ≡ 0
    zero-cell i j i<p j<q with m i j in eq
    ... | zero = refl
    ... | suc k = trans (cong (λ z → suc k ℕ.* (z ℕ.* z)) (cong ∣_∣ (op i j i<p j<q (subst-pos eq)))) (NP.*-zeroʳ (suc k))
      where subst-pos : m i j ≡ suc k → 0 <ₙ m i j
            subst-pos e = PE.subst (0 <ₙ_) (sym e) (NP.0<1+n {k})

  defect-zero⇒opposed : defectℕ ≡ 0 → Opposed
  defect-zero⇒opposed z i j i<p j<q pos with NP.m*n≡0⇒m≡0∨n≡0 (m i j) cell0
    where
    cell0 : cell i j ≡ 0
    cell0 = sumN-zero⇒ q (cell i) (sumN-zero⇒ p (λ i → sumN q (cell i)) z i i<p) j j<q
  ... | inj₁ m0 = ⊥-pos (PE.subst (0 <ₙ_) m0 pos)
    where ⊥-pos : 0 <ₙ 0 → _
          ⊥-pos ()
  ... | inj₂ sq0 with NP.m*n≡0⇒m≡0∨n≡0 (∣ a i + b j ∣) sq0
  ...   | inj₁ e = ZP.∣i∣≡0⇒i≡0 e
  ...   | inj₂ e = ZP.∣i∣≡0⇒i≡0 e

  opposed⇔defect-zero : (Opposed → defect ≡ 0ℤ) × (defect ≡ 0ℤ → Opposed)
  opposed⇔defect-zero = (λ op → trans defect-cast (cong +_ (opposed⇒defect-zero op))) ,
                        (λ z → defect-zero⇒opposed (ZP.+-injective (trans (sym defect-cast) z)))

------------------------------------------------------------------------
-- Cellwise identities for opposed cells

private
  neg-from : ∀ x y → x + y ≡ 0ℤ → y ≡ - x
  neg-from x y e = trans (aux x y) (trans (cong (λ t → (- x) + t) e) (ZP.+-identityʳ (- x)))
    where aux : ∀ x y → y ≡ - x + (x + y)
          aux = solve-∀

  cell₁ : ∀ μ x y → μ ≡ + 0 ⊎ x + y ≡ 0ℤ → μ * (x + y) ≡ 0ℤ
  cell₁ μ x y (inj₁ e) = trans (cong (_* (x + y)) e) (ZP.*-zeroˡ (x + y))
  cell₁ μ x y (inj₂ e) = trans (cong (μ *_) e) (ZP.*-zeroʳ μ)

  cell₂′ : ∀ μ x y → y ≡ - x → μ * x * x ≡ μ * y * y
  cell₂′ μ x .(- x) refl = solve-∀′ μ x
    where solve-∀′ : ∀ μ x → μ * x * x ≡ μ * (- x) * (- x)
          solve-∀′ = solve-∀

  cell₂ : ∀ μ x y → μ ≡ + 0 ⊎ x + y ≡ 0ℤ → μ * x * x ≡ μ * y * y
  cell₂ μ x y (inj₁ refl) = z x y
    where z : ∀ x y → + 0 * x * x ≡ + 0 * y * y
          z = solve-∀
  cell₂ μ x y (inj₂ e) = cell₂′ μ x y (neg-from x y e)

  cell₃′ : ∀ μ x y → y ≡ - x → μ * x * y ≡ - (μ * x * x)
  cell₃′ μ x .(- x) refl = solve-∀′ μ x
    where solve-∀′ : ∀ μ x → μ * x * (- x) ≡ - (μ * x * x)
          solve-∀′ = solve-∀

  cell₃ : ∀ μ x y → μ ≡ + 0 ⊎ x + y ≡ 0ℤ → μ * x * y ≡ - (μ * x * x)
  cell₃ μ x y (inj₁ refl) = z x y
    where z : ∀ x y → + 0 * x * y ≡ - (+ 0 * x * x)
          z = solve-∀
  cell₃ μ x y (inj₂ e) = cell₃′ μ x y (neg-from x y e)

  sumZ-zero : ∀ n → sumZ n (λ _ → 0ℤ) ≡ 0ℤ
  sumZ-zero zero = refl
  sumZ-zero (suc n) = trans (cong (_+ 0ℤ) (sumZ-zero n)) refl

  -- "m i j = 0 or aᵢ + bⱼ = 0" from opposition.
  cases : ∀ {p q} {m : ℕ → ℕ → ℕ} {a b : ℕ → ℤ} → Opposed p q m a b → ∀ i j → i <ₙ p → j <ₙ q → + m i j ≡ + 0 ⊎ a i + b j ≡ 0ℤ
  cases {m = m} op i j i<p j<q with m i j in eq
  ... | zero = inj₁ refl
  ... | suc k = inj₂ (op i j i<p j<q (PE.subst (0 <ₙ_) (sym eq) (NP.0<1+n {k})))

------------------------------------------------------------------------
-- Moments, norms and pairing

module _ (p q : ℕ) (m : ℕ → ℕ → ℕ) (R S : ℕ → ℕ) (a b : ℕ → ℤ)
         (rowM : ∀ i → i <ₙ p → sumN q (m i) ≡ R i) (colM : ∀ j → j <ₙ q → sumN p (λ i → m i j) ≡ S j)
         (op : Opposed p q m a b) where

  norm²ʳ norm²ᶜ pair : ℤ
  norm²ʳ = Lattice.Polarization.norm²ʳ p q m R S a b
  norm²ᶜ = Lattice.Polarization.norm²ᶜ p q m R S a b
  pair = Lattice.Polarization.pair p q m R S a b

  private
    cs : ∀ i j → i <ₙ p → j <ₙ q → + m i j ≡ + 0 ⊎ a i + b j ≡ 0ℤ
    cs = cases {p} {q} {m} {a} {b} op

    s2 : (ℕ → ℕ → ℤ) → ℤ
    s2 = sum2 p q m a b
    mul-comm : ∀ x y → x * y ≡ y * x
    mul-comm = solve-∀

    rowsL : s2 (λ i j → + m i j * a i) ≡ sumZ p (λ i → + R i * a i)
    rowsL = sumZ-cong p λ i i<p →
      trans (sumZ-cong q (λ j _ → mul-comm (+ m i j) (a i)))
        (trans (sumZ-scale q (a i) (λ j → + m i j))
          (trans (cong (a i *_) (trans (sumZ-pos q (m i)) (cong +_ (rowM i i<p)))) (mul-comm (a i) (+ R i))))

    colsL : s2 (λ i j → + m i j * b j) ≡ sumZ q (λ j → + S j * b j)
    colsL = trans (sumZ-swap p q (λ i j → + m i j * b j)) (sumZ-cong q λ j j<q →
      trans (sumZ-cong p (λ i _ → mul-comm (+ m i j) (b j)))
        (trans (sumZ-scale p (b j) (λ i → + m i j))
          (trans (cong (b j *_) (trans (sumZ-pos p (λ i → m i j)) (cong +_ (colM j j<q)))) (mul-comm (b j) (+ S j)))))

    zero-sum : ∀ (f : ℕ → ℕ → ℤ) → (∀ i j → i <ₙ p → j <ₙ q → f i j ≡ 0ℤ) → s2 f ≡ 0ℤ
    zero-sum f h = trans (sumZ-cong p (λ i i<p → trans (sumZ-cong q (λ j j<q → h i j i<p j<q)) (sumZ-zero q))) (sumZ-zero p)

  first-moments : sumZ p (λ i → + R i * a i) + sumZ q (λ j → + S j * b j) ≡ 0ℤ
  first-moments = trans (cong₂ _+_ (sym rowsL) (sym colsL))
    (trans (sym (trans (sumZ-cong p (λ i _ → sumZ-add q (λ j → + m i j * a i) (λ j → + m i j * b j))) (sumZ-add p _ _)))
      (trans (sumZ-cong p (λ i i<p → sumZ-cong q (λ j j<q → distrib (+ m i j) (a i) (b j)))) (zero-sum _ (λ i j i<p j<q → cell₁ (+ m i j) (a i) (b j) (cs i j i<p j<q)))))
    where distrib : ∀ μ x y → μ * x + μ * y ≡ μ * (x + y)
          distrib = solve-∀

  private
    rowsQ : s2 (λ i j → + m i j * a i * a i) ≡ norm²ʳ
    rowsQ = Lattice.Polarization.rows p q m R S a b rowM colM
    colsQ : s2 (λ i j → + m i j * b j * b j) ≡ norm²ᶜ
    colsQ = Lattice.Polarization.cols p q m R S a b rowM colM

    cellwise : ∀ {f g : ℕ → ℕ → ℤ} → (∀ i j → i <ₙ p → j <ₙ q → f i j ≡ g i j) → s2 f ≡ s2 g
    cellwise h = sumZ-cong p (λ i i<p → sumZ-cong q (λ j j<q → h i j i<p j<q))

  equal-norms : norm²ʳ ≡ norm²ᶜ
  equal-norms = trans (sym rowsQ) (trans (cellwise (λ i j i<p j<q → cell₂ (+ m i j) (a i) (b j) (cs i j i<p j<q))) colsQ)

  -- pair = Σ mᵢⱼ aᵢ bⱼ = − norm²ʳ.
  pairing : pair ≡ - norm²ʳ
  pairing = trans (cellwise (λ i j i<p j<q → trans (cell₃ (+ m i j) (a i) (b j) (cs i j i<p j<q)) (neg-as (+ m i j * a i * a i))))
              (trans (Lattice.Polarization.sum2-scale p q m R S a b (- + 1) (λ i j → + m i j * a i * a i))
                (trans (cong (λ t → (- + 1) * t) rowsQ) (neg-one norm²ʳ)))
    where neg-as : ∀ x → - x ≡ (- + 1) * x
          neg-as = solve-∀
          neg-one : ∀ x → (- + 1) * x ≡ - x
          neg-one = solve-∀

  -- norm²ʳ is a natural number, so the pairing is ≤ 0.
  norm-nonneg : ∃ λ N → norm²ʳ ≡ + N
  norm-nonneg = sumN p (λ i → R i ℕ.* (∣ a i ∣ ℕ.* ∣ a i ∣)) ,
    trans (sumZ-cong p (λ i _ → cellN i)) (sumZ-pos p (λ i → R i ℕ.* (∣ a i ∣ ℕ.* ∣ a i ∣)))
    where
    cellN : ∀ i → + R i * a i * a i ≡ + (R i ℕ.* (∣ a i ∣ ℕ.* ∣ a i ∣))
    cellN i = trans (assoc (+ R i) (a i) (a i)) (trans (cong (λ t → + R i * t) (sq-abs (a i))) (sym (ZP.pos-* (R i) (∣ a i ∣ ℕ.* ∣ a i ∣))))
      where assoc : ∀ x y z → x * y * z ≡ x * (y * z)
            assoc = solve-∀
