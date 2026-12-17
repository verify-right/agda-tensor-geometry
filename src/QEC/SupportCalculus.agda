{-# OPTIONS --safe --without-K #-}
-- Support-nonincreasing maps and distance transport.
--
-- Over a finite field, `wt v` is the Hamming weight (number of nonzero coordinates) and `wtM ψ` the weight of a
-- matrix. Contracting a product-code vector ψ (an n₁ × n₂ matrix) with a vector h̄ on the second factor,
-- P_h̄(ψ) = ψ h̄, never increases weight: wt (ψ h̄) ≤ #nonzero rows of ψ ≤ wtM ψ (`contract-weight`).
-- `distance-transport` is the general principle: a weight-nonincreasing map sending nontrivial elements to nontrivial
-- elements transports a distance lower bound back. With P_h̄ a chain map whose image detects nontriviality through a
-- dual logical witness (atg_11, Bravyi–Hastings §3), this gives d ≥ dᵢ for homological products; that instantiation
-- is not formalized here.
-- Reference: S. Bravyi, M. B. Hastings, "Homological product codes", STOC 2014, arXiv:1311.0885 (the projection
-- argument; exact lemma number still to be checked).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module QEC.SupportCalculus {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_; all?; any?)
open import Data.Nat.Base using (_≤_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_; Σ-syntax)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary using (Dec; yes; no; ¬_; ¬?)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import Data.Empty using (⊥-elim)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong)
open import Presentation.Image isField inverse nontrivial using (dot-zeroRow)
open import Lattice.IndicatorSum using (sumI; sumI-mono; sumI-≤; sumI-point)
import Presentation.RowComplement isField inverse nontrivial as RC
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (0#)

-- Hamming weight.
wt : ∀ {n} → Row n → ℕ
wt v = sumI (λ i → ¬? (v i ≟ 0#)) (λ _ → 1)

-- Rows that are not identically zero, and the weight of a matrix.
nonzero-row : ∀ {m n} → Matrix m n → Fin m → Set
nonzero-row ψ i = ¬ (∀ j → ψ i j ≡ 0#)

nonzero-row? : ∀ {m n} (ψ : Matrix m n) i → Dec (nonzero-row ψ i)
nonzero-row? ψ i = ¬? (all? (λ j → ψ i j ≟ 0#))

rows : ∀ {m n} → Matrix m n → ℕ
rows ψ = sumI (nonzero-row? ψ) (λ _ → 1)

wtM : ∀ {m n} → Matrix m n → ℕ
wtM ψ = sumI {Q = λ _ → ⊤} (λ _ → yes tt) (λ i → wt (ψ i))

-- A nonzero vector has positive weight.
wt-pos : ∀ {n} (v : Row n) → ¬ (∀ j → v j ≡ 0#) → 1 ≤ wt v
wt-pos v nz with any? (λ j → ¬? (v j ≟ 0#))
... | yes (j , vj) = sumI-point (λ i → ¬? (v i ≟ 0#)) (λ _ → 1) j vj
... | no none = ⊥-elim (nz (λ j → dec-zero j (v j ≟ 0#)))
  where
  dec-zero : ∀ j → Dec (v j ≡ 0#) → v j ≡ 0#
  dec-zero j (yes e) = e
  dec-zero j (no ne) = ⊥-elim (none (j , ne))

-- Contraction with h̄ does not increase weight.
contract-rows : ∀ {m n} (ψ : Matrix m n) (h : Row n) → wt (RC.apply ψ h) ≤ rows ψ
contract-rows ψ h = sumI-mono (λ i → ¬? (RC.apply ψ h i ≟ 0#)) (nonzero-row? ψ) (λ _ → 1)
  (λ i nz allz → nz (dot-zeroRow (ψ i) h allz))

rows-weight : ∀ {m n} (ψ : Matrix m n) → rows ψ ≤ wtM ψ
rows-weight ψ = ℕP.≤-trans (sumI-≤ (nonzero-row? ψ) (λ _ → 1) (λ i → wt (ψ i)) (λ i nz → wt-pos (ψ i) nz))
  (sumI-mono (nonzero-row? ψ) (λ _ → yes tt) (λ i → wt (ψ i)) (λ _ _ → tt))

contract-weight : ∀ {m n} (ψ : Matrix m n) (h : Row n) → wt (RC.apply ψ h) ≤ wtM ψ
contract-weight ψ h = ℕP.≤-trans (contract-rows ψ h) (rows-weight ψ)

-- Distance transport along weight-nonincreasing maps that preserve nontriviality.
distance-transport : ∀ {a b} {A : Set a} {B : Set b} (wtA : A → ℕ) (wtB : B → ℕ) (NA : A → Set) (NB : B → Set)
  (f : A → B) → (∀ x → NA x → NB (f x)) → (∀ x → wtB (f x) ≤ wtA x) →
  ∀ d → (∀ y → NB y → d ≤ wtB y) → ∀ x → NA x → d ≤ wtA x
distance-transport wtA wtB NA NB f pres mono d bound x nx = ℕP.≤-trans (bound (f x) (pres x nx)) (mono x)

------------------------------------------------------------------------
-- P_h̄ is a chain map: for ∂ψ = δ₁ ψ + ψ E (E = δ₂ᵀ, product differential on n₁ × n₂ matrices) and E h̄ = 0,
-- (∂ψ) h̄ = δ₁ (ψ h̄) (`contract-chain`). Hence cycles map to cycles (`contract-cycle`) and boundaries to boundaries
-- (`contract-boundary`).

open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import Presentation.Join isField inverse nontrivial using (dot-add-vec)
open import Presentation.Image isField inverse nontrivial using (dot-zeroVec)
open CommutativeRing Field using (_+_; +-identityʳ)
open import Relation.Binary.PropositionalEquality using (cong₂)

∂ : ∀ {n₁ n₂} → Matrix n₁ n₁ → Matrix n₂ n₂ → Matrix n₁ n₂ → Matrix n₁ n₂
∂ D₁ E ψ i j = (D₁ ∙ ψ) i j + (ψ ∙ E) i j

contract-chain : ∀ {n₁ n₂} (D₁ : Matrix n₁ n₁) (E : Matrix n₂ n₂) (ψ : Matrix n₁ n₂) (h : Row n₂) →
  (∀ j → RC.apply E h j ≡ 0#) → ∀ i → RC.apply (∂ D₁ E ψ) h i ≡ RC.apply D₁ (RC.apply ψ h) i
contract-chain D₁ E ψ h Eh i = trans (dot-add-vec′ ((D₁ ∙ ψ) i) ((ψ ∙ E) i) h)
  (trans (cong₂ _+_ (sym (dot-dot (D₁ i) ψ h)) (trans (sym (dot-dot (ψ i) E h)) (trans (dot-cong (ψ i) Eh) (dot-zeroVec (ψ i))))) (+-identityʳ _))
  where
  open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)
  dot-add-vec′ : ∀ {k} (u v x : Row k) → dot (λ j → u j + v j) x ≡ dot u x + dot v x
  dot-add-vec′ u v x = trans (dot-sym _ x) (trans (dot-add-vec x u v) (cong₂ _+_ (dot-sym x u) (dot-sym x v)))

contract-cycle : ∀ {n₁ n₂} (D₁ : Matrix n₁ n₁) (E : Matrix n₂ n₂) (ψ : Matrix n₁ n₂) (h : Row n₂) →
  (∀ j → RC.apply E h j ≡ 0#) → (∀ i j → ∂ D₁ E ψ i j ≡ 0#) → ∀ i → RC.apply D₁ (RC.apply ψ h) i ≡ 0#
contract-cycle D₁ E ψ h Eh cyc i = trans (sym (contract-chain D₁ E ψ h Eh i)) (trans (dot-cong (∂ D₁ E ψ i) (λ _ → refl)) (dot-zeroRow (∂ D₁ E ψ i) h (cyc i)))

contract-boundary : ∀ {n₁ n₂} (D₁ : Matrix n₁ n₁) (E : Matrix n₂ n₂) (χ ψ : Matrix n₁ n₂) (h : Row n₂) →
  (∀ j → RC.apply E h j ≡ 0#) → (∀ i j → ψ i j ≡ ∂ D₁ E χ i j) → ∀ i → RC.apply ψ h i ≡ RC.apply D₁ (RC.apply χ h) i
contract-boundary D₁ E χ ψ h Eh e i = trans (dot-cong′ h) (contract-chain D₁ E χ h Eh i)
  where
  open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)
  dot-cong′ : ∀ x → dot (ψ i) x ≡ dot (∂ D₁ E χ i) x
  dot-cong′ x = trans (dot-sym (ψ i) x) (trans (dot-cong x (e i)) (dot-sym x _))

-- Product distance lower bound, conditional on dual witnesses: if every nontrivial product cycle ψ has a cocycle h̄
-- of the second factor with ψ h̄ nontrivial in the first factor (`Witness`), and every nontrivial cycle of the first
-- factor has weight ≥ d₁, then every nontrivial product cycle has weight ≥ d₁. The existence of witnesses (from a
-- dual logical basis via Künneth) is not formalized here.
product-lower-bound : ∀ {n₁ n₂} (NT₁ : Row n₁ → Set) (NT : Matrix n₁ n₂ → Set) (d₁ : ℕ) →
  (∀ v → NT₁ v → d₁ ≤ wt v) →
  (Witness : ∀ ψ → NT ψ → Σ[ h ∈ Row n₂ ] NT₁ (RC.apply ψ h)) →
  ∀ ψ → NT ψ → d₁ ≤ wtM ψ
product-lower-bound NT₁ NT d₁ bound₁ witness ψ nt =
  let (h , nth) = witness ψ nt in ℕP.≤-trans (bound₁ _ nth) (contract-weight ψ h)

-- Weight of an outer product: wtM (x yᵀ) = wt x · wt y (ingredient of the upper bound d ≤ d₁ d₂; that x yᵀ is a
-- nontrivial product cycle for nontrivial x, y is the Künneth statement, not formalized here).
private
  open import Data.Nat.Base using (_*_) renaming (_+_ to _+ℕ_)
  open CommutativeRing Field using () renaming (_*_ to _·_)
  open import Lattice.IndicatorSum using (sumI-cong; sumI-ext)
  open import Relation.Binary.PropositionalEquality using (cong)
  open import Algebra.Properties.Ring (CommutativeRing.ring Field) using ()

  -- In a field, a · y = 0 with a ≠ 0 forces y = 0.
  cancel : ∀ a y → ¬ a ≡ 0# → a · y ≡ 0# → y ≡ 0#
  cancel a y na e = let (b , ab) = inverse a na in
    trans (sym (CommutativeRing.*-identityˡ Field y)) (trans (cong (_· y) (sym (trans (CommutativeRing.*-comm Field b a) ab)))
      (trans (CommutativeRing.*-assoc Field b a y) (trans (cong (b ·_) e) (CommutativeRing.zeroʳ Field b))))

  wt-scale : ∀ {n} a (y : Row n) → ¬ a ≡ 0# → wt (λ j → a · y j) ≡ wt y
  wt-scale a y na = sumI-cong (λ j → ¬? ((a · y j) ≟ 0#)) (λ j → ¬? (y j ≟ 0#)) (λ _ → 1)
    (λ j nz yz → nz (trans (cong (a ·_) yz) (CommutativeRing.zeroʳ Field a)))
    (λ j ny az → ny (cancel a (y j) na az))

  wt-zero-scale : ∀ {n} a (y : Row n) → a ≡ 0# → wt (λ j → a · y j) ≡ 0
  wt-zero-scale {n} a y az = sumI-empty′ (λ j nz → nz (trans (cong (_· y j) az) (CommutativeRing.zeroˡ Field (y j))))
    where
    open import Lattice.IndicatorSum using (sumI-empty)
    sumI-empty′ = sumI-empty (λ j → ¬? ((a · y j) ≟ 0#)) (λ _ → 1)

  -- Σ over all i of [x i ≠ 0] c equals (number of i with x i ≠ 0) · c.
  sum-const : ∀ {m} {P : Fin m → Set} (P? : ∀ i → Dec (P i)) c → sumI P? (λ _ → c) ≡ sumI P? (λ _ → 1) * c
  sum-const {Data.Nat.Base.zero} P? c = refl
  sum-const {Data.Nat.Base.suc m} P? c with P? Data.Fin.Base.zero
  ... | yes _ = trans (cong (c +ℕ_) (sum-const (λ i → P? (Data.Fin.Base.suc i)) c)) refl
  ... | no _ = sum-const (λ i → P? (Data.Fin.Base.suc i)) c

outer-weight : ∀ {m n} (x : Row m) (y : Row n) → wtM (λ i j → x i · y j) ≡ wt x * wt y
outer-weight x y = trans (split-sum x) (sum-const (λ i → ¬? (x i ≟ 0#)) (wt y))
  where
  -- Rows with x i = 0 contribute 0; the others contribute wt y.
  split-sum : ∀ {m} (x : Row m) → wtM (λ i j → x i · y j) ≡ sumI (λ i → ¬? (x i ≟ 0#)) (λ _ → wt y)
  split-sum {Data.Nat.Base.zero} x = refl
  split-sum {Data.Nat.Base.suc m} x with x Data.Fin.Base.zero ≟ 0#
  ... | yes z = trans (cong (_+ℕ wtM (λ i j → x (Data.Fin.Base.suc i) · y j)) (wt-zero-scale (x Data.Fin.Base.zero) y z)) (split-sum (λ i → x (Data.Fin.Base.suc i)))
  ... | no nz = cong₂ _+ℕ_ (wt-scale (x Data.Fin.Base.zero) y nz) (split-sum (λ i → x (Data.Fin.Base.suc i)))

------------------------------------------------------------------------
-- Product logical coordinates x(h₁, h₂) ψ = ⟨h₁, ψ h₂⟩ = ⟨ψ, h₁ ⊗ h₂⟩ (atg_11 §4). For cocycles (δ₁ᵀ h₁ = 0,
-- E h₂ = 0) they vanish on boundaries (`coord-boundary`), so they are functions on product homology.

coord : ∀ {n₁ n₂} → Row n₁ → Row n₂ → Matrix n₁ n₂ → Fin q
coord h₁ h₂ ψ = dot h₁ (RC.apply ψ h₂)

coord-boundary : ∀ {n₁ n₂} (D₁ : Matrix n₁ n₁) (E : Matrix n₂ n₂) (χ ψ : Matrix n₁ n₂) (h₁ : Row n₁) (h₂ : Row n₂) →
  (∀ k → dot (λ i → D₁ i k) h₁ ≡ 0#) → (∀ j → RC.apply E h₂ j ≡ 0#) → (∀ i j → ψ i j ≡ ∂ D₁ E χ i j) → coord h₁ h₂ ψ ≡ 0#
coord-boundary D₁ E χ ψ h₁ h₂ cocyc₁ Eh e =
  trans (dot-cong h₁ (contract-boundary D₁ E χ ψ h₂ Eh e))
  (trans (dot-dot h₁ D₁ (RC.apply χ h₂))
  (trans (dot-cong′ (λ k → cocyc₁ k)) (dot-zeroRow (λ _ → 0#) (RC.apply χ h₂) (λ _ → refl))))
  where
  open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)
  dot-cong′ : (∀ k → dot (λ i → D₁ i k) h₁ ≡ 0#) → dot (λ k → dot h₁ (λ i → D₁ i k)) (RC.apply χ h₂) ≡ dot (λ _ → 0#) (RC.apply χ h₂)
  dot-cong′ z = trans (dot-sym _ (RC.apply χ h₂)) (trans (dot-cong (RC.apply χ h₂) (λ k → trans (dot-sym h₁ _) (z k))) (dot-sym (RC.apply χ h₂) _))

------------------------------------------------------------------------
-- Check weight of the product differential: the row of ∂ at (i, j), as a matrix of coefficients, is
-- (row i of δ₁) ⊗ eⱼ + eᵢ ⊗ (column j of E), of weight ≤ wt (row i of δ₁) + wt (column j of E) (`check-weight`).

open import Lattice.IndicatorSum using (sumI-union)
import Data.Nat.Base as ℕ
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)

private
  wt-+ : ∀ {n} (u v : Row n) → wt (λ k → u k + v k) ≤ wt u ℕ.+ wt v
  wt-+ u v = sumI-union (λ k → ¬? (u k ≟ 0#)) (λ k → ¬? (v k ≟ 0#)) (λ k → ¬? ((u k + v k) ≟ 0#)) (λ _ → 1) pick
    where
    open import Data.Sum.Base using (inj₁; inj₂)
    open CommutativeRing Field using (+-identityˡ)
    pick : ∀ k → ¬ (u k + v k ≡ 0#) → ¬ (u k ≡ 0#) Data.Sum.Base.⊎ ¬ (v k ≡ 0#)
    pick k nz with u k ≟ 0#
    ... | no nu = inj₁ nu
    ... | yes uz = inj₂ (λ vz → nz (trans (cong₂ _+_ uz vz) (+-identityˡ 0#)))
      where import Data.Sum.Base

  wtM-+ : ∀ {m n} (A B : Matrix m n) → wtM (λ i j → A i j + B i j) ≤ wtM A ℕ.+ wtM B
  wtM-+ A B = ℕP.≤-trans (sumI-≤ (λ _ → yes tt) _ _ (λ i _ → wt-+ (A i) (B i)))
    (ℕP.≤-reflexive (sum-+ A B))
    where
    open import Data.Nat.Base using () renaming (_+_ to _+ℕ_)
    sum-+ : ∀ {m n} (A B : Matrix m n) → sumI {Q = λ _ → ⊤} (λ _ → yes tt) (λ i → wt (A i) +ℕ wt (B i)) ≡ wtM A +ℕ wtM B
    sum-+ {Data.Nat.Base.zero} A B = refl
    sum-+ {Data.Nat.Base.suc m} A B = trans (cong₂ _+ℕ_ refl (sum-+ (λ i → A (Data.Fin.Base.suc i)) (λ i → B (Data.Fin.Base.suc i))))
      (swap4 (wt (A Data.Fin.Base.zero)) (wt (B Data.Fin.Base.zero)) _ _)
      where
      swap4 : ∀ a b c d → (a +ℕ b) +ℕ (c +ℕ d) ≡ (a +ℕ c) +ℕ (b +ℕ d)
      swap4 a b c d = trans (ℕP.+-assoc a b (c +ℕ d)) (trans (cong (a +ℕ_) (trans (sym (ℕP.+-assoc b c d)) (trans (cong (_+ℕ d) (ℕP.+-comm b c)) (ℕP.+-assoc c b d)))) (sym (ℕP.+-assoc a c (b +ℕ d))))
      open import Relation.Binary.PropositionalEquality using (cong)

private
  open import Lattice.IndicatorSum using (sumI-split; sumI-empty)
  open import Data.Bool.Base using (if_then_else_)
  open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
  open import Relation.Nullary using (does)
  open import Data.Empty using (⊥)

  -- Rows of the identity have weight one.
  id-nonzero : ∀ {n} (j l : Fin n) → ¬ (Id n j l ≡ 0#) → l ≡ j
  id-nonzero j l nz with j ≟ l
  ... | yes e = sym e
  ... | no _ = ⊥-elim (nz refl)

  id-at : ∀ {n} (j : Fin n) → ¬ (Id n j j ≡ 0#)
  id-at j with j ≟ j
  ... | yes _ = nontrivial
  ... | no ne = ⊥-elim (ne refl)

  wt-unit : ∀ {n} (j : Fin n) → wt (Id n j) ≡ 1
  wt-unit {n} j = trans (sumI-split {Q = λ _ → ⊥} (λ l → ¬? (Id n j l ≟ 0#)) (λ _ → no (λ ())) (λ _ → 1) j
      (λ l nz → inj₁ (id-nonzero j l nz)) (λ { l (inj₁ refl) → id-at j ; l (inj₂ ()) }) (λ ()))
    (cong (1 ℕ.+_) (sumI-empty {n = n} {Q = λ _ → ⊥} (λ _ → no (λ ())) (λ _ → 1) (λ _ ())))
    where open import Relation.Binary.PropositionalEquality using (cong)

-- The coefficient matrix of row (i, j) of ∂ and its weight.
check-row : ∀ {n₁ n₂} (D₁ : Matrix n₁ n₁) (E : Matrix n₂ n₂) → Fin n₁ → Fin n₂ → Matrix n₁ n₂
check-row {n₁} {n₂} D₁ E i j k l = (D₁ i k · Id n₂ j l) + (Id n₁ i k · E l j)

check-weight : ∀ {n₁ n₂} (D₁ : Matrix n₁ n₁) (E : Matrix n₂ n₂) i j →
  wtM (check-row D₁ E i j) ≤ wt (D₁ i) ℕ.+ wt (λ l → E l j)
check-weight {n₁} {n₂} D₁ E i j = ℕP.≤-trans (wtM-+ (λ k l → D₁ i k · Id n₂ j l) (λ k l → Id n₁ i k · E l j))
  (ℕP.≤-reflexive (cong₂ ℕ._+_ (trans (outer-weight (D₁ i) (Id n₂ j)) (trans (cong (wt (D₁ i) ℕ.*_) (wt-unit j)) (ℕP.*-identityʳ _)))
                               (trans (outer-weight (Id n₁ i) (λ l → E l j)) (trans (cong (ℕ._* wt (λ l → E l j)) (wt-unit i)) (ℕP.+-identityʳ _)))))
  where open import Relation.Binary.PropositionalEquality using (cong)
