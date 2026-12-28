{-# OPTIONS --safe --without-K #-}
-- Tomov's paired torsion formula (6.1).
--
-- K is a finite simplicial complex with decidable membership, i = j+1, A = ∂_i, B = ∂_{i+1}ᵗ, E the i-simplices,
-- w : E → ℤ and P(x) = A diag(w_e x_e) Bᵗ. Let D_t be the gcd of all coefficients of all t×t minors of P. Then
--
--     D_t = gcd_I |∏_{e∈I} w_e| · |Tor H_{i−1}(K_I)| · |Tor H_i(K^{(i+1)}, K_{E∖I})|,
--
-- I over the t-element sets of i-simplices whose columns are independent in A and in B.
--
--   `Orders`, `torsion`    for independent I, the two minor gcds are the two torsion orders;
--   `paired-torsion`       formula (6.1).
--
-- A set I is an increasing t-word W of columns. Independence over ℚ is stated as: the t×t minors of the columns W
-- are not all zero, for A and for B.
--
-- Source: M. Tomov, Arithmetic tensor geometry and algebraic topology, Theorem 6.1 and Appendix N.1,
-- https://hexagonmath.org/pdf/2612.06018v1 .
module Arithmetic.PairedTorsionFormula where

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ; suc) renaming (_*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (any?; injective⇒≤)
open import Data.Fin.Subset using (Subset; _⊆_; ∣_∣)
open import Data.Fin.Subset.Properties using (_⊆?_)
open import Data.Integer.Base using (ℤ)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Vec.Properties using (≡-dec)
import Data.Bool.Properties as Bool
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; subst)
open import Agda.Primitive using (lzero)
open import Algebra.Bundles using (AbelianGroup)
open import Arithmetic.SubsetComplex using (Complex; mem)
open import Arithmetic.TorsionDeterminantalDivisor using (family-gcd; minors-gcd)
open import Arithmetic.MinorGcdLaws using (minors-gcd-transpose)
open import Arithmetic.PairedContentFormula using (columnsOf; module Content)
open import Group.Torsion using (TorsionOrder)
open import Arithmetic.RelativeSimplicialHomology using (module Pair; point-free)
open import Arithmetic.PairedSimplicialTorsion using (module Paired; minors-gcd-≡)

private
  variable v : ℕ

-- The packaging step, for an arbitrary family of column sets.
private
  pack : ∀ {n} {X : Set} (c : Fin n → X) (f g h : X → ℕ) (T : X → ℕ → ℕ → Set) →
    (∀ a → T (c a) (f (c a)) (g (c a))) → ∀ d → d ≡ family-gcd (λ a → h (c a) *ℕ (f (c a) *ℕ g (c a))) →
    ∃ λ (l : Fin n → ℕ) → ∃ λ (u : Fin n → ℕ) →
      (∀ a → T (c a) (l a) (u a)) × d ≡ family-gcd (λ a → h (c a) *ℕ (l a *ℕ u a))
  pack c f g h T o d e = (λ a → f (c a)) , (λ a → g (c a)) , o , e

module Formula (K : Complex v) (K? : ∀ U → Dec (mem K U)) (j t : ℕ) where

  module All = Pair K (point-free v) K? (λ U → U ⊆? Data.Fin.Subset.⊥)

  edges : ℕ
  edges = All.cells (suc (suc j))

  A : Fin (All.cells (suc j)) → Fin edges → ℤ
  A = All.boundary (suc j)

  B : Fin (All.cells (suc (suc (suc j)))) → Fin edges → ℤ
  B i e = All.boundary (suc (suc j)) e i

  -- The set of i-simplices listed by a column word.
  module At (W : Vec (Fin edges) t) where

    I : Subset v → Set
    I U = ∃ λ b → All.face (suc (suc j)) (lookup W b) ≡ U

    I? : ∀ U → Dec (I U)
    I? U = any? (λ b → ≡-dec Bool._≟_ (All.face (suc (suc j)) (lookup W b)) U)

    I⊆E : ∀ U → I U → mem K U × ∣ U ∣ ≡ suc (suc j)
    I⊆E U (b , e) = subst (λ U → mem K U × ∣ U ∣ ≡ suc (suc j)) e (proj₁ (All.face-cell (suc (suc j)) (lookup W b)))

    open Paired K K? j I I? I⊆E public hiding (module All)

    private
      cell-of : ∀ b → Lower.Cell (suc (suc j)) (All.face (suc (suc j)) (lookup W b))
      cell-of b = (inj₂ (b , refl) , proj₂ (proj₁ c)) , proj₂ c
        where c = All.face-cell (suc (suc j)) (lookup W b)

      upper-cell-of : ∀ b → Upper.Cell (suc (suc j)) (All.face (suc (suc j)) (lookup W b))
      upper-cell-of b = (((proj₁ (proj₁ c)) , NP.≤-trans (NP.≤-reflexive (proj₂ (proj₁ c))) (NP.n≤1+n _)) , proj₂ (proj₁ c)) ,
        outside
        where
        c = All.face-cell (suc (suc j)) (lookup W b)
        outside : ¬ mem K-co (All.face (suc (suc j)) (lookup W b))
        outside (inj₁ (_ , le)) = NP.<-irrefl refl (subst (Data.Nat.Base._≤ suc j) (proj₂ (proj₁ c)) le)
        outside (inj₂ (_ , o)) = o (b , refl)

      -- The position in W of a cell of either pair.
      at : ∀ b → Fin t
      at b = proj₁ (lower-I _ (Lower.face-cell (suc (suc j)) b))

      at-face : ∀ b → All.face (suc (suc j)) (lookup W (at b)) ≡ Lower.face (suc (suc j)) b
      at-face b = proj₂ (lower-I _ (Lower.face-cell (suc (suc j)) b))

      up : ∀ b → Fin t
      up b = proj₁ (upper-I _ (Upper.face-cell (suc (suc j)) b))

      up-face : ∀ b → All.face (suc (suc j)) (lookup W (up b)) ≡ Upper.face (suc (suc j)) b
      up-face b = proj₂ (upper-I _ (Upper.face-cell (suc (suc j)) b))

      column : ∀ b → lookup W (at b) ≡ lower-column b
      column b = All.face-injective (suc (suc j)) (trans (at-face b) (sym (lower-column-face b)))

      row : ∀ b → lookup W (up b) ≡ upper-row b
      row b = All.face-injective (suc (suc j)) (trans (up-face b) (sym (upper-row-face b)))

      back : ∀ c → ∃ λ b → Lower.face (suc (suc j)) b ≡ All.face (suc (suc j)) (lookup W c)
      back c = Lower.locate (suc (suc j)) _ (cell-of c)

      column⁻ : ∀ c → lower-column (proj₁ (back c)) ≡ lookup W c
      column⁻ c = All.face-injective (suc (suc j)) (trans (lower-column-face _) (proj₂ (back c)))

      above : ∀ c → ∃ λ b → Upper.face (suc (suc j)) b ≡ All.face (suc (suc j)) (lookup W c)
      above c = Upper.locate (suc (suc j)) _ (upper-cell-of c)

      row⁻ : ∀ c → upper-row (proj₁ (above c)) ≡ lookup W c
      row⁻ c = All.face-injective (suc (suc j)) (trans (upper-row-face _) (proj₂ (above c)))

    lower-minors : ∀ k → minors-gcd (columnsOf A W) k ≡ minors-gcd A-I k
    lower-minors = minors-gcd-≡ (columnsOf A W) A-I (λ a → a) at (λ a b → cong (A a) (sym (column b)))
      (λ a → a) (λ c → proj₁ (back c)) (λ a c → cong (A a) (sym (column⁻ c)))

    upper-minors : ∀ k → minors-gcd (columnsOf B W) k ≡ minors-gcd Bᵗ-I k
    upper-minors k = trans (minors-gcd-transpose (λ c i → All.boundary (suc (suc j)) (lookup W c) i) k)
      (minors-gcd-≡ (λ c i → All.boundary (suc (suc j)) (lookup W c) i) Bᵗ-I up (λ b → b)
        (λ a b → cong (λ e → All.boundary (suc (suc j)) e b) (sym (row a)))
        (λ c → proj₁ (above c)) (λ b → b)
        (λ c b → cong (λ e → All.boundary (suc (suc j)) e b) (sym (row⁻ c))) k)

    -- The two pairs have at most t cells of dimension i.
    lower-small : Lower.cells (suc (suc j)) Data.Nat.Base.≤ t
    lower-small = injective⇒≤ {f = at} λ {a} {b} e → Lower.face-injective (suc (suc j))
      (trans (sym (at-face a)) (trans (cong (λ c → All.face (suc (suc j)) (lookup W c)) e) (at-face b)))

    upper-small : Upper.cells (suc (suc j)) Data.Nat.Base.≤ t
    upper-small = injective⇒≤ {f = up} λ {a} {b} e → Upper.face-injective (suc (suc j))
      (trans (sym (up-face a)) (trans (cong (λ c → All.face (suc (suc j)) (lookup W c)) e) (up-face b)))

  open Content A B

  -- Theorem. For an independent set the minor gcds are the torsion orders.
  lowerH upperH : Vec (Fin edges) t → AbelianGroup lzero lzero
  lowerH W = At.Lower.H W j
  upperH W = At.Upper.H W (suc j)

  -- The two torsion orders of the set listed by W. A record type, so that Agda compares its arguments and does
  -- not unfold the groups.
  record Orders (W : Vec (Fin edges) t) (l u : ℕ) : Set where
    constructor orders
    field
      lower : TorsionOrder (lowerH W) l
      upper : TorsionOrder (upperH W) u

  torsion : ∀ w (W : Vec (Fin edges) t) → mA w t W ≢ 0 → mB w t W ≢ 0 → Orders W (mA w t W) (mB w t W)
  torsion w W a≢0 b≢0 = orders
    (At.lower-order W t (columnsOf A W) (At.lower-minors W) (At.lower-small W) a≢0)
    (At.upper-order W t (columnsOf B W) (At.upper-minors W) (At.upper-small W) b≢0)

  -- Theorem (6.1). The content of the t×t minors of P is the gcd over independent sets of the weight times the two
  -- torsion orders.
  paired-torsion : ∀ w → ∃ λ (lower : Fin (count w t) → ℕ) → ∃ λ (upper : Fin (count w t) → ℕ) →
    (∀ a → Orders (columns w t a) (lower a) (upper a))
    × content w t ≡ family-gcd (λ a → weight w t (columns w t a) *ℕ (lower a *ℕ upper a))
  paired-torsion w = pack (columns w t) (mA w t) (mB w t) (weight w t) Orders
    (λ a → torsion w (columns w t a) (proj₁ (proj₂ (independent w t a))) (proj₂ (proj₂ (independent w t a))))
    (content w t) (independent-formula w t)
