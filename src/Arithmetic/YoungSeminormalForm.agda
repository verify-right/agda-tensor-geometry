{-# OPTIONS --safe --without-K #-}

-- Young's seminormal form: the action of an adjacent transposition on the seminormal vectors.
--
-- Let t be a standard tableau of partition shape, y = x + 1 entries, σ = (x y), c_m(t) = column − row of m,
-- and d = c_y(t) − c_x(t) (the axial distance).  Let v_t = e_t + (standard polytabloids with tabloid
-- strictly below {t}) be the seminormal vector (`Arithmetic.SeminormalVector`).  Then d ≠ 0 and
--   * `same-row`:     σ v_t = v_t                              if x and y are in one row;
--   * `same-column`:  σ v_t = − v_t                            if x and y are in one column;
--   * `raise-action`: σ v_t = (1/d) v_t + v_u                  if y is in a higher row than x;
--   * `lower-action`: σ v_t = (1/d) v_t + (1 − 1/d²) v_u       if y is in a lower row than x.
-- In the last two cases u, which is t with x and y exchanged, is standard.  `seminormal-form` combines the
-- cases.  The coefficient of v_u depends on the normalisation of the vectors: here e_t has coefficient 1
-- in v_t.
--
-- Example.  Shape (2,1): the standard tableaux are t = 1 2 / 3 and u = 1 3 / 2.  For σ = (2 3) the axial
-- distance is −2 in t and 2 in u, so σ v_u = ½ v_u + v_t and σ v_t = −½ v_t + ¾ v_u.
--
-- Proof.  By the relations σ X_x σ + σ = X_y and σ X_m = X_m σ (m ≠ x, y), the vector g = σ v_t − (1/d) v_t
-- is a joint eigenvector whose eigenvalues are those of v_t with c_x and c_y exchanged.  It lies in the
-- span of the seminormal vectors, so it is a combination of those with these eigenvalues.  If x and y
-- are neighbours, no standard tableau has these contents and g = 0.  Otherwise g = κ v_u.  If y is higher
-- than x then {t} ◁ {u}; at the tabloid {u} the vector v_t vanishes and σ v_t and v_u are 1, so κ = 1.  The
-- last case follows by applying σ to the third with t and u exchanged.
--
-- References: A. Okounkov, A. Vershik, A new approach to representation theory of symmetric groups,
-- Selecta Math. 2 (1996), 581-605, revised version https://arxiv.org/abs/math/0503040, Prop. 4.1 and
-- Prop. 6.1; G. E. Murphy, A new construction of Young's seminormal
-- representation of the symmetric groups, J. Algebra 69 (1981), 287-297 (not checked against the text).
-- `examples/python/seminormal_form_check.py` checks the formulas for all partitions of n ≤ 5.

module Arithmetic.YoungSeminormalForm where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as Fin
import Data.Fin.Permutation.Components as PC
import Data.Fin.Properties as FinP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
import Data.Integer.Tactic.RingSolver as ZRing
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (suc) renaming (_<_ to _<ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; 1/_; ≢-nonZero)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open import Relation.Nullary using (Dec; yes; no)

open import Arithmetic.ColumnReadOrder using (Shape; size; cell; module Tableaux)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.IntegerRational using (ι; +-homo; -‿homo; injective)
open import Arithmetic.JointEigenvectorProjection
  using (Linear; Spanned; spanned-+; spanned-*; linearCombination; project)
open import Arithmetic.JucysMurphyAdjacentTransposition using (adjacent-raise; adjacent-lower; adjacent-commute)
open import Arithmetic.PolytabloidContentTriangular using (tabloidOf; contentOf)
open import Arithmetic.RowDescent using (Partition; colLen-mono; cell-bound)
open import Arithmetic.SeminormalSpan using
  (monic-extensional; monic-support; monic-leading; seminormal-contents; StandardCT; seminormal;
   monic-transpose-spanned; monic-spanned)
open import Arithmetic.SeminormalVector using
  (rationalJucysMurphy; rationalJucysMurphy-cong; rationalJucysMurphy-+; rationalJucysMurphy-*;
   monic; Seminormal; seminormal-vector)
open import Arithmetic.StandardConsecutiveEntries using
  (exchange; row-adjacent; column-adjacent; contents-distinct; no-content-right; no-content-below)
open import Arithmetic.TableauBlocks using (cell-inj)
import Arithmetic.TableauPosBridge as TPB
open import Arithmetic.TabloidDominance using (Tabloid; _◁_; ◁-cong; ◁-trans; ◁-irrefl)
open import Arithmetic.TabloidDominanceGeneral using (module Swap)

private
  -- the three eigenvalue computations
  at-x : ∀ Z V a b ρ → Z ℚ.+ ℚ.- ρ ℚ.* (a ℚ.* V) ≡
    ((V ℚ.+ Z) ℚ.+ ℚ.- ρ ℚ.* (b ℚ.* V)) ℚ.+ ((b ℚ.+ ℚ.- a) ℚ.* ρ ℚ.+ ℚ.- 1ℚ) ℚ.* V
  at-x = solve-∀

  at-y : ∀ S V a b ρ → (V ℚ.+ a ℚ.* S) ℚ.+ ℚ.- ρ ℚ.* (b ℚ.* V) ≡
    a ℚ.* (S ℚ.+ ℚ.- ρ ℚ.* V) ℚ.+ ℚ.- ((b ℚ.+ ℚ.- a) ℚ.* ρ ℚ.+ ℚ.- 1ℚ) ℚ.* V
  at-y = solve-∀

  factor : ∀ S V a ρ → a ℚ.* S ℚ.+ ℚ.- ρ ℚ.* (a ℚ.* V) ≡ a ℚ.* (S ℚ.+ ℚ.- ρ ℚ.* V)
  factor = solve-∀

  drop-zero : ∀ A V → A ℚ.+ 0ℚ ℚ.* V ≡ A
  drop-zero = solve-∀

  recover : ∀ S V ρ → S ≡ ρ ℚ.* V ℚ.+ (S ℚ.+ ℚ.- ρ ℚ.* V)
  recover = solve-∀

  collect : ∀ q κ v → q ℚ.* v ℚ.+ κ ℚ.* v ≡ (q ℚ.+ κ) ℚ.* v
  collect = solve-∀

  invert : ∀ S V U ρ → U ≡ ℚ.- ρ ℚ.* (ℚ.- ρ ℚ.* U ℚ.+ V) ℚ.+ S →
    S ≡ ρ ℚ.* V ℚ.+ (1ℚ ℚ.+ ℚ.- (ρ ℚ.* ρ)) ℚ.* U
  invert S V U ρ h = trans (left S V U ρ) (trans (cong (λ z → ρ ℚ.* V ℚ.+ (z ℚ.+ ℚ.- (ρ ℚ.* ρ) ℚ.* U)) (sym h)) (right V U ρ))
    where
    left : ∀ S V U ρ → S ≡ ρ ℚ.* V ℚ.+ ((ℚ.- ρ ℚ.* (ℚ.- ρ ℚ.* U ℚ.+ V) ℚ.+ S) ℚ.+ ℚ.- (ρ ℚ.* ρ) ℚ.* U)
    left = solve-∀
    right : ∀ V U ρ → ρ ℚ.* V ℚ.+ (U ℚ.+ ℚ.- (ρ ℚ.* ρ) ℚ.* U) ≡ ρ ℚ.* V ℚ.+ (1ℚ ℚ.+ ℚ.- (ρ ℚ.* ρ)) ℚ.* U
    right = solve-∀

  right-distance : ∀ a b → (+ 1 ℤ.+ a ℤ.+ ℤ.- b) ℤ.+ ℤ.- (a ℤ.+ ℤ.- b) ≡ + 1
  right-distance = ZRing.solve-∀

  below-distance : ∀ a b → (a ℤ.+ ℤ.- (+ 1 ℤ.+ b)) ℤ.+ ℤ.- (a ℤ.+ ℤ.- b) ≡ ℤ.- + 1
  below-distance = ZRing.solve-∀

  opposite : ∀ a b → a ℤ.+ ℤ.- b ≡ ℤ.- (b ℤ.+ ℤ.- a)
  opposite = ZRing.solve-∀

  neg-neg : ∀ a b → ℚ.- a ℚ.* ℚ.- b ≡ a ℚ.* b
  neg-neg = solve-∀

module _ (cs : Shape) (P : Partition cs) where
  open Tableaux (cell cs)

  private
    n = size cs
    ℓ = colLen cs 0

    rowBound : ∀ i → proj₂ (cell cs i) <ℕ ℓ
    rowBound i = ℕP.<-≤-trans (cell-bound cs i) (colLen-mono cs P 0 (proj₁ (cell cs i)))

    X : Fin n → (Tabloid ℓ n → ℚ) → Tabloid ℓ n → ℚ
    X = rationalJucysMurphy

    c : CT → Fin n → ℤ
    c = contentOf cs P

  -- the cell of an entry
  cellOf : CT → Fin n → Fin n
  cellOf t = TPB.at (cell cs) rowBound (cell-inj cs) (proj₁ t)

  -- c_y(t) − c_x(t)
  axialDistance : CT → Fin n → Fin n → ℤ
  axialDistance t x y = contentOf cs P t y ℤ.+ ℤ.- contentOf cs P t x

  -- u is t with the entries x and y exchanged
  Exchanged : Fin n → Fin n → CT → CT → Set
  Exchanged x y t u = ∀ z → cellOf u z ≡ cellOf t (PC.transpose x y z)

  private
    tabloid-row : ∀ t z → toℕ (tabloidOf cs P t z) ≡ row (cellOf t z)
    tabloid-row t z = FinP.toℕ-fromℕ< (rowBound (cellOf t z))

    X-linear : ∀ m → Linear (X m)
    X-linear m = record
      { cong-≗ = rationalJucysMurphy-cong m ; add = rationalJucysMurphy-+ m ; mul = rationalJucysMurphy-* m }

  module _ {x y : Fin n} (xy : toℕ y ≡ suc (toℕ x)) where
    private
      T : Fin n → Fin n
      T = PC.transpose x y

      TT : ∀ z → T (T z) ≡ z
      TT = Swap.T-invol {n} {n} x y

      Tx : T x ≡ y
      Tx = PC.transpose[i,j,i]≡j x y

      Ty : T y ≡ x
      Ty = PC.transpose[i,j,j]≡i x y

      x<y : x Fin.< y
      x<y = subst (toℕ x <ℕ_) (sym xy) (ℕP.n<1+n (toℕ x))

      T-below : ∀ z → z Fin.< x → T z ≡ z
      T-below z lt = Swap.T-other {n} {n} x y (FinP.<⇒≢ lt) (FinP.<⇒≢ (FinP.<-trans lt x<y))

    exchanged-sym : ∀ {t u} → Exchanged x y t u → Exchanged x y u t
    exchanged-sym {t} ex z = trans (cong (cellOf t) (sym (TT z))) (sym (ex (T z)))

    -- d ≠ 0, so d has an inverse
    axial-inverse : ∀ t → Standard (proj₁ t) → ∃ λ ρ → ι (axialDistance t x y) ℚ.* ρ ≡ 1ℚ
    axial-inverse t st = 1/ ι d , QP.*-inverseʳ (ι d)
      where
      d : ℤ
      d = axialDistance t x y
      instance
        nonzero : ℚ.NonZero (ι d)
        nonzero = ≢-nonZero {ι d} (λ z → contents-distinct cs rowBound xy (proj₁ t) st
          (sym (ZP.i-j≡0⇒i≡j (c t y) (c t x) (injective z))))

    --------------------------------------------------------------------
    -- g = σ v_t − ρ v_t with ρ = 1/d

    private
      module Residual (t : CT) (st : Standard (proj₁ t)) (l : List (ℚ × CT)) (sem : Seminormal cs P t l)
                      (ρ : ℚ) (inverse : ι (axialDistance t x y) ℚ.* ρ ≡ 1ℚ) where

        v : Tabloid ℓ n → ℚ
        v = monic cs P t l

        g : Tabloid ℓ n → ℚ
        g r = v (r ∘ T) ℚ.+ ℚ.- ρ ℚ.* v r

        a b : ℚ
        a = ι (c t x)
        b = ι (c t y)

        difference : (b ℚ.+ ℚ.- a) ℚ.* ρ ℚ.+ ℚ.- 1ℚ ≡ 0ℚ
        difference = trans (cong (ℚ._+ ℚ.- 1ℚ) (trans
            (cong (ℚ._* ρ) (sym (trans (+-homo (c t y) (ℤ.- c t x)) (cong (b ℚ.+_) (-‿homo (c t x))))))
            inverse))
          (QP.+-inverseʳ 1ℚ)

        split : ∀ m r → X m g r ≡ X m (λ s → v (s ∘ T)) r ℚ.+ ℚ.- ρ ℚ.* (ι (c t m) ℚ.* v r)
        split m r = trans (rationalJucysMurphy-+ m (λ s → v (s ∘ T)) (λ s → ℚ.- ρ ℚ.* v s) r)
          (cong (X m (λ s → v (s ∘ T)) r ℚ.+_)
            (trans (rationalJucysMurphy-* m (ℚ.- ρ) v r) (cong (ℚ.- ρ ℚ.*_) (proj₂ sem m r))))

        v-ext : ∀ {r s : Tabloid ℓ n} → (∀ z → r z ≡ s z) → v r ≡ v s
        v-ext = monic-extensional cs P t l

        eigen-x : ∀ r → X x g r ≡ b ℚ.* g r
        eigen-x r = begin
          X x g r                                                   ≡⟨ split x r ⟩
          Z ℚ.+ ℚ.- ρ ℚ.* (a ℚ.* v r)                               ≡⟨ at-x Z (v r) a b ρ ⟩
          ((v r ℚ.+ Z) ℚ.+ ℚ.- ρ ℚ.* (b ℚ.* v r)) ℚ.+ ((b ℚ.+ ℚ.- a) ℚ.* ρ ℚ.+ ℚ.- 1ℚ) ℚ.* v r
            ≡⟨ cong₂ (λ p q → (p ℚ.+ ℚ.- ρ ℚ.* (b ℚ.* v r)) ℚ.+ q ℚ.* v r)
                 (trans (adjacent-lower xy v-ext r) (proj₂ sem y (r ∘ T))) difference ⟩
          (b ℚ.* v (r ∘ T) ℚ.+ ℚ.- ρ ℚ.* (b ℚ.* v r)) ℚ.+ 0ℚ ℚ.* v r ≡⟨ drop-zero _ (v r) ⟩
          b ℚ.* v (r ∘ T) ℚ.+ ℚ.- ρ ℚ.* (b ℚ.* v r)                 ≡⟨ factor (v (r ∘ T)) (v r) b ρ ⟩
          b ℚ.* g r                                                 ∎
          where
          open ≡-Reasoning
          Z = X x (λ s → v (s ∘ T)) r

        eigen-y : ∀ r → X y g r ≡ a ℚ.* g r
        eigen-y r = begin
          X y g r                                                   ≡⟨ split y r ⟩
          X y (λ s → v (s ∘ T)) r ℚ.+ ℚ.- ρ ℚ.* (b ℚ.* v r)
            ≡⟨ cong (ℚ._+ ℚ.- ρ ℚ.* (b ℚ.* v r))
                 (trans (adjacent-raise xy v-ext r) (cong (v r ℚ.+_) (proj₂ sem x (r ∘ T)))) ⟩
          (v r ℚ.+ a ℚ.* v (r ∘ T)) ℚ.+ ℚ.- ρ ℚ.* (b ℚ.* v r)       ≡⟨ at-y (v (r ∘ T)) (v r) a b ρ ⟩
          a ℚ.* g r ℚ.+ ℚ.- ((b ℚ.+ ℚ.- a) ℚ.* ρ ℚ.+ ℚ.- 1ℚ) ℚ.* v r
            ≡⟨ cong (λ q → a ℚ.* g r ℚ.+ ℚ.- q ℚ.* v r) difference ⟩
          a ℚ.* g r ℚ.+ 0ℚ ℚ.* v r                                  ≡⟨ drop-zero _ (v r) ⟩
          a ℚ.* g r                                                 ∎
          where open ≡-Reasoning

        eigen-other : ∀ m → m ≢ x → m ≢ y → ∀ r → X m g r ≡ ι (c t m) ℚ.* g r
        eigen-other m nx ny r = trans (split m r)
          (trans (cong (ℚ._+ ℚ.- ρ ℚ.* (ι (c t m) ℚ.* v r))
              (trans (adjacent-commute xy v-ext m nx ny r) (proj₂ sem m (r ∘ T))))
            (factor (v (r ∘ T)) (v r) (ι (c t m)) ρ))

        -- the eigenvalues of v_t with those of x and y exchanged
        eigen : ∀ m r → X m g r ≡ ι (c t (T m)) ℚ.* g r
        eigen m r = go (Swap.T-case {n} {n} x y m)
          where
          go : (m ≡ x × T m ≡ y) ⊎ (m ≡ y × T m ≡ x) ⊎ (m ≢ x × m ≢ y × T m ≡ m) →
            X m g r ≡ ι (c t (T m)) ℚ.* g r
          go (inj₁ (p , e)) = trans (cong (λ k → X k g r) p)
            (trans (eigen-x r) (cong (λ k → ι (c t k) ℚ.* g r) (sym e)))
          go (inj₂ (inj₁ (p , e))) = trans (cong (λ k → X k g r) p)
            (trans (eigen-y r) (cong (λ k → ι (c t k) ℚ.* g r) (sym e)))
          go (inj₂ (inj₂ (nx , ny , e))) = trans (eigen-other m nx ny r) (cong (λ k → ι (c t k) ℚ.* g r) (sym e))

        spanned : Spanned (seminormal cs P) g
        spanned = spanned-+ (seminormal cs P) (monic-transpose-spanned cs P x y (FinP.<⇒≢ x<y) t l)
          (spanned-* (seminormal cs P) (ℚ.- ρ) (monic-spanned cs P t st l sem))

        content : StandardCT cs P → Fin n → ℚ
        content k m = ι (c (proj₁ k) m)

        decide : ∀ k → (∀ m → content k m ≡ ι (c t (T m))) ⊎ ∃ λ m → content k m ≢ ι (c t (T m))
        decide k = go (FinP.all? equal?)
          where
          equal? : ∀ m → Dec (c (proj₁ k) m ≡ c t (T m))
          equal? m = c (proj₁ k) m ZP.≟ c t (T m)
          lift : (∃ λ m → c (proj₁ k) m ≢ c t (T m)) → ∃ λ m → content k m ≢ ι (c t (T m))
          lift (m , ne) = m , ne ∘ injective
          go : Dec (∀ m → c (proj₁ k) m ≡ c t (T m)) → _
          go (yes same) = inj₁ (cong ι ∘ same)
          go (no ¬same) = inj₂ (lift (FinP.¬∀⇒∃¬ n _ equal? ¬same))

        Matches : List (ℚ × StandardCT cs P) → Set
        Matches = All (λ p → ∀ m → content (proj₂ p) m ≡ ι (c t (T m)))

        projected : ∃ λ L → Matches L × ∀ r → g r ≡ linearCombination (seminormal cs P) L r
        projected = project X X-linear (seminormal cs P) content
          (λ (s , ss) → proj₂ (proj₂ (seminormal-vector cs P s ss)))
          (λ m → ι (c t (T m))) decide g eigen spanned

        -- if no standard tableau has the exchanged contents, g = 0
        vanishes : (∀ s → Standard (proj₁ s) → (∀ m → c s m ≡ c t (T m)) → ⊥) → ∀ r → g r ≡ 0ℚ
        vanishes none = conclude projected
          where
          conclude : (∃ λ L → Matches L × ∀ r → g r ≡ linearCombination (seminormal cs P) L r) → ∀ r → g r ≡ 0ℚ
          conclude ([]                , _        , e) r = e r
          conclude ((_ , (s , ss)) ∷ _ , same ∷ _ , e) r = ⊥-elim (none s ss (injective ∘ same))

        -- otherwise g is a multiple of v_u
        multiple : ∀ u → Standard (proj₁ u) → Exchanged x y t u → ∀ k → Seminormal cs P u k →
          ∃ λ κ → ∀ r → g r ≡ κ ℚ.* monic cs P u k r
        multiple u su ex k sem-u = conclude projected
          where
          contents : ∀ m → c u m ≡ c t (T m)
          contents m = cong (λ i → + col i ℤ.- + row i) (ex m)
          terms : ∀ L → Matches L →
            ∃ λ κ → ∀ r → linearCombination (seminormal cs P) L r ≡ κ ℚ.* monic cs P u k r
          terms []                  []            = 0ℚ , λ r → sym (QP.*-zeroˡ (monic cs P u k r))
          terms ((q , (s , ss)) ∷ L) (same ∷ rest) = add (terms L rest)
            where
            add : (∃ λ κ → ∀ r → linearCombination (seminormal cs P) L r ≡ κ ℚ.* monic cs P u k r) →
              ∃ λ κ → ∀ r → linearCombination (seminormal cs P) ((q , (s , ss)) ∷ L) r ≡ κ ℚ.* monic cs P u k r
            add (κ , e) = q ℚ.+ κ , λ r → trans
              (cong₂ ℚ._+_
                (cong (q ℚ.*_) (seminormal-contents cs P s u ss su
                  (λ m → trans (injective (same m)) (sym (contents m)))
                  (proj₁ (seminormal-vector cs P s ss)) k (proj₂ (seminormal-vector cs P s ss)) sem-u r))
                (e r))
              (collect q κ (monic cs P u k r))
          conclude : _ → ∃ λ κ → ∀ r → g r ≡ κ ℚ.* monic cs P u k r
          conclude (L , match , e) = proj₁ (terms L match) , λ r → trans (e r) (proj₂ (terms L match) r)

    --------------------------------------------------------------------
    -- x and y are neighbours

    private
      below-agree : ∀ s t → (∀ m → c s m ≡ c t (T m)) → ∀ z → z Fin.< x → c s z ≡ c t z
      below-agree s t same z lt = trans (same z) (cong (c t) (T-below z lt))

    same-row : ∀ t → Standard (proj₁ t) → row (cellOf t x) ≡ row (cellOf t y) →
      ∀ l → Seminormal cs P t l → ∀ r → monic cs P t l (r ∘ PC.transpose x y) ≡ monic cs P t l r
    same-row t st rows l sem r = trans (recover (v (r ∘ T)) (v r) 1ℚ)
      (trans (cong₂ ℚ._+_ (QP.*-identityˡ (v r)) (R.vanishes none r)) (QP.+-identityʳ (v r)))
      where
      v = monic cs P t l
      right : c t y ≡ + suc (col (cellOf t x)) ℤ.- + row (cellOf t x)
      right = cong₂ (λ p q → + p ℤ.- + q) (row-adjacent cs rowBound xy (proj₁ t) st P rows) (sym rows)
      distance : axialDistance t x y ≡ + 1
      distance = trans (cong (ℤ._+ ℤ.- c t x) right) (right-distance (+ col (cellOf t x)) (+ row (cellOf t x)))
      module R = Residual t st l sem 1ℚ (cong (λ d → ι d ℚ.* 1ℚ) distance)
      none : ∀ s → Standard (proj₁ s) → (∀ m → c s m ≡ c t (T m)) → ⊥
      none s ss same = no-content-right cs rowBound (proj₁ s) (proj₁ t) ss st x (below-agree s t same)
        (trans (same x) (trans (cong (c t) Tx) right))

    same-column : ∀ t → Standard (proj₁ t) → col (cellOf t x) ≡ col (cellOf t y) →
      ∀ l → Seminormal cs P t l → ∀ r → monic cs P t l (r ∘ PC.transpose x y) ≡ ℚ.- monic cs P t l r
    same-column t st cols l sem r = trans (recover (v (r ∘ T)) (v r) (ℚ.- 1ℚ))
      (trans (cong₂ ℚ._+_ (minus (v r)) (R.vanishes none r)) (QP.+-identityʳ (ℚ.- v r)))
      where
      v = monic cs P t l
      minus : ∀ z → ℚ.- 1ℚ ℚ.* z ≡ ℚ.- z
      minus = solve-∀
      lower : c t y ≡ + col (cellOf t x) ℤ.- + suc (row (cellOf t x))
      lower = cong₂ (λ p q → + p ℤ.- + q) (sym cols) (column-adjacent cs rowBound xy (proj₁ t) st cols)
      distance : axialDistance t x y ≡ ℤ.- + 1
      distance = trans (cong (ℤ._+ ℤ.- c t x) lower) (below-distance (+ col (cellOf t x)) (+ row (cellOf t x)))
      module R = Residual t st l sem (ℚ.- 1ℚ) (cong (λ d → ι d ℚ.* ℚ.- 1ℚ) distance)
      none : ∀ s → Standard (proj₁ s) → (∀ m → c s m ≡ c t (T m)) → ⊥
      none s ss same = no-content-below cs rowBound (proj₁ s) (proj₁ t) ss st x (below-agree s t same)
        (trans (same x) (trans (cong (c t) Tx) lower))

    --------------------------------------------------------------------
    -- x and y are in different rows and columns

    raise-action : ∀ t u → Standard (proj₁ t) → Standard (proj₁ u) → Exchanged x y t u →
      row (cellOf t y) <ℕ row (cellOf t x) →
      ∀ l k → Seminormal cs P t l → Seminormal cs P u k → ∀ ρ → ι (axialDistance t x y) ℚ.* ρ ≡ 1ℚ →
      ∀ r → monic cs P t l (r ∘ PC.transpose x y) ≡ ρ ℚ.* monic cs P t l r ℚ.+ monic cs P u k r
    raise-action t u st su ex higher l k sem-t sem-u ρ inverse = finish (R.multiple u su ex k sem-u)
      where
      module R = Residual t st l sem-t ρ inverse
      v w : Tabloid ℓ n → ℚ
      v = monic cs P t l
      w = monic cs P u k
      [t] [u] : Tabloid ℓ n
      [t] = tabloidOf cs P t
      [u] = tabloidOf cs P u

      tabloid-u : ∀ z → [u] z ≡ [t] (T z)
      tabloid-u z = cong proj₁ (TPB.pos-cong (cell cs) rowBound (cell-inj cs) (proj₁ u) (proj₁ t) (ex z))

      t◁u : [t] ◁ [u]
      t◁u = ◁-cong (λ _ → refl) (λ z → sym (tabloid-u z)) (Swap.swap-◁ {ℓ = ℓ} x y [t] x<y
        (subst₂ _<ℕ_ (sym (tabloid-row t y)) (sym (tabloid-row t x)) higher))

      v-at-u : v [u] ≡ 0ℚ
      v-at-u = monic-support cs P t l (proj₁ sem-t) [u]
        (λ e → ◁-irrefl (◁-cong (λ _ → refl) e t◁u)) (λ lt → ◁-irrefl (◁-trans t◁u lt))

      σv-at-u : v ([u] ∘ T) ≡ 1ℚ
      σv-at-u = trans (monic-extensional cs P t l (λ z → trans (tabloid-u (T z)) (cong [t] (TT z))))
        (monic-leading cs P t l (proj₁ sem-t))

      finish : (∃ λ κ → ∀ r → R.g r ≡ κ ℚ.* w r) → ∀ r → v (r ∘ T) ≡ ρ ℚ.* v r ℚ.+ w r
      finish (κ , e) r = trans (recover (v (r ∘ T)) (v r) ρ)
        (cong (ρ ℚ.* v r ℚ.+_) (trans (e r) (trans (cong (ℚ._* w r) κ≡1) (QP.*-identityˡ (w r)))))
        where
        κ≡1 : κ ≡ 1ℚ
        κ≡1 = begin
          κ                                  ≡⟨ QP.*-identityʳ κ ⟨
          κ ℚ.* 1ℚ                           ≡⟨ cong (κ ℚ.*_) (monic-leading cs P u k (proj₁ sem-u)) ⟨
          κ ℚ.* w [u]                        ≡⟨ e [u] ⟨
          v ([u] ∘ T) ℚ.+ ℚ.- ρ ℚ.* v [u]    ≡⟨ cong₂ (λ p q → p ℚ.+ ℚ.- ρ ℚ.* q) σv-at-u v-at-u ⟩
          1ℚ ℚ.+ ℚ.- ρ ℚ.* 0ℚ                ≡⟨ cong (1ℚ ℚ.+_) (QP.*-zeroʳ (ℚ.- ρ)) ⟩
          1ℚ ℚ.+ 0ℚ                          ≡⟨ QP.+-identityʳ 1ℚ ⟩
          1ℚ                                 ∎
          where open ≡-Reasoning

    lower-action : ∀ t u → Standard (proj₁ t) → Standard (proj₁ u) → Exchanged x y t u →
      row (cellOf t x) <ℕ row (cellOf t y) →
      ∀ l k → Seminormal cs P t l → Seminormal cs P u k → ∀ ρ → ι (axialDistance t x y) ℚ.* ρ ≡ 1ℚ →
      ∀ r → monic cs P t l (r ∘ PC.transpose x y) ≡
        ρ ℚ.* monic cs P t l r ℚ.+ (1ℚ ℚ.+ ℚ.- (ρ ℚ.* ρ)) ℚ.* monic cs P u k r
    lower-action t u st su ex lower l k sem-t sem-u ρ inverse r = invert (v (r ∘ T)) (v r) (w r) ρ (begin
      w r                                                    ≡⟨ monic-extensional cs P u k (λ z → cong r (sym (TT z))) ⟩
      w (r ∘ T ∘ T)                                          ≡⟨ raised (r ∘ T) ⟩
      ℚ.- ρ ℚ.* w (r ∘ T) ℚ.+ v (r ∘ T)                      ≡⟨ cong (λ z → ℚ.- ρ ℚ.* z ℚ.+ v (r ∘ T)) (raised r) ⟩
      ℚ.- ρ ℚ.* (ℚ.- ρ ℚ.* w r ℚ.+ v r) ℚ.+ v (r ∘ T)        ∎)
      where
      open ≡-Reasoning
      v w : Tabloid ℓ n → ℚ
      v = monic cs P t l
      w = monic cs P u k

      content-u : ∀ z → c u z ≡ c t (T z)
      content-u z = cong (λ i → + col i ℤ.- + row i) (ex z)

      opposite-distance : axialDistance u x y ≡ ℤ.- axialDistance t x y
      opposite-distance = trans
        (cong₂ (λ p q → p ℤ.+ ℤ.- q) (trans (content-u y) (cong (c t) Ty)) (trans (content-u x) (cong (c t) Tx)))
        (opposite (c t x) (c t y))

      raised : ∀ r → w (r ∘ T) ≡ ℚ.- ρ ℚ.* w r ℚ.+ v r
      raised = raise-action u t su st (exchanged-sym {t} {u} ex)
        (subst₂ _<ℕ_ (cong row (sym (trans (ex y) (cong (cellOf t) Ty))))
          (cong row (sym (trans (ex x) (cong (cellOf t) Tx)))) lower)
        k l sem-u sem-t (ℚ.- ρ)
        (trans (cong (λ d → ι d ℚ.* ℚ.- ρ) opposite-distance)
          (trans (cong (ℚ._* ℚ.- ρ) (-‿homo (axialDistance t x y)))
            (trans (neg-neg (ι (axialDistance t x y)) ρ) inverse)))

    --------------------------------------------------------------------
    -- All cases

    -- the action of (x y) on v = v_t, with ρ = 1/d
    data Action (t : CT) (v : Tabloid ℓ n → ℚ) (ρ : ℚ) : Set where
      row-neighbours : row (cellOf t x) ≡ row (cellOf t y) →
        (∀ r → v (r ∘ PC.transpose x y) ≡ v r) → Action t v ρ
      column-neighbours : col (cellOf t x) ≡ col (cellOf t y) →
        (∀ r → v (r ∘ PC.transpose x y) ≡ ℚ.- v r) → Action t v ρ
      raise : row (cellOf t y) <ℕ row (cellOf t x) → ∀ u → Standard (proj₁ u) → Exchanged x y t u →
        (∀ k → Seminormal cs P u k → ∀ r →
          v (r ∘ PC.transpose x y) ≡ ρ ℚ.* v r ℚ.+ monic cs P u k r) → Action t v ρ
      lower : row (cellOf t x) <ℕ row (cellOf t y) → ∀ u → Standard (proj₁ u) → Exchanged x y t u →
        (∀ k → Seminormal cs P u k → ∀ r →
          v (r ∘ PC.transpose x y) ≡ ρ ℚ.* v r ℚ.+ (1ℚ ℚ.+ ℚ.- (ρ ℚ.* ρ)) ℚ.* monic cs P u k r) → Action t v ρ

    seminormal-form : ∀ t → Standard (proj₁ t) → ∀ l → Seminormal cs P t l →
      ∀ ρ → ι (axialDistance t x y) ℚ.* ρ ≡ 1ℚ → Action t (monic cs P t l) ρ
    seminormal-form t st l sem ρ inverse =
      go (ℕP.<-cmp (row (cellOf t x)) (row (cellOf t y))) (col (cellOf t x) ℕP.≟ col (cellOf t y))
      where
      go : Tri (row (cellOf t x) <ℕ row (cellOf t y)) (row (cellOf t x) ≡ row (cellOf t y))
             (row (cellOf t y) <ℕ row (cellOf t x)) →
           Dec (col (cellOf t x) ≡ col (cellOf t y)) → Action t (monic cs P t l) ρ
      go (tri≈ _ e _)   _       = row-neighbours e (same-row t st e l sem)
      go (tri< _ _ _)   (yes e) = column-neighbours e (same-column t st e l sem)
      go (tri> _ _ _)   (yes e) = column-neighbours e (same-column t st e l sem)
      go (tri< lt ne _) (no nc) = build (exchange cs rowBound xy (proj₁ t) st ne nc)
        where
        build : _ → Action t (monic cs P t l) ρ
        build (w , sw , ex) = lower lt (w , proj₁ sw) sw ex
          (λ k sem-u → lower-action t (w , proj₁ sw) st sw ex lt l k sem sem-u ρ inverse)
      go (tri> _ ne gt) (no nc) = build (exchange cs rowBound xy (proj₁ t) st ne nc)
        where
        build : _ → Action t (monic cs P t l) ρ
        build (w , sw , ex) = raise gt (w , proj₁ sw) sw ex
          (λ k sem-u → raise-action t (w , proj₁ sw) st sw ex gt l k sem sem-u ρ inverse)
