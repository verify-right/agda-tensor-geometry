{-# OPTIONS --safe --without-K #-}

-- Common eigenvectors of commuting triangular operators over ℤ.
--
-- Let X_1, …, X_n be commuting linear operators on a ℤ-module, and e_t a family of vectors indexed
-- by a set with a well-founded transitive relation ◁.  Assume for every standard t
--     X_m e_t = c_m(t) e_t + a combination of e_s with s standard and s ◁ t,
-- and that standard s ◁ t differ in some eigenvalue: c_m(s) ≠ c_m(t) for some m.  Then
--   * `eigenvector`: there are an integer N ≠ 0 and a combination w of e_s, s standard, s ◁ t,
--     such that v = N e_t + w satisfies X_m v = c_m(t) v for every m;
--   * `eigenvector-unique`: if a combination u of such e_s satisfies X_m u = c_m(t) u for every m,
--     then N u = 0 for some integer N ≠ 0.
-- Over a field, v / N is the common eigenvector with coefficient 1 at e_t.
--
-- Proof.  A list L of pairs (m, x) stands for the product of the commuting operators X_m − x
-- (`apply`).  Fix t and use only pairs with x ≠ c_m(t).  By induction on s ◁ t some L annihilates
-- e_s: choose m with c_m(s) ≠ c_m(t); then (X_m − c_m(s)) e_s is a combination of lower e_u, which
-- are annihilated by induction (`kill`).  Let L annihilate (X_m − c_m(t)) e_t for every m, and put
-- v = L e_t.  Then (X_m − c_m(t)) v = L (X_m − c_m(t)) e_t = 0, and the coefficient of v at e_t is
-- N = Π (c_m(t) − x) ≠ 0.  On a common eigenvector u with eigenvalues c_m(t), L acts as N.
--
-- Reference: G. E. Murphy, A new construction of Young's seminormal representation of the
-- symmetric groups, J. Algebra 69 (1981), 287-297, where the products run over all contents.

module Arithmetic.TriangularEigenvector where

import Level
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -_)
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)
open import Function.Base using (_∘_)
open import Induction.WellFounded using (WellFounded; Acc; acc)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; _≢_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import Arithmetic.StraighteningSetoid using (ZModuleₛ; ⟦_⟧; scale; ⟦++⟧; ⟦scale⟧)

module _ {a b} (M : ZModuleₛ a b) (let open ZModuleₛ M)
  (⊕-comm : ∀ x y → (x ⊕ y) ≈ (y ⊕ x))
  (∙-distribʳ : ∀ c d x → ((c ℤ.+ d) ∙ x) ≈ ((c ∙ x) ⊕ (d ∙ x)))
  (∙-zeroˡ : ∀ x → ((+ 0) ∙ x) ≈ 0v)
  where

  open SetoidReasoning setoid

  record Linear (f : V → V) : Set (a Level.⊔ b) where
    field
      cong-≈ : ∀ {x y} → x ≈ y → f x ≈ f y
      add    : ∀ x y → f (x ⊕ y) ≈ (f x ⊕ f y)
      mul    : ∀ c x → f (c ∙ x) ≈ (c ∙ f x)

    zero-≈ : f 0v ≈ 0v
    zero-≈ = trans (cong-≈ (sym (∙-zeroˡ 0v))) (trans (mul (+ 0) 0v) (∙-zeroˡ (f 0v)))

  open Linear

  private
    interchange : ∀ w x y z → ((w ⊕ x) ⊕ (y ⊕ z)) ≈ ((w ⊕ y) ⊕ (x ⊕ z))
    interchange w x y z = begin
      (w ⊕ x) ⊕ (y ⊕ z)   ≈⟨ ⊕-assoc w x (y ⊕ z) ⟩
      w ⊕ (x ⊕ (y ⊕ z))   ≈⟨ ⊕-cong refl (sym (⊕-assoc x y z)) ⟩
      w ⊕ ((x ⊕ y) ⊕ z)   ≈⟨ ⊕-cong refl (⊕-cong (⊕-comm x y) refl) ⟩
      w ⊕ ((y ⊕ x) ⊕ z)   ≈⟨ ⊕-cong refl (⊕-assoc y x z) ⟩
      w ⊕ (y ⊕ (x ⊕ z))   ≈⟨ sym (⊕-assoc w y (x ⊕ z)) ⟩
      (w ⊕ y) ⊕ (x ⊕ z)   ∎

    ∙-swap : ∀ c d x → (c ∙ (d ∙ x)) ≈ (d ∙ (c ∙ x))
    ∙-swap c d x = trans (sym (∙-mul c d x))
      (trans (reflexive (≡.cong (_∙ x) (ZP.*-comm c d))) (∙-mul d c x))

    0⊕0 : ∀ {x y} → x ≈ 0v → y ≈ 0v → (x ⊕ y) ≈ 0v
    0⊕0 p q = trans (⊕-cong p q) (⊕-idˡ 0v)

    -- x − c y = 0 gives x = c y
    move : ∀ c x y → (x ⊕ ((- c) ∙ y)) ≈ 0v → x ≈ (c ∙ y)
    move c x y h = begin
      x                              ≈⟨ sym (⊕-idʳ x) ⟩
      x ⊕ 0v                         ≈⟨ ⊕-cong refl (sym (∙-zeroˡ y)) ⟩
      x ⊕ ((+ 0) ∙ y)                ≈⟨ ⊕-cong refl (reflexive (≡.cong (_∙ y) (≡.sym (ZP.+-inverseˡ c)))) ⟩
      x ⊕ (((- c) ℤ.+ c) ∙ y)        ≈⟨ ⊕-cong refl (∙-distribʳ (- c) c y) ⟩
      x ⊕ (((- c) ∙ y) ⊕ (c ∙ y))    ≈⟨ sym (⊕-assoc x ((- c) ∙ y) (c ∙ y)) ⟩
      (x ⊕ ((- c) ∙ y)) ⊕ (c ∙ y)    ≈⟨ ⊕-cong h refl ⟩
      0v ⊕ (c ∙ y)                   ≈⟨ ⊕-idˡ (c ∙ y) ⟩
      c ∙ y                          ∎

  ----------------------------------------------------------------------
  -- Products of shifted operators

  module _ {n : ℕ} (X : Fin n → V → V) (X-linear : ∀ m → Linear (X m))
           (X-commute : ∀ i m x → X i (X m x) ≈ X m (X i x)) where

    -- (X_m − x) v
    factor : Fin n × ℤ → V → V
    factor (m , x) v = X m v ⊕ ((- x) ∙ v)

    -- the product of the operators X_m − x
    apply : List (Fin n × ℤ) → V → V
    apply []      v = v
    apply (p ∷ L) v = factor p (apply L v)

    private
      factor-linear : ∀ p → Linear (factor p)
      factor-linear (m , x) = record
        { cong-≈ = λ e → ⊕-cong (cong-≈ (X-linear m) e) (∙-cong (- x) e)
        ; add    = λ u v → trans (⊕-cong (add (X-linear m) u v) (∙-dist (- x) u v))
            (interchange (X m u) (X m v) ((- x) ∙ u) ((- x) ∙ v))
        ; mul    = λ c v → trans (⊕-cong (mul (X-linear m) c v) (∙-swap (- x) c v))
            (sym (∙-dist c (X m v) ((- x) ∙ v))) }

      apply-linear : ∀ L → Linear (apply L)
      apply-linear []      = record { cong-≈ = λ e → e ; add = λ _ _ → refl ; mul = λ _ _ → refl }
      apply-linear (p ∷ L) = record
        { cong-≈ = cong-≈ F ∘ cong-≈ A
        ; add    = λ u v → trans (cong-≈ F (add A u v)) (add F (apply L u) (apply L v))
        ; mul    = λ c v → trans (cong-≈ F (mul A c v)) (mul F c (apply L v)) }
        where
        F = factor-linear p
        A = apply-linear L

      -- a linear map that commutes with every X_m commutes with every product
      module _ (B : V → V) (B-linear : Linear B) (comm : ∀ m v → X m (B v) ≈ B (X m v)) where
        factor-commute : ∀ p v → factor p (B v) ≈ B (factor p v)
        factor-commute (m , x) v = trans (⊕-cong (comm m v) (sym (mul B-linear (- x) v)))
          (sym (add B-linear (X m v) ((- x) ∙ v)))

        apply-commute : ∀ L v → apply L (B v) ≈ B (apply L v)
        apply-commute []      v = refl
        apply-commute (p ∷ L) v = trans (cong-≈ (factor-linear p) (apply-commute L v)) (factor-commute p (apply L v))

      X-factor : ∀ p m v → X m (factor p v) ≈ factor p (X m v)
      X-factor p m v = sym (factor-commute (X m) (X-linear m) (λ i → X-commute i m) p v)

      X-apply : ∀ L m v → X m (apply L v) ≈ apply L (X m v)
      X-apply L m v = sym (apply-commute (X m) (X-linear m) (λ i → X-commute i m) L v)

      apply-++ : ∀ L K v → apply (L ++ K) v ≡ apply L (apply K v)
      apply-++ []      K v = ≡.refl
      apply-++ (p ∷ L) K v = ≡.cong (factor p) (apply-++ L K v)

      -- a product annihilates what either part annihilates
      kill-right : ∀ L K {v} → apply K v ≈ 0v → apply (L ++ K) v ≈ 0v
      kill-right L K {v} h = trans (reflexive (apply-++ L K v))
        (trans (cong-≈ (apply-linear L) h) (zero-≈ (apply-linear L)))

      kill-left : ∀ L K {v} → apply L v ≈ 0v → apply (L ++ K) v ≈ 0v
      kill-left L K {v} h = trans (reflexive (apply-++ L K v))
        (trans (apply-commute (apply K) (apply-linear K) (X-apply K) L v)
          (trans (cong-≈ (apply-linear K) h) (zero-≈ (apply-linear K))))

    --------------------------------------------------------------------
    -- A triangular family

    module _ {T : Set} (e : T → V) (Std : T → Set) (_◁_ : T → T → Set)
      (◁-wf : WellFounded _◁_) (◁-trans : ∀ {r s t} → r ◁ s → s ◁ t → r ◁ t)
      (c : T → Fin n → ℤ) where

      -- the terms are standard and lie below t
      Lower : T → List (ℤ × T) → Set
      Lower t l = All (λ p → Std (proj₂ p)) l × All (λ p → proj₂ p ◁ t) l

      module _
        (triangular : ∀ t → Std t → ∀ m → ∃ λ l → Lower t l × X m (e t) ≈ ((c t m ∙ e t) ⊕ ⟦_⟧ M e l))
        (separates : ∀ s t → Std s → Std t → s ◁ t → ∃ λ m → c s m ≢ c t m) where

        private
          sum : List (ℤ × T) → V
          sum = ⟦_⟧ M e

          -- (X_m − x) e_t = (c_m(t) − x) e_t + lower terms
          factor-e : ∀ t (st : Std t) m x →
            factor (m , x) (e t) ≈ (((c t m ℤ.- x) ∙ e t) ⊕ sum (proj₁ (triangular t st m)))
          factor-e t st m x = begin
            X m (e t) ⊕ ((- x) ∙ e t)                  ≈⟨ ⊕-cong (proj₂ (proj₂ (triangular t st m))) refl ⟩
            ((c t m ∙ e t) ⊕ w) ⊕ ((- x) ∙ e t)        ≈⟨ ⊕-assoc (c t m ∙ e t) w ((- x) ∙ e t) ⟩
            (c t m ∙ e t) ⊕ (w ⊕ ((- x) ∙ e t))        ≈⟨ ⊕-cong refl (⊕-comm w ((- x) ∙ e t)) ⟩
            (c t m ∙ e t) ⊕ (((- x) ∙ e t) ⊕ w)        ≈⟨ sym (⊕-assoc (c t m ∙ e t) ((- x) ∙ e t) w) ⟩
            ((c t m ∙ e t) ⊕ ((- x) ∙ e t)) ⊕ w        ≈⟨ ⊕-cong (sym (∙-distribʳ (c t m) (- x) (e t))) refl ⟩
            ((c t m ℤ.- x) ∙ e t) ⊕ w                  ∎
            where w = sum (proj₁ (triangular t st m))

          -- (X_m − c_m(t)) e_t is a combination of lower terms
          factor-eigen : ∀ t (st : Std t) m → factor (m , c t m) (e t) ≈ sum (proj₁ (triangular t st m))
          factor-eigen t st m = trans (factor-e t st m (c t m))
            (trans (⊕-cong (trans (reflexive (≡.cong (_∙ e t) (ZP.+-inverseʳ (c t m)))) (∙-zeroˡ (e t))) refl) (⊕-idˡ _))

          ------------------------------------------------------------
          -- Annihilating the lower terms

          -- x is not the eigenvalue of X_m at t
          Avoids : T → Fin n × ℤ → Set
          Avoids t (m , x) = c t m ≢ x

          Killer : T → V → Set b
          Killer t v = ∃ λ L → All (Avoids t) L × apply L v ≈ 0v

          kill-⊕ : ∀ t {u v} k → Killer t u → Killer t v → Killer t ((k ∙ u) ⊕ v)
          kill-⊕ t {u} {v} k (L , aL , hL) (K , aK , hK) = L ++ K , AllP.++⁺ aL aK ,
            trans (add A (k ∙ u) v) (0⊕0
              (trans (mul A k u) (trans (∙-cong k (kill-left L K hL)) (∙-zero k)))
              (kill-right L K hK))
            where A = apply-linear (L ++ K)

          kill-0 : ∀ t → Killer t 0v
          kill-0 t = [] , [] , refl

          module _ (t : T) (st : Std t) where
            mutual
              kill : ∀ s → Acc _◁_ s → Std s → s ◁ t → Killer t (e s)
              kill s (acc rs) ss s◁t = extend (separates s t ss st s◁t)
                where
                extend : (∃ λ m → c s m ≢ c t m) → Killer t (e s)
                extend (m , ne) = finish (kill-sum s rs s◁t (proj₁ (triangular s ss m)) (proj₁ low) (proj₂ low))
                  where
                  low = proj₁ (proj₂ (triangular s ss m))
                  finish : Killer t (sum (proj₁ (triangular s ss m))) → Killer t (e s)
                  finish (L , aL , hL) = L ++ (m , c s m) ∷ [] , AllP.++⁺ aL ((ne ∘ ≡.sym) ∷ []) ,
                    trans (reflexive (apply-++ L ((m , c s m) ∷ []) (e s)))
                      (trans (cong-≈ (apply-linear L) (factor-eigen s ss m)) hL)

              kill-sum : ∀ s → (∀ {u} → u ◁ s → Acc _◁_ u) → s ◁ t → ∀ l →
                All (λ p → Std (proj₂ p)) l → All (λ p → proj₂ p ◁ s) l → Killer t (sum l)
              kill-sum s rs s◁t []            []         []         = kill-0 t
              kill-sum s rs s◁t ((k , u) ∷ l) (su ∷ sts) (u◁s ∷ lts) =
                kill-⊕ t k (kill u (rs u◁s) su (◁-trans u◁s s◁t)) (kill-sum s rs s◁t l sts lts)

            kill-lower : ∀ l → Lower t l → Killer t (sum l)
            kill-lower []            ([] , [])             = kill-0 t
            kill-lower ((k , u) ∷ l) (su ∷ sts , lt ∷ lts) =
              kill-⊕ t k (kill u (◁-wf u) su lt) (kill-lower l (sts , lts))

            -- one product for finitely many vectors
            kill-all : ∀ {k} (u : Fin k → V) → (∀ i → Killer t (u i)) →
              ∃ λ L → All (Avoids t) L × (∀ i → apply L (u i) ≈ 0v)
            kill-all {ℕ.zero}  u h = [] , [] , λ ()
            kill-all {ℕ.suc _} u h = join (h zero) (kill-all (u ∘ suc) (h ∘ suc))
              where
              join : Killer t (u zero) → (∃ λ L → All (Avoids t) L × (∀ i → apply L (u (suc i)) ≈ 0v)) →
                ∃ λ L → All (Avoids t) L × (∀ i → apply L (u i) ≈ 0v)
              join (L , aL , hL) (K , aK , hK) = L ++ K , AllP.++⁺ aL aK ,
                λ { zero → kill-left L K hL ; (suc i) → kill-right L K (hK i) }

          ------------------------------------------------------------
          -- The span of the lower terms

          Below : T → V → Set b
          Below t v = ∃ λ l → Lower t l × v ≈ sum l

          below-⊕ : ∀ t {u v} k → Below t u → Below t v → Below t ((k ∙ u) ⊕ v)
          below-⊕ t k (l , (sl , bl) , p) (l′ , (sl′ , bl′) , q) =
            scale M e k l ++ l′ , (AllP.++⁺ (AllP.map⁺ sl) sl′ , AllP.++⁺ (AllP.map⁺ bl) bl′) ,
            trans (⊕-cong (trans (∙-cong k p) (sym (⟦scale⟧ M e k l))) q) (sym (⟦++⟧ M e (scale M e k l) l′))

          below-≈ : ∀ t {u v} → u ≈ v → Below t v → Below t u
          below-≈ t p (l , low , q) = l , low , trans p q

          below-0 : ∀ t → Below t 0v
          below-0 t = [] , ([] , []) , refl

          below-e : ∀ t s → Std s → s ◁ t → ∀ k {v} → Below t v → Below t ((k ∙ e s) ⊕ v)
          below-e t s ss lt k (l , (sl , bl) , p) = (k , s) ∷ l , (ss ∷ sl , lt ∷ bl) , ⊕-cong refl p

          below-factor-sum : ∀ t p l → Lower t l → Below t (factor p (sum l))
          below-factor-sum t p []            _ = below-≈ t (zero-≈ (factor-linear p)) (below-0 t)
          below-factor-sum t p@(m , x) ((k , s) ∷ l) (ss ∷ sl , lt ∷ bl) =
            below-≈ t (trans (add F (k ∙ e s) (sum l)) (⊕-cong (mul F k (e s)) refl))
              (below-⊕ t k
                (below-≈ t (factor-e s ss m x)
                  (below-e t s ss lt (c s m ℤ.- x)
                    (proj₁ tri , (proj₁ (proj₁ (proj₂ tri)) , All.map (λ u◁s → ◁-trans u◁s lt) (proj₂ (proj₁ (proj₂ tri)))) , refl)))
                (below-factor-sum t p l (sl , bl)))
            where
            F = factor-linear p
            tri = triangular s ss m

          nonzero-* : ∀ i j → i ≢ + 0 → j ≢ + 0 → i ℤ.* j ≢ + 0
          nonzero-* i j ni nj h = [ ni , nj ]′ (ZP.i*j≡0⇒i≡0∨j≡0 i h)

          avoid-nonzero : ∀ x y → x ≢ y → x ℤ.- y ≢ + 0
          avoid-nonzero x y ne h = ne (ZP.i-j≡0⇒i≡j x y h)

          -- L e_t = N e_t + lower terms, N ≠ 0
          Leading : T → V → Set b
          Leading t v = ∃ λ N → N ≢ + 0 × ∃ λ l → Lower t l × v ≈ ((N ∙ e t) ⊕ sum l)

          leading : ∀ t → Std t → ∀ L → All (Avoids t) L → Leading t (apply L (e t))
          leading t st [] [] = + 1 , (λ ()) , [] , ([] , []) ,
            sym (trans (⊕-idʳ ((+ 1) ∙ e t)) (∙-one (e t)))
          leading t st (p@(m , x) ∷ L) (ne ∷ ns) = step (leading t st L ns)
            where
            F = factor-linear p
            tri = triangular t st m
            w = sum (proj₁ tri)
            step : Leading t (apply L (e t)) → Leading t (factor p (apply L (e t)))
            step (N , nz , l , low , eq) = finish
                (below-⊕ t N (proj₁ tri , proj₁ (proj₂ tri) , refl) (below-factor-sum t p l low))
              where
              d = c t m ℤ.- x
              expand : factor p (apply L (e t)) ≈ (((N ℤ.* d) ∙ e t) ⊕ ((N ∙ w) ⊕ factor p (sum l)))
              expand = begin
                factor p (apply L (e t))                              ≈⟨ cong-≈ F eq ⟩
                factor p ((N ∙ e t) ⊕ sum l)                          ≈⟨ add F (N ∙ e t) (sum l) ⟩
                factor p (N ∙ e t) ⊕ factor p (sum l)                 ≈⟨ ⊕-cong (mul F N (e t)) refl ⟩
                (N ∙ factor p (e t)) ⊕ factor p (sum l)               ≈⟨ ⊕-cong (∙-cong N (factor-e t st m x)) refl ⟩
                (N ∙ ((d ∙ e t) ⊕ w)) ⊕ factor p (sum l)              ≈⟨ ⊕-cong (∙-dist N (d ∙ e t) w) refl ⟩
                ((N ∙ (d ∙ e t)) ⊕ (N ∙ w)) ⊕ factor p (sum l)        ≈⟨ ⊕-assoc (N ∙ (d ∙ e t)) (N ∙ w) (factor p (sum l)) ⟩
                (N ∙ (d ∙ e t)) ⊕ ((N ∙ w) ⊕ factor p (sum l))        ≈⟨ ⊕-cong (sym (∙-mul N d (e t))) refl ⟩
                ((N ℤ.* d) ∙ e t) ⊕ ((N ∙ w) ⊕ factor p (sum l))      ∎
              finish : Below t ((N ∙ w) ⊕ factor p (sum l)) → Leading t (factor p (apply L (e t)))
              finish (l′ , low′ , eq′) = N ℤ.* d , nonzero-* N d nz (avoid-nonzero (c t m) x ne) ,
                l′ , low′ , trans expand (⊕-cong refl eq′)

        --------------------------------------------------------------
        -- Existence

        eigenvector : ∀ t → Std t → ∃ λ N → N ≢ + 0 × ∃ λ l → Lower t l ×
          (∀ m → X m ((N ∙ e t) ⊕ ⟦_⟧ M e l) ≈ (c t m ∙ ((N ∙ e t) ⊕ ⟦_⟧ M e l)))
        eigenvector t st = build (kill-all t st (λ m → sum (proj₁ (triangular t st m)))
            (λ m → kill-lower t st (proj₁ (triangular t st m)) (proj₁ (proj₂ (triangular t st m)))))
          where
          build : (∃ λ L → All (Avoids t) L × (∀ m → apply L (sum (proj₁ (triangular t st m))) ≈ 0v)) → _
          build (L , aL , hL) = finish (leading t st L aL)
            where
            vanish : ∀ m → factor (m , c t m) (apply L (e t)) ≈ 0v
            vanish m = trans
              (sym (apply-commute (factor (m , c t m)) (factor-linear (m , c t m)) (λ i v → X-factor (m , c t m) i v) L (e t)))
              (trans (cong-≈ (apply-linear L) (factor-eigen t st m)) (hL m))
            finish : Leading t (apply L (e t)) → _
            finish (N , nz , l , low , eq) = N , nz , l , low , λ m →
              trans (cong-≈ (X-linear m) (sym eq))
                (trans (move (c t m) (X m (apply L (e t))) (apply L (e t)) (vanish m)) (∙-cong (c t m) eq))

        --------------------------------------------------------------
        -- Uniqueness

        private
          -- on a common eigenvector a product acts as a nonzero integer
          scalar : ∀ t u → (∀ m → X m u ≈ (c t m ∙ u)) → ∀ L → All (Avoids t) L →
            ∃ λ N → N ≢ + 0 × apply L u ≈ (N ∙ u)
          scalar t u h []            []        = + 1 , (λ ()) , sym (∙-one u)
          scalar t u h ((m , x) ∷ L) (ne ∷ ns) = step (scalar t u h L ns)
            where
            F = factor-linear (m , x)
            d = c t m ℤ.- x
            step : (∃ λ N → N ≢ + 0 × apply L u ≈ (N ∙ u)) →
              ∃ λ N → N ≢ + 0 × factor (m , x) (apply L u) ≈ (N ∙ u)
            step (N , nz , eq) = N ℤ.* d , nonzero-* N d nz (avoid-nonzero (c t m) x ne) , (begin
              factor (m , x) (apply L u)            ≈⟨ cong-≈ F eq ⟩
              factor (m , x) (N ∙ u)                ≈⟨ mul F N u ⟩
              N ∙ (X m u ⊕ ((- x) ∙ u))             ≈⟨ ∙-cong N (⊕-cong (h m) refl) ⟩
              N ∙ ((c t m ∙ u) ⊕ ((- x) ∙ u))       ≈⟨ ∙-cong N (sym (∙-distribʳ (c t m) (- x) u)) ⟩
              N ∙ (d ∙ u)                           ≈⟨ sym (∙-mul N d u) ⟩
              (N ℤ.* d) ∙ u                         ∎)

        eigenvector-unique : ∀ t → Std t → ∀ l → Lower t l →
          (∀ m → X m (⟦_⟧ M e l) ≈ (c t m ∙ ⟦_⟧ M e l)) → ∃ λ N → N ≢ + 0 × (N ∙ ⟦_⟧ M e l) ≈ 0v
        eigenvector-unique t st l low h = finish (kill-lower t st l low)
          where
          finish : Killer t (sum l) → ∃ λ N → N ≢ + 0 × (N ∙ sum l) ≈ 0v
          finish (L , aL , hL) = conclude (scalar t (sum l) h L aL)
            where
            conclude : (∃ λ N → N ≢ + 0 × apply L (sum l) ≈ (N ∙ sum l)) → ∃ λ N → N ≢ + 0 × (N ∙ sum l) ≈ 0v
            conclude (N , nz , eq) = N , nz , trans (sym eq) hL
