{-# OPTIONS --safe --without-K #-}
-- Standard tableaux of a rectangle are connected by exchanges of two entries.
--
-- Setting. A standard tableau t of the a × k rectangle is a bijection from the d = k·a boxes to the entries 0..d−1
-- that increases down each column and along each row (`Arithmetic.SpechtStandard.StdTab`).  Two tableaux are
-- `Exchange`-related if they differ by exchanging the entries of two boxes in different columns (the rows may agree).
-- `Move` also allows equal entries.
--
-- Theorem (`extensions`).  For standard tableaux t and u there is a chain of moves t = t₀, t₁, …, tₙ = u, every tᵢ
-- standard.
--
-- Proof.  Let f = u ∘ t⁻¹, a bijection of the entries.  If f increases on every pair of consecutive entries, it is
-- the identity (`Arithmetic.IncreasingFinIdentity`) and t = u.  Otherwise some consecutive entries x, x+1 sit in boxes
-- p, q with u(q) < u(p).  Then p and q share no row and no column, because t and u order boxes of a common row or
-- column in the same way.  Exchanging x and x+1 in t (`Arithmetic.AdjacentSwap`) preserves both increasing laws and
-- lowers the measure Σ_b t(b)·(d − u(b)) (`Arithmetic.WeightedLabelSum`).  Induction on the measure finishes.
-- This is the classical fact that standard tableaux are connected by adjacent transpositions of entries (the
-- weak order on permutations restricted to linear extensions); see e.g. W. Fulton, Young Tableaux, §7.
module Arithmetic.StandardTableauPaths where

open import Data.Nat.Base as ℕ using (ℕ; suc; _∸_)
import Data.Nat.Properties as NP
open import Data.Nat.Induction using (<-rec)
open import Data.Fin.Base using (Fin; toℕ; _<_)
open import Data.Fin.Properties using (<-cmp; <-asym; _<?_; any?; toℕ<n)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Nullary.Decidable using (_×?_; ¬?)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)

open import Tensor.WordBasis using (Perm)
open import Tensor.SpechtColumns using (size)
open import Arithmetic.SpechtVector using (rect; box; box-surjective)
open import Arithmetic.SpechtStandard using (StdTab; tab; col-inc; row-inc; _≈π_)
open import Arithmetic.AdjacentSwap
open import Arithmetic.IncreasingFinIdentity using (increasing-identity)
open import Arithmetic.WeightedLabelSum using (Σℕ; exchange-decreases)

module _ (a k : ℕ) where
  private
    d : ℕ
    d = size (rect a k)

  entry : StdTab a k → Fin d → Fin d
  entry t = Perm.π (tab t)

  -- Exchange the entries of box (c, r) and box (e, s), c ≠ e.
  Exchange : StdTab a k → StdTab a k → Set
  Exchange t u =
    Σ (Fin k) λ c → Σ (Fin k) λ e → Σ (Fin a) λ r → Σ (Fin a) λ s →
    (¬ c ≡ e) × (entry u (box c r) ≡ entry t (box e s)) × (entry u (box e s) ≡ entry t (box c r)) ×
    (∀ b → ¬ b ≡ box c r → ¬ b ≡ box e s → entry u b ≡ entry t b)

  Move : StdTab a k → StdTab a k → Set
  Move t u = (t ≈π u) ⊎ Exchange t u

  -- The pairs of boxes whose entries every standard tableau orders.
  data Forced : Fin d → Fin d → Set where
    column : ∀ c r r′ → r < r′ → Forced (box {a} {k} c r) (box {a} {k} c r′)
    row : ∀ r c c′ → c < c′ → Forced (box {a} {k} c r) (box {a} {k} c′ r)

  forced-lt : ∀ (t : StdTab a k) {b b′} → Forced b b′ → entry t b < entry t b′
  forced-lt t (column c r r′ lt) = col-inc t c r r′ lt
  forced-lt t (row r c c′ lt) = row-inc t r c c′ lt

  entry-injective : ∀ (t : StdTab a k) {b b′} → entry t b ≡ entry t b′ → b ≡ b′
  entry-injective t {b} {b′} e = trans (sym (Perm.π⁻¹π (tab t) b)) (trans (cong (Perm.π⁻¹ (tab t)) e) (Perm.π⁻¹π (tab t) b′))

  -- The termination measure relative to the target u.
  μ : StdTab a k → StdTab a k → ℕ
  μ u t = Σℕ (λ b → toℕ (entry t b) ℕ.* (d ∸ toℕ (entry u b)))

  module Step (t u : StdTab a k) (c e : Fin k) (r s : Fin a) (x y : Fin d) (xy : toℕ y ≡ suc (toℕ x))
    (tp : entry t (box c r) ≡ x) (tq : entry t (box e s) ≡ y) (desc : entry u (box e s) < entry u (box c r)) where

    private
      p = box {a} {k} c r
      q = box {a} {k} e s
      sw = swap x y

      x<y : toℕ x ℕ.< toℕ y
      x<y = subst (toℕ x ℕ.<_) (sym xy) (NP.n<1+n (toℕ x))

      p≢q : ¬ p ≡ q
      p≢q pq = succ-distinct xy (trans (sym tp) (trans (cong (entry t) pq) tq))

      noFpq : ¬ Forced p q
      noFpq F = <-asym desc (forced-lt u F)

      noFqp : ¬ Forced q p
      noFqp F = NP.<-asym x<y (subst₂ (λ m n → toℕ m ℕ.< toℕ n) tq tp (forced-lt t F))

      swap-lt : ∀ {b b′} → Forced b b′ → sw (entry t b) < sw (entry t b′)
      swap-lt {b} {b′} F = swap-mono xy (forced-lt t F) excl
        where
        excl : ¬ (entry t b ≡ x × entry t b′ ≡ y)
        excl (e₁ , e₂) = noFpq (subst₂ Forced (entry-injective t (trans e₁ (sym tp))) (entry-injective t (trans e₂ (sym tq))) F)

    t′ : StdTab a k
    t′ = record
      { tab = record
          { π = λ b → sw (entry t b)
          ; π⁻¹ = λ z → Perm.π⁻¹ (tab t) (sw z)
          ; π⁻¹π = λ b → trans (cong (Perm.π⁻¹ (tab t)) (swap-invol xy (entry t b))) (Perm.π⁻¹π (tab t) b)
          ; ππ⁻¹ = λ z → trans (cong sw (Perm.ππ⁻¹ (tab t) (sw z))) (swap-invol xy z)
          }
      ; col-inc = λ c′ r₁ r₂ lt → swap-lt (column c′ r₁ r₂ lt)
      ; row-inc = λ r′ c₁ c₂ lt → swap-lt (row r′ c₁ c₂ lt)
      }

    private
      other : ∀ b → ¬ b ≡ p → ¬ b ≡ q → entry t′ b ≡ entry t b
      other b np nq = swap-other xy (λ e₁ → np (entry-injective t (trans e₁ (sym tp)))) (λ e₂ → nq (entry-injective t (trans e₂ (sym tq))))

      t′p : entry t′ p ≡ y
      t′p = trans (cong sw tp) (swap-x xy)

      t′q : entry t′ q ≡ x
      t′q = trans (cong sw tq) (swap-y xy)

      c≢e : ¬ c ≡ e
      c≢e ce with <-cmp r s
      ... | tri< r<s _ _ = noFpq (subst (λ e′ → Forced p (box e′ s)) ce (column c r s r<s))
      ... | tri≈ _ rs _ = p≢q (cong₂ box ce rs)
      ... | tri> _ _ s<r = noFqp (subst (λ e′ → Forced (box e′ s) p) ce (column c s r s<r))

    exchange : Exchange t t′
    exchange = c , e , r , s , c≢e , trans t′p (sym tq) , trans t′q (sym tp) , other

    decrease : μ u t′ ℕ.< μ u t
    decrease = exchange-decreases (λ b → toℕ (entry t b)) (λ b → toℕ (entry t′ b)) (λ b → d ∸ toℕ (entry u b)) p q (toℕ x) p≢q
      (cong toℕ tp) (trans (cong toℕ tq) xy) (trans (cong toℕ t′p) xy) (cong toℕ t′q)
      (λ b np nq → cong toℕ (sym (other b np nq)))
      (NP.∸-monoʳ-< desc (NP.<⇒≤ (toℕ<n (entry u p))))

  -- Either t and u have the same entries, or two consecutive entries of t are in the opposite order in u.
  Descent : StdTab a k → StdTab a k → Set
  Descent t u = Σ (Fin d) λ x → Σ (Fin d) λ y → (toℕ y ≡ suc (toℕ x)) ×
    (entry u (Perm.π⁻¹ (tab t) y) < entry u (Perm.π⁻¹ (tab t) x))

  private
    -- f = u ∘ t⁻¹
    f : StdTab a k → StdTab a k → Fin d → Fin d
    f t u x = entry u (Perm.π⁻¹ (tab t) x)

    Bad : StdTab a k → StdTab a k → Fin d → Fin d → Set
    Bad t u x y = (toℕ y ≡ suc (toℕ x)) × ¬ f t u x < f t u y

    bad? : ∀ t u x y → Dec (Bad t u x y)
    bad? t u x y = (toℕ y NP.≟ suc (toℕ x)) ×? ¬? (f t u x <? f t u y)

    f-injective : ∀ t u {x y} → f t u x ≡ f t u y → x ≡ y
    f-injective t u {x} {y} e = trans (sym (Perm.ππ⁻¹ (tab t) x)) (trans (cong (entry t) (entry-injective u e)) (Perm.ππ⁻¹ (tab t) y))

    to-descent : ∀ t u x y → Bad t u x y → Descent t u
    to-descent t u x y (xy , n) with <-cmp (f t u x) (f t u y)
    ... | tri< lt _ _ = ⊥-elim (n lt)
    ... | tri≈ _ e _ = ⊥-elim (NP.<-irrefl (cong toℕ (f-injective t u e)) (subst (toℕ x ℕ.<_) (sym xy) (NP.n<1+n (toℕ x))))
    ... | tri> _ _ gt = x , y , xy , gt

    find′ : ∀ t u → Dec (Σ (Fin d) λ x → Σ (Fin d) λ y → Bad t u x y) → t ≈π u ⊎ Descent t u
    find′ t u (yes (x , y , b)) = inj₂ (to-descent t u x y b)
    find′ t u (no none) = inj₁ (λ b → sym (trans (cong (entry u) (sym (Perm.π⁻¹π (tab t) b))) (increasing-identity (f t u) inc (entry t b))))
      where
      inc : ∀ x y → toℕ y ≡ suc (toℕ x) → f t u x < f t u y
      inc x y xy = go (f t u x <? f t u y)
        where
        go : Dec (f t u x < f t u y) → f t u x < f t u y
        go (yes lt) = lt
        go (no n) = ⊥-elim (none (x , y , xy , n))

  find : ∀ t u → t ≈π u ⊎ Descent t u
  find t u = find′ t u (any? (λ x → any? (λ y → bad? t u x y)))

  extensions : ∀ t u → Star Move t u
  extensions t u = <-rec (λ N → ∀ t → μ u t ≡ N → Star Move t u) go (μ u t) t refl
    where
    go : ∀ N → (∀ {M} → M ℕ.< N → ∀ t → μ u t ≡ M → Star Move t u) → ∀ t → μ u t ≡ N → Star Move t u
    go N rec t eq = step (find t u)
      where
      step : t ≈π u ⊎ Descent t u → Star Move t u
      step (inj₁ same) = inj₁ same ◅ ε
      step (inj₂ (x , y , xy , desc)) = continue (box-surjective {a} k (Perm.π⁻¹ (tab t) x)) (box-surjective {a} k (Perm.π⁻¹ (tab t) y))
        where
        continue : (Σ (Fin k) λ c → Σ (Fin a) λ r → box c r ≡ Perm.π⁻¹ (tab t) x) →
                   (Σ (Fin k) λ e → Σ (Fin a) λ s → box e s ≡ Perm.π⁻¹ (tab t) y) → Star Move t u
        continue (c , r , bp) (e , s , bq) = inj₂ (Step.exchange t u c e r s x y xy tp tq desc′) ◅
          rec (subst (μ u (Step.t′ t u c e r s x y xy tp tq desc′) ℕ.<_) eq (Step.decrease t u c e r s x y xy tp tq desc′))
              (Step.t′ t u c e r s x y xy tp tq desc′) refl
          where
          tp : entry t (box c r) ≡ x
          tp = trans (cong (entry t) bp) (Perm.ππ⁻¹ (tab t) x)
          tq : entry t (box e s) ≡ y
          tq = trans (cong (entry t) bq) (Perm.ππ⁻¹ (tab t) y)
          desc′ : entry u (box e s) < entry u (box c r)
          desc′ = subst₂ (λ m n → entry u m < entry u n) (sym bq) (sym bp) desc
