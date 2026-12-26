{-# OPTIONS --safe --without-K #-}
-- Exchanging two consecutive labels.
--
-- For x, y in Fin d with y = x + 1, `swap x y` is the transposition of x and y.  It is an involution and it is
-- order preserving on every pair of labels except the pair (x, y) itself: if z < z′ and (z, z′) ≠ (x, y), then
-- swap z < swap z′ (`swap-mono`).  Relabelling a standard tableau by `swap` therefore keeps every order
-- constraint that the two exchanged entries do not themselves carry.  This is the elementary step of
-- `Arithmetic.StandardTableauPaths`.
module Arithmetic.AdjacentSwap where

open import Data.Nat.Base as ℕ using (ℕ; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ; _<_)
open import Data.Fin.Properties using (_≟_; toℕ-injective)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

module _ {d : ℕ} (x y : Fin d) where

  private
    pick : ∀ {z} → Dec (z ≡ x) → Dec (z ≡ y) → Fin d
    pick (yes _) _ = y
    pick (no _) (yes _) = x
    pick {z} (no _) (no _) = z

  swap : Fin d → Fin d
  swap z = pick (z ≟ x) (z ≟ y)

  -- The three cases of `swap z`.
  Cases : Fin d → Set
  Cases z = (z ≡ x × swap z ≡ y) ⊎ (z ≡ y × swap z ≡ x) ⊎ (¬ z ≡ x × ¬ z ≡ y × swap z ≡ z)

  private
    classify : ∀ {z} (p : Dec (z ≡ x)) (q : Dec (z ≡ y)) → ¬ y ≡ x →
      (z ≡ x × pick p q ≡ y) ⊎ (z ≡ y × pick p q ≡ x) ⊎ (¬ z ≡ x × ¬ z ≡ y × pick p q ≡ z)
    classify (yes e) _ _ = inj₁ (e , refl)
    classify (no n) (yes e) _ = inj₂ (inj₁ (e , refl))
    classify (no n) (no m) _ = inj₂ (inj₂ (n , m , refl))

  swap-cases : ¬ y ≡ x → ∀ z → Cases z
  swap-cases ne z = classify (z ≟ x) (z ≟ y) ne

module _ {d : ℕ} {x y : Fin d} (xy : toℕ y ≡ suc (toℕ x)) where

  private
    x<y : toℕ x ℕ.< toℕ y
    x<y = subst (toℕ x ℕ.<_) (sym xy) (NP.n<1+n (toℕ x))

    y≢x : ¬ y ≡ x
    y≢x e = NP.<-irrefl (sym (cong toℕ e)) x<y

    -- A label different from x and y lies below both or above both.
    outside : ∀ {z} → ¬ z ≡ x → ¬ z ≡ y → toℕ z ℕ.< toℕ x ⊎ toℕ y ℕ.< toℕ z
    outside {z} nx ny with NP.<-cmp (toℕ z) (toℕ x)
    ... | tri< lt _ _ = inj₁ lt
    ... | tri≈ _ e _ = ⊥-elim (nx (toℕ-injective e))
    ... | tri> _ _ gt with NP.<-cmp (toℕ z) (toℕ y)
    ...   | tri< lt _ _ = ⊥-elim (NP.<⇒≱ lt (subst (λ n → n ℕ.≤ toℕ z) (sym xy) gt))
    ...   | tri≈ _ e _ = ⊥-elim (ny (toℕ-injective e))
    ...   | tri> _ _ gt′ = inj₂ gt′

    ≡<≡ : ∀ {m n p q : ℕ} → m ≡ p → n ≡ q → p ℕ.< q → m ℕ.< n
    ≡<≡ refl refl lt = lt

  swap-mono : ∀ {z z′} → z < z′ → ¬ (z ≡ x × z′ ≡ y) → swap x y z < swap x y z′
  swap-mono {z} {z′} lt excl = go (swap-cases x y y≢x z) (swap-cases x y y≢x z′)
    where
    go : Cases x y z → Cases x y z′ → swap x y z < swap x y z′
    go (inj₁ (ez , sz)) (inj₁ (ez′ , sz′)) =
      ⊥-elim (NP.<-irrefl (trans (cong toℕ ez) (sym (cong toℕ ez′))) lt)
    go (inj₁ (ez , sz)) (inj₂ (inj₁ (ez′ , sz′))) = ⊥-elim (excl (ez , ez′))
    go (inj₁ (ez , sz)) (inj₂ (inj₂ (nx , ny , sz′))) with outside nx ny
    ... | inj₁ below = ⊥-elim (NP.<-asym (subst (ℕ._< toℕ z′) (cong toℕ ez) lt) below)
    ... | inj₂ above = ≡<≡ (cong toℕ sz) (cong toℕ sz′) above
    go (inj₂ (inj₁ (ez , sz))) (inj₁ (ez′ , sz′)) =
      ⊥-elim (NP.<-asym x<y (subst₂ ℕ._<_ (cong toℕ ez) (cong toℕ ez′) lt))
    go (inj₂ (inj₁ (ez , sz))) (inj₂ (inj₁ (ez′ , sz′))) =
      ⊥-elim (NP.<-irrefl (trans (cong toℕ ez) (sym (cong toℕ ez′))) lt)
    go (inj₂ (inj₁ (ez , sz))) (inj₂ (inj₂ (nx , ny , sz′))) =
      ≡<≡ (cong toℕ sz) (cong toℕ sz′) (NP.<-trans x<y (subst (ℕ._< toℕ z′) (cong toℕ ez) lt))
    go (inj₂ (inj₂ (nx , ny , sz))) (inj₂ (inj₁ (ez′ , sz′))) with outside nx ny
    ... | inj₁ below = ≡<≡ (cong toℕ sz) (cong toℕ sz′) below
    ... | inj₂ above = ⊥-elim (NP.<-asym (subst (toℕ z ℕ.<_) (cong toℕ ez′) lt) above)
    go (inj₂ (inj₂ (nx , ny , sz))) (inj₁ (ez′ , sz′)) =
      ≡<≡ (cong toℕ sz) (cong toℕ sz′) (NP.<-trans (subst (toℕ z ℕ.<_) (cong toℕ ez′) lt) x<y)
    go (inj₂ (inj₂ (nx , ny , sz))) (inj₂ (inj₂ (nx′ , ny′ , sz′))) =
      ≡<≡ (cong toℕ sz) (cong toℕ sz′) lt

  swap-invol : ∀ z → swap x y (swap x y z) ≡ z
  swap-invol z = go (swap-cases x y y≢x z)
    where
    go : Cases x y z → swap x y (swap x y z) ≡ z
    go (inj₁ (ez , sz)) = trans (cong (swap x y) sz) (back (swap-cases x y y≢x y))
      where
      back : Cases x y y → swap x y y ≡ z
      back (inj₁ (e , _)) = ⊥-elim (y≢x e)
      back (inj₂ (inj₁ (_ , s))) = trans s (sym ez)
      back (inj₂ (inj₂ (_ , n , _))) = ⊥-elim (n refl)
    go (inj₂ (inj₁ (ez , sz))) = trans (cong (swap x y) sz) (back (swap-cases x y y≢x x))
      where
      back : Cases x y x → swap x y x ≡ z
      back (inj₁ (_ , s)) = trans s (sym ez)
      back (inj₂ (inj₁ (e , _))) = ⊥-elim (y≢x (sym e))
      back (inj₂ (inj₂ (n , _))) = ⊥-elim (n refl)
    go (inj₂ (inj₂ (nx , ny , sz))) = trans (cong (swap x y) sz) sz

  swap-x : swap x y x ≡ y
  swap-x = go (swap-cases x y y≢x x)
    where
    go : Cases x y x → swap x y x ≡ y
    go (inj₁ (_ , s)) = s
    go (inj₂ (inj₁ (e , _))) = ⊥-elim (y≢x (sym e))
    go (inj₂ (inj₂ (n , _))) = ⊥-elim (n refl)

  swap-y : swap x y y ≡ x
  swap-y = go (swap-cases x y y≢x y)
    where
    go : Cases x y y → swap x y y ≡ x
    go (inj₁ (e , _)) = ⊥-elim (y≢x e)
    go (inj₂ (inj₁ (_ , s))) = s
    go (inj₂ (inj₂ (_ , n , _))) = ⊥-elim (n refl)

  swap-other : ∀ {z} → ¬ z ≡ x → ¬ z ≡ y → swap x y z ≡ z
  swap-other {z} nx ny = go (swap-cases x y y≢x z)
    where
    go : Cases x y z → swap x y z ≡ z
    go (inj₁ (e , _)) = ⊥-elim (nx e)
    go (inj₂ (inj₁ (e , _))) = ⊥-elim (ny e)
    go (inj₂ (inj₂ (_ , _ , s))) = s

  -- x differs from y (consecutive labels).
  succ-distinct : ¬ x ≡ y
  succ-distinct e = y≢x (sym e)
