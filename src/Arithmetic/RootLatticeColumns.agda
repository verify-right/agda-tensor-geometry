{-# OPTIONS --safe --without-K #-}
-- Column structure in the equality case of the squared covolume floor.
--
-- Let W be a c×r integer matrix with zero row sums, w₀ a column word with Δ(w₀) ≠ 0, and det (W Wᵀ) = c+1. By
-- `Arithmetic.RootLatticeFloor.image-closure`, every increasing word with a nonzero minor has the same letter set as
-- w₀ or as w₀[j→kⱼ], where kⱼ is the replacement column of `Arithmetic.ColumnReplacement.replacement-exists`. Hence
--   * a column k' outside w₀ with Δ(w₀[i→k']) ≠ 0 equals kᵢ                  (`outside-unique`);
--   * all replacement columns agree: kᵢ = kⱼ                                  (`shared-column`).
-- For the second, replace position j of w₀[i→kᵢ] by a column l with a nonzero minor (`replacement-exists`). The
-- resulting word lacks the letter (w₀)ⱼ, so its letter set is that of w₀[j→kⱼ], which contains kᵢ.
-- Example: the coordinate A₂ (rows e₀−e₂, e₁−e₂, w₀ = (0,1)) has k₀ = k₁ = 2.
module Arithmetic.RootLatticeColumns where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Z.+-*-commutativeRing) using (sum)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_; _ᵀ)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (sort)
open import Arithmetic.ColumnReplacement
import Arithmetic.RootLatticeFloor as RL
open import Arithmetic.SortMembership

private variable c r : ℕ

-- Letters of a word with one position replaced.
has-upd⇒ : ∀ {A : Set} {d} (v : Vec A d) i b {a} → (∃ λ l → lookup (upd v i b) l ≡ a) → a ≡ b ⊎ ∃ λ l → l ≢ i × lookup v l ≡ a
has-upd⇒ v i b (l , q) with l ≟ i
... | yes refl = inj₁ (trans (sym q) (lookup-upd-≡ v l b))
... | no ne = inj₂ (l , ne , trans (sym (lookup-upd-≢ v b ne)) q)

module _ (W : Matrix c r) (rowsum : ∀ a → sum (λ k → W a k) ≡ + 0) (w₀ : Vec (Fin r) c) (nz : Δ W w₀ ≢ + 0)
  (e : det (W · (W ᵀ)) ≡ + suc c) where

  private
    x : Fin c → Fin r
    x = lookup w₀
    k : Fin c → Fin r
    k = RL.k W rowsum w₀ nz
    u : Fin c → Vec (Fin r) c
    u j = upd w₀ j (k j)
    k-fresh : ∀ j l → k j ≢ x l
    k-fresh = RL.k-fresh W rowsum w₀ nz
    dist : ∀ {a b} → a ≢ b → x a ≢ x b
    dist = RL.distinct-letters W rowsum w₀ nz
    closure : ∀ K → Δ W K ≢ + 0 → ∃ λ m → RL.g W rowsum w₀ nz m ≡ sort K
    closure = RL.image-closure W rowsum w₀ nz e

    -- A letter of u p that is not x p, in the sorted word.
    x-in-g : ∀ {i p} → i ≢ p → Has (x i) (RL.g W rowsum w₀ nz (suc p))
    x-in-g {i} {p} ne = sort-has⇐ (u p) (i , lookup-upd-≢ w₀ (k p) ne)

  private
    g : Fin (suc c) → Vec (Fin r) c
    g = RL.g W rowsum w₀ nz

    g-has : ∀ m K a → g m ≡ sort K → Has a K → Has a (g m)
    g-has m K a q h = subst (Has a) (sym q) (sort-has⇐ K h)

    has-g : ∀ m K a → g m ≡ sort K → Has a (g m) → Has a K
    has-g m K a q h = sort-has⇒ K (subst (Has a) q h)

    g-zero : ∀ K a → g zero ≡ sort K → Has a K → Has a w₀
    g-zero K a q h = sort-has⇒ w₀ (g-has zero K a q h)

    g-suc : ∀ p K a → g (suc p) ≡ sort K → Has a K → Has a (u p)
    g-suc p K a q h = sort-has⇒ (u p) (g-has (suc p) K a q h)

    g-suc⇐ : ∀ p K a → g (suc p) ≡ sort K → Has a (u p) → Has a K
    g-suc⇐ p K a q h = has-g (suc p) K a q (sort-has⇐ (u p) h)

  -- A column outside w₀ with a nonzero replacement minor is the replacement column.
  outside-unique : ∀ i k′ → (∀ l → k′ ≢ x l) → Δ W (upd w₀ i k′) ≢ + 0 → k′ ≡ k i
  outside-unique i k′ out nzK = go (closure (upd w₀ i k′) nzK)
    where
    K = upd w₀ i k′
    hasK : Has k′ K
    hasK = i , lookup-upd-≡ w₀ i k′
    go : (∃ λ m → g m ≡ sort K) → k′ ≡ k i
    go (zero , q) = ⊥-elim (out (proj₁ (g-zero K k′ q hasK)) (sym (proj₂ (g-zero K k′ q hasK))))
    go (suc p , q) = suc-case p q
      where
      suc-case : ∀ p → g (suc p) ≡ sort K → k′ ≡ k i
      suc-case p q with p ≟ i
      ... | yes refl = same (has-upd⇒ w₀ p (k p) (g-suc p K k′ q hasK))
        where
        same : (k′ ≡ k p) ⊎ (∃ λ l → l ≢ p × x l ≡ k′) → k′ ≡ k p
        same (inj₁ eq) = eq
        same (inj₂ (l , _ , qq)) = ⊥-elim (out l (sym qq))
      ... | no ne = other (has-upd⇒ w₀ i k′ (has-g (suc p) K (x i) q (x-in-g (λ eq → ne (sym eq)))))
        where
        other : (x i ≡ k′) ⊎ (∃ λ l → l ≢ i × x l ≡ x i) → k′ ≡ k i
        other (inj₁ eq) = ⊥-elim (out i (sym eq))
        other (inj₂ (l , l≢i , qq)) = ⊥-elim (dist l≢i qq)

  -- All replacement columns coincide.
  shared-column : ∀ i j → k i ≡ k j
  shared-column i j with i ≟ j
  ... | yes eq = cong k eq
  ... | no ne = go (closure K nzK)
    where
    j≢i : j ≢ i
    j≢i eq = ne (sym eq)
    rep = replacement-exists W rowsum (u i) j (RL.nzu W rowsum w₀ nz i)
    l : Fin r
    l = proj₁ rep
    nzK : Δ W (upd (u i) j l) ≢ + 0
    nzK = proj₂ (proj₂ rep)
    K : Vec (Fin r) c
    K = upd (u i) j l
    lookup-ui : ∀ t → t ≢ i → lookup (u i) t ≡ x t
    lookup-ui t t≢i = lookup-upd-≢ w₀ (k i) t≢i
    l≢xj : l ≢ x j
    l≢xj eq = proj₁ (proj₂ rep) (trans eq (sym (lookup-ui j j≢i)))
    ¬xj : ¬ Has (x j) K
    ¬xj h = no-xj (has-upd⇒ (u i) j l h)
      where
      no-xj : (x j ≡ l) ⊎ (∃ λ t → t ≢ j × lookup (u i) t ≡ x j) → ⊥
      no-xj (inj₁ eq) = l≢xj (sym eq)
      no-xj (inj₂ (t , t≢j , qq)) = by-t t t≢j qq (t ≟ i)
        where
        by-t : ∀ t → t ≢ j → lookup (u i) t ≡ x j → Dec (t ≡ i) → ⊥
        by-t t t≢j qq (yes refl) = k-fresh t j (trans (sym (lookup-upd-≡ w₀ t (k t))) qq)
        by-t t t≢j qq (no t≢i) = dist t≢j (trans (sym (lookup-ui t t≢i)) qq)
    hasKi : Has (k i) K
    hasKi = i , trans (lookup-upd-≢ (u i) l ne) (lookup-upd-≡ w₀ i (k i))
    go : (∃ λ m → g m ≡ sort K) → k i ≡ k j
    go (zero , q) = ⊥-elim (k-fresh i (proj₁ (g-zero K (k i) q hasKi)) (sym (proj₂ (g-zero K (k i) q hasKi))))
    go (suc p , q) = suc-case p q (p ≟ j)
      where
      suc-case : ∀ p → g (suc p) ≡ sort K → Dec (p ≡ j) → k i ≡ k j
      suc-case p q (yes refl) = same (has-upd⇒ w₀ p (k p) (g-suc p K (k i) q hasKi))
        where
        same : (k i ≡ k p) ⊎ (∃ λ t → t ≢ p × x t ≡ k i) → k i ≡ k p
        same (inj₁ eq) = eq
        same (inj₂ (t , _ , qq)) = ⊥-elim (k-fresh i t (sym qq))
      suc-case p q (no p≢j) = ⊥-elim (¬xj (g-suc⇐ p K (x j) q (i-in-u p p≢j)))
        where
        i-in-u : ∀ p → p ≢ j → Has (x j) (u p)
        i-in-u p p≢j = j , lookup-upd-≢ w₀ (k p) (λ eq → p≢j (sym eq))
