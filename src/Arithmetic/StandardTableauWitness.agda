{-# OPTIONS --safe --without-K #-}
-- A word in the support of v_t that an exchange leaves fixed.
--
-- Let u be obtained from t by exchanging the entries of the boxes p = (c, r) and q = (e, s), c ≠ e.  Colour every
-- box by its row, except that column e has its rows r and s interchanged.  Every column then carries distinct
-- colours, and p and q both have colour r.  Read this colouring along t: w = t⁻¹·(colouring).  Then t·w is the
-- colouring, so v_t(w) ≠ 0 (`Arithmetic.SpechtColumnsNonzero.distinct⇒nz`), and u·w = t·w because u only
-- interchanges the entries of two boxes of equal colour.
module Arithmetic.StandardTableauWitness where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (tabulate-cong; lookup∘tabulate; tabulate∘lookup)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Relation.Nullary using (¬_; yes; no; Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Tensor.WordBasis using (Word; Perm; act)
open import Tensor.WordPermutation using (inv; act-inv)
open import Tensor.SpechtColumns using (size; column-vector)
open import Arithmetic.SpechtVector using (rect; box; v; rowword; lookup-rowword; box-surjective; ColumnsDistinct)
open import Arithmetic.SpechtStandard using (StdTab; tab; box-col-injective)
open import Arithmetic.SpechtColumnsNonzero using (distinct⇒nz)
open import Arithmetic.StandardTableauPaths using (entry; Exchange)

------------------------------------------------------------------------
-- Interchanging two letters

module _ {a : ℕ} (r s : Fin a) where

  private
    pick : ∀ x → Dec (x ≡ s) → Dec (x ≡ r) → Fin a
    pick x (yes _) _ = r
    pick x (no _) (yes _) = s
    pick x (no _) (no _) = x

  interchange : Fin a → Fin a
  interchange x = pick x (x ≟ s) (x ≟ r)

  interchange-s : interchange s ≡ r
  interchange-s = go (s ≟ s) (s ≟ r)
    where
    go : ∀ p q → pick s p q ≡ r
    go (yes _) _ = refl
    go (no n) _ = ⊥-elim (n refl)

  interchange-r : ¬ r ≡ s → interchange r ≡ s
  interchange-r ne = go (r ≟ s) (r ≟ r)
    where
    go : ∀ p q → pick r p q ≡ s
    go (yes e) _ = ⊥-elim (ne e)
    go (no _) (yes _) = refl
    go (no _) (no n) = ⊥-elim (n refl)

  interchange-other : ∀ x → ¬ x ≡ s → ¬ x ≡ r → interchange x ≡ x
  interchange-other x ns nr = go (x ≟ s) (x ≟ r)
    where
    go : ∀ p q → pick x p q ≡ x
    go (yes e) _ = ⊥-elim (ns e)
    go (no _) (yes e) = ⊥-elim (nr e)
    go (no _) (no _) = refl

  interchange-same : r ≡ s → ∀ x → interchange x ≡ x
  interchange-same rs x = go (x ≟ s) (x ≟ r)
    where
    go : ∀ p q → pick x p q ≡ x
    go (yes e) _ = trans rs (sym e)
    go (no _) (yes e) = sym (trans e rs)
    go (no _) (no _) = refl

  interchange-invol : ∀ x → interchange (interchange x) ≡ x
  interchange-invol x with r ≟ s
  ... | yes rs = trans (cong interchange (interchange-same rs x)) (interchange-same rs x)
  ... | no ne = go (x ≟ s) (x ≟ r)
    where
    go : Dec (x ≡ s) → Dec (x ≡ r) → interchange (interchange x) ≡ x
    go (yes e) _ = trans (cong (λ z → interchange (interchange z)) e) (trans (cong interchange interchange-s) (trans (interchange-r ne) (sym e)))
    go (no _) (yes e) = trans (cong (λ z → interchange (interchange z)) e) (trans (cong interchange (interchange-r ne)) (trans interchange-s (sym e)))
    go (no ns) (no nr) = trans (cong interchange (interchange-other x ns nr)) (interchange-other x ns nr)

  interchange-injective : ∀ {x y} → interchange x ≡ interchange y → x ≡ y
  interchange-injective {x} {y} e = trans (sym (interchange-invol x)) (trans (cong interchange e) (interchange-invol y))

------------------------------------------------------------------------
-- The colouring

module _ (a k : ℕ) where

  private
    box-row-injective : ∀ {c c′ : Fin k} {r r′ : Fin a} → box {a} {k} c r ≡ box c′ r′ → r ≡ r′
    box-row-injective {c} {c′} {r} {r′} e₀ =
      trans (sym (lookup-rowword c r)) (trans (cong (lookup (rowword a k)) e₀) (lookup-rowword c′ r′))

  private
    choose : ∀ {P : Set} {A : Set} → Dec P → A → A → A
    choose (yes _) x y = x
    choose (no _) x y = y

  -- Colouring of the boxes by rows, with the rows r and s interchanged in column e.
  module Colouring (e : Fin k) (r s : Fin a) where

    fix : Fin k → Fin a → Fin a
    fix c ρ = choose (c ≟ e) (interchange r s ρ) ρ

    fix-injective : ∀ c {ρ ρ′} → fix c ρ ≡ fix c ρ′ → ρ ≡ ρ′
    fix-injective c {ρ} {ρ′} = go (c ≟ e)
      where
      go : ∀ (q : Dec (c ≡ e)) → choose q (interchange r s ρ) ρ ≡ choose q (interchange r s ρ′) ρ′ → ρ ≡ ρ′
      go (yes _) = interchange-injective r s
      go (no _) h = h

    fix-other : ∀ c ρ → ¬ c ≡ e → fix c ρ ≡ ρ
    fix-other c ρ ne = go (c ≟ e)
      where
      go : ∀ (q : Dec (c ≡ e)) → choose q (interchange r s ρ) ρ ≡ ρ
      go (yes x) = ⊥-elim (ne x)
      go (no _) = refl

    fix-e : fix e s ≡ r
    fix-e = go (e ≟ e)
      where
      go : ∀ (q : Dec (e ≡ e)) → choose q (interchange r s s) s ≡ r
      go (yes _) = interchange-s r s
      go (no n) = ⊥-elim (n refl)

    colouring : Word a (size (rect a k))
    colouring = tabulate (λ b → fix (proj₁ (box-surjective k b)) (proj₁ (proj₂ (box-surjective k b))))

    colouring-box : ∀ c ρ → lookup colouring (box c ρ) ≡ fix c ρ
    colouring-box c ρ = trans (lookup∘tabulate _ (box c ρ))
      (cong₂ fix (box-col-injective (proj₂ (proj₂ sj))) (box-row-injective (proj₂ (proj₂ sj))))
      where sj = box-surjective k (box c ρ)

    colouring-distinct : ColumnsDistinct a k colouring
    colouring-distinct c ρ ρ′ h = fix-injective c (trans (sym (colouring-box c ρ)) (trans h (colouring-box c ρ′)))

  -- The witness.
  witness : ∀ t u → Exchange a k t u →
    Σ (Word a (size (rect a k))) λ w → (¬ v a k (tab t) w ≡ + 0) × (act (tab t) w ≡ act (tab u) w)
  witness t u (c , e , r , s , c≢e , up , uq , rest) = w , nz , trans act-t (sym act-u)
    where
    open Colouring e r s
    p = box {a} {k} c r
    q = box {a} {k} e s
    π⁻¹ = Perm.π⁻¹ (tab t)
    w = act (inv (tab t)) colouring
    act-t : act (tab t) w ≡ colouring
    act-t = act-inv (inv (tab t)) colouring
    nz : ¬ v a k (tab t) w ≡ + 0
    nz h = distinct⇒nz a k colouring colouring-distinct (trans (cong (column-vector a (rect a k)) (sym act-t)) h)
    same-colour : lookup colouring p ≡ lookup colouring q
    same-colour = trans (colouring-box c r) (trans (fix-other c r c≢e) (sym (trans (colouring-box e s) fix-e)))
    act-u : act (tab u) w ≡ colouring
    act-u = trans (tabulate-cong at) (tabulate∘lookup colouring)
      where
      back : ∀ b → lookup w (entry a k u b) ≡ lookup colouring (π⁻¹ (entry a k u b))
      back b = lookup∘tabulate _ (entry a k u b)
      back-π : ∀ b → π⁻¹ (entry a k t b) ≡ b
      back-π = Perm.π⁻¹π (tab t)
      at : ∀ b → lookup w (entry a k u b) ≡ lookup colouring b
      at b = trans (back b) (go (b ≟ p) (b ≟ q))
        where
        go : Dec (b ≡ p) → Dec (b ≡ q) → lookup colouring (π⁻¹ (entry a k u b)) ≡ lookup colouring b
        go (yes refl) _ = trans (cong (lookup colouring) (trans (cong π⁻¹ up) (back-π q))) (sym same-colour)
        go (no _) (yes refl) = trans (cong (lookup colouring) (trans (cong π⁻¹ uq) (back-π p))) same-colour
        go (no n₁) (no n₂) = cong (lookup colouring) (trans (cong π⁻¹ (rest b n₁ n₂)) (back-π b))
