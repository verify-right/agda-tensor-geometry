{-# OPTIONS --safe --without-K #-}
-- A pair of rows selects two primary labels. A diagonal continuation
-- then leaves just one sum over the shared node.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareActionPair {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base using (ℕ) renaming (_*_ to _·_)
open import Data.Fin.Base using (Fin; combine)
open import Relation.Binary.PropositionalEquality as E using (_≢_)
open import Matrix.Base semiring using (sum; sum-cong-≋; sum-zero; *-distribˡ-sum)
open import Matrix.Kronecker R using (sum-combine)
open import Arithmetic.SelectionScatter R using (sum-single)

vanish : ∀ {n} (f : Fin n → Carrier) → (∀ i → f i ≈ 0#) → sum f ≈ 0#
vanish {n} f p = trans (sum-cong-≋ {n} p) (sum-zero n)

kill : ∀ a {b} → b ≈ 0# → a * b ≈ 0#
kill a p = trans (*-cong refl p) (zeroʳ a)

module Rows (q L : ℕ) where
  Row = Fin (q · L) → Carrier
  Mask : Fin q → Row → Set ℓ
  Mask h A = ∀ h′ (i : Fin L) → h ≢ h′ → A (combine h′ i) ≈ 0#

  private
    slice : ∀ h (A F : Row) → Mask h A →
      sum (λ x → A x * F x) ≈ sum (λ i → A (combine h i) * F (combine h i))
    slice h A F miss = trans (sum-combine q {L} f)
      (sum-single h (λ h′ → sum (λ i → f (combine h′ i)))
        (λ h′ ne → vanish (λ i → f (combine h′ i)) λ i →
          trans (*-cong (miss h′ i (λ e → ne (E.sym e))) refl) (zeroˡ _)))
      where
      f : Row
      f x = A x * F x

  pair : ∀ h h′ (A B : Row) (F : Fin (q · L) → Row) →
    Mask h A → Mask h′ B →
    (∀ i j → i ≢ j → F (combine h i) (combine h′ j) ≈ 0#) →
    sum (λ x → A x * sum (λ y → B y * F x y)) ≈
    sum (λ i → A (combine h i) * (B (combine h′ i) * F (combine h i) (combine h′ i)))
  pair h h′ A B F ma mb off = trans (slice h A (λ x → sum (λ y → B y * F x y)) ma)
    (sum-cong-≋ {L} λ i → *-cong refl (trans (slice h′ B (F (combine h i)) mb)
      (sum-single i (λ j → B (combine h′ j) * F (combine h i) (combine h′ j))
        (λ j ne → kill _ (off i j (λ e → ne (E.sym e)))))))

  -- Reduce the inner pair before selecting the outer diagonal. The
  -- continuation may depend on all four labels.
  module Four (h h′ k k′ : Fin q) (A A′ B B′ : Row)
              (ma : Mask h A) (ma′ : Mask h′ A′) (mb : Mask k B) (mb′ : Mask k′ B′)
              (F : Fin (q · L) → Fin (q · L) → Fin (q · L) → Row) where
    private
      inner : Fin (q · L) → Row
      inner x y = sum (λ z → B z * sum (λ t → B′ t * F x y z t))

    value : Carrier
    value = sum (λ x → A x * sum (λ y → A′ y * inner x y))

    reduce : (D : Fin L → Fin L → Carrier) →
      (∀ x y i j → i ≢ j → F x y (combine k i) (combine k′ j) ≈ 0#) →
      (∀ i i′ j → i ≢ i′ →
        F (combine h i) (combine h′ i′) (combine k j) (combine k′ j) ≈ 0#) →
      (∀ i j → F (combine h i) (combine h′ i) (combine k j) (combine k′ j) ≈ D i j) →
      value ≈ sum (λ i → sum (λ j →
        A (combine h i) * (A′ (combine h′ i) *
        (B (combine k j) * (B′ (combine k′ j) * D i j)))))
    reduce D right left diag =
      trans (pair h h′ A A′ inner ma ma′ outer-off)
        (sum-cong-≋ {L} λ i →
          let a = A (combine h i)
              b = A′ (combine h′ i)
              d = λ j → B (combine k j) * (B′ (combine k′ j) * D i j)
          in trans (*-cong refl (trans (*-cong refl
            (trans (select (combine h i) (combine h′ i))
              (sum-cong-≋ {L} λ j → *-cong refl (*-cong refl (diag i j)))))
            (*-distribˡ-sum {L} b d))) (*-distribˡ-sum {L} a (λ j → b * d j)))
      where
      select : ∀ x y → inner x y ≈ sum (λ j →
        B (combine k j) * (B′ (combine k′ j) * F x y (combine k j) (combine k′ j)))
      select x y = pair k k′ B B′ (F x y) mb mb′ (right x y)

      outer-off : ∀ i i′ → i ≢ i′ → inner (combine h i) (combine h′ i′) ≈ 0#
      outer-off i i′ ne = trans (select (combine h i) (combine h′ i′))
        (vanish _ λ j → kill _ (kill _ (left i i′ j ne)))

-- Move the source entry to the front of the product used in a node block.
order : ∀ a b d e o s → a * (b * (d * (e * (o * s)))) ≈ ((((s * a) * b) * d) * e) * o
order a b d e o s = trans (flatten a b d e o s)
  (trans (*-comm _ s) (trans (*-cong refl (unpack a b d e o)) (flatten s a b d e o)))
  where
  flatten : ∀ a b d e o s → a * (b * (d * (e * (o * s)))) ≈ ((((a * b) * d) * e) * o) * s
  flatten a b d e o s = trans (sym (*-assoc a b _)) (trans (sym (*-assoc (a * b) d _))
    (trans (sym (*-assoc ((a * b) * d) e _)) (sym (*-assoc (((a * b) * d) * e) o s))))

  unpack : ∀ a b d e o → (((a * b) * d) * e) * o ≈ a * (b * (d * (e * o)))
  unpack a b d e o = trans (*-assoc _ e o) (trans (*-assoc _ d _) (*-assoc a b _))
