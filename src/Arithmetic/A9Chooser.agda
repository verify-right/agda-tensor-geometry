{-# OPTIONS --safe --without-K #-}
-- Chooser for the Lemma A.9 cut tree: a finite list either has no A.9 node or a node is returned.
-- With `leaf-classification`, a list that is not a leaf (collinear or at most three points)
-- yields p, q, a, b ∈ Z with p ≠ q, orient p q a > 0 and orient p q b < 0.
module Arithmetic.A9Chooser where

open import Arithmetic.A9LeafClassification
open import Arithmetic.A9Node using (NoNode; Leaf)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Orientation using (orient)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_; ∃)
import Data.Product.Properties as Prod
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (_×-dec_; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_)

NodeCond : Point → Point → Point → Point → Set
NodeCond p q a b = (p ≡ q → ⊥) × 0ℚ <ℚ orient p q a × orient p q b <ℚ 0ℚ

nodeCond? : ∀ p q a b → Dec (NodeCond p q a b)
nodeCond? p q a b = ¬? (Prod.≡-dec Q._≟_ Q._≟_ p q) ×-dec ((0ℚ Q.<? orient p q a) ×-dec (orient p q b Q.<? 0ℚ))

-- A node of Z: points p ≠ q of Z with points of Z strictly on both sides of their line.
Node : List Point → Set
Node Z = ∃ λ p → ∃ λ q → ∃ λ a → ∃ λ b → p ∈ Z × q ∈ Z × a ∈ Z × b ∈ Z × NodeCond p q a b

private
  toDec : ∀ {P : Point → Set} {Z} → ∀∈ P Z ⊎ ∃ (λ x → x ∈ Z × ¬ P x) → Dec (∀∈ P Z)
  toDec (inj₁ f) = yes f
  toDec (inj₂ (x , m , n)) = no λ f → n (f m)

  D3 : ∀ Z p q a → Dec (∀∈ (λ b → ¬ NodeCond p q a b) Z)
  D3 Z p q a = toDec (dec∀∈ (λ b → ¬? (nodeCond? p q a b)) Z)
  D2 : ∀ Z p q → Dec (∀∈ (λ a → ∀∈ (λ b → ¬ NodeCond p q a b) Z) Z)
  D2 Z p q = toDec (dec∀∈ (D3 Z p q) Z)
  D1 : ∀ Z p → Dec (∀∈ (λ q → ∀∈ (λ a → ∀∈ (λ b → ¬ NodeCond p q a b) Z) Z) Z)
  D1 Z p = toDec (dec∀∈ (D2 Z p) Z)

  dne : ∀ {P : Set} → Dec P → ¬ ¬ P → P
  dne (yes p) _ = p
  dne (no ¬p) n = ⊥-elim (n ¬p)

  find : ∀ Z p → p ∈ Z → ¬ ∀∈ (λ q → ∀∈ (λ a → ∀∈ (λ b → ¬ NodeCond p q a b) Z) Z) Z → Node Z
  find Z p p∈ n with dec∀∈ (D2 Z p) Z
  ... | inj₁ f = ⊥-elim (n f)
  ... | inj₂ (q , q∈ , m) with dec∀∈ (D3 Z p q) Z
  ...   | inj₁ f = ⊥-elim (m f)
  ...   | inj₂ (a , a∈ , k) with dec∀∈ (λ b → ¬? (nodeCond? p q a b)) Z
  ...     | inj₁ f = ⊥-elim (k f)
  ...     | inj₂ (b , b∈ , j) = p , q , a , b , p∈ , q∈ , a∈ , b∈ , dne (nodeCond? p q a b) j

node-dec : ∀ Z → NoNode Z ⊎ Node Z
node-dec Z with dec∀∈ (D1 Z) Z
... | inj₁ f = inj₁ (λ {p} {q} {a} {b} p∈ q∈ a∈ b∈ p≢q a⁺ b⁻ → f p∈ q∈ a∈ b∈ (p≢q , a⁺ , b⁻))
... | inj₂ (p , p∈ , n) = inj₂ (find Z p p∈ n)

-- Chooser: a nonempty list that is not a leaf has a node.
chooser : ∀ {Z x} → x ∈ Z → ¬ Leaf Z → Node Z
chooser {Z} x∈ nl with node-dec Z
... | inj₁ nn = ⊥-elim (nl (leaf-classification x∈ nn))
... | inj₂ n = n
