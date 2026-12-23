{-# OPTIONS --safe --without-K #-}
-- CutData depends on the site masks only through the convex hulls of the points they locate.
--
-- Arithmetic.CutData.CutData P Z⁺ Z⁻ Zc K chord stores a cut X and polygons, and the hull
-- equalities f±, g±, fc, gc between the hulls of the sites of Z⁺, Z⁻, Zc and the vertex hulls
-- of the polygons. K occurs only as a parameter. Hence CutData transfers along any renaming of
-- sites (another universe P′ and other masks) that preserves the located points of the three
-- masks, and along equal chords.
module Arithmetic.CutDataTransport where

open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutData using (CutData)
open import Arithmetic.WalkTelescope using (QPlane)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; trans)

open Calc QPlane using (Conv; conv-mono)

module _ {N N′ : ℕ} {P : Fin N → Point} {P′ : Fin N′ → Point} where

  -- Located points: each mask of the source locates points that the target mask locates.
  CutData-≈ : ∀ {Z⁺ Z⁻ Zc K : Subset N} {ch : Point} {Z⁺′ Z⁻′ Zc′ K′ : Subset N′} {ch′ : Point} →
    (∀ {x} → sites P Z⁺ x → sites P′ Z⁺′ x) → (∀ {x} → sites P′ Z⁺′ x → sites P Z⁺ x) →
    (∀ {x} → sites P Z⁻ x → sites P′ Z⁻′ x) → (∀ {x} → sites P′ Z⁻′ x → sites P Z⁻ x) →
    (∀ {x} → sites P Zc x → sites P′ Zc′ x) → (∀ {x} → sites P′ Zc′ x → sites P Zc x) →
    ch ≡ ch′ → CutData P Z⁺ Z⁻ Zc K ch → CutData P′ Z⁺′ Z⁻′ Zc′ K′ ch′
  CutData-≈ a⁺ b⁺ a⁻ b⁻ ac bc e cd = record
    { X = X ; Q⁺ = Q⁺ ; Q⁻ = Q⁻ ; Qc = Qc ; q⁺ = q⁺ ; q⁻ = q⁻ ; qc = qc
    ; pc = pc ; p⁺ = p⁺ ; p⁻ = p⁻
    ; f⁺ = λ c → f⁺ (conv-mono b⁺ c) ; g⁺ = λ c → conv-mono a⁺ (g⁺ c)
    ; f⁻ = λ c → f⁻ (conv-mono b⁻ c) ; g⁻ = λ c → conv-mono a⁻ (g⁻ c)
    ; fc = λ c → fc (conv-mono bc c) ; gc = λ c → conv-mono ac (gc c)
    ; chord-eq = trans chord-eq e }
    where open CutData cd
