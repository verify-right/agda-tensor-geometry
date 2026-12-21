{-# OPTIONS --safe --without-K #-}
-- The five-leg input tensor S of Eto's Theorem 7.8.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, paragraph "The source", pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
-- With Q = Fin q and wires of length L, S has legs a, a′, b, b′, O. A vertex index is a
-- pair (primary label, node label) in Fin q × Fin L, packed by Data.Fin.Base.combine
-- with the primary index first and decoded by remQuot. The centre index is a pair in
-- Fin L × Fin L packed the same way, so O has dimension L · L. The four vertex
-- dimensions are q · L. The parameters q and L are those of module `At`: a product
-- dimension does not determine its factors.
--
-- The entry is SquareWireSupply.supply-entry on the decoded components:
--   T_C(h, h′, k, k′) · δ(ℓ, ℓ₀) · δ(ℓ′, ℓ₀) · δ(m, m₀) · δ(m′, m₀),
-- where T_C is SquareStar.centre. Shared node labels and matching primary labels,
-- h = h′, k = k′, ℓ = ℓ′ = ℓ₀ and m = m′ = m₀, give C(h, k). A mismatch of either
-- primary pair gives 0#. The restriction that produces supply-entry from the four
-- wire labels at O is SquareWireSupply.supply; it is not repeated. The diagonal and
-- off-diagonal identity entries are SquareStar.I-diag and I-off. The primary zeros
-- are SquareOffDiagonal.supply-off-left and supply-off-right.
--
-- Packaging of the source entry on the product alphabet. The coefficient arithmetic
-- is the centre of SquareStar together with the four wire deltas in supply-entry.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareSupplyTensor {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
  using (Carrier; _≈_; _*_; 0#; 1#; refl; reflexive; trans; *-cong; *-identityˡ; *-identityʳ; semiring)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _ℕ*_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as PE
open PE using (_≡_; _≢_) renaming (refl to ≡-refl)
open import Matrix.Base semiring using (Matrix; I)
open import Tensor.Finite R using (Tensor)
open import Arithmetic.SquareStar semiring using (I-diag)
open import Arithmetic.SquareWireSupply semiring using (supply-entry)
open import Arithmetic.SquareOffDiagonal semiring using (supply-off-left; supply-off-right)

-- Shared node labels and matching primary labels give the centre weight.
supply-matched : ∀ {q L} (C : Matrix q q)
  {h h′ k k′ : Fin q} {ℓ₁ ℓ′ m m′ ℓ₀ m₀ : Fin L} →
  h ≡ h′ → k ≡ k′ → ℓ₁ ≡ ℓ₀ → ℓ′ ≡ ℓ₀ → m ≡ m₀ → m′ ≡ m₀ →
  supply-entry C h h′ k k′ ℓ₁ ℓ′ m m′ ℓ₀ m₀ ≈ C h k
supply-matched C {h} {k = k} {ℓ₀ = ℓ₀} {m₀ = m₀}
  ≡-refl ≡-refl ≡-refl ≡-refl ≡-refl ≡-refl =
  trans (*-cong centre-one node-one) (*-identityʳ _)
  where
  centre-one : I h h * (I k k * C h k) ≈ C h k
  centre-one =
    trans (*-cong (I-diag h) (trans (*-cong (I-diag k) refl) (*-identityˡ _))) (*-identityˡ _)

  node-one : (I ℓ₀ ℓ₀ * I ℓ₀ ℓ₀) * (I m₀ m₀ * I m₀ m₀) ≈ 1#
  node-one =
    trans (*-cong
            (trans (*-cong (I-diag ℓ₀) (I-diag ℓ₀)) (*-identityˡ _))
            (trans (*-cong (I-diag m₀) (I-diag m₀)) (*-identityˡ _)))
          (*-identityˡ _)

module At (q L : ℕ) where

  -- Primary label and node label of a packed vertex index.
  primary : Fin (q ℕ* L) → Fin q
  primary i = proj₁ (remQuot {q} L i)

  node : Fin (q ℕ* L) → Fin L
  node i = proj₂ (remQuot {q} L i)

  -- The two components of a packed centre index (ℓ₀, m₀).
  ℓ-part : Fin (L ℕ* L) → Fin L
  ℓ-part o = proj₁ (remQuot {L} L o)

  m-part : Fin (L ℕ* L) → Fin L
  m-part o = proj₂ (remQuot {L} L o)

  -- Legs a, a′, b, b′, O.
  S : Matrix q q → Tensor (q ℕ* L ∷ q ℕ* L ∷ q ℕ* L ∷ q ℕ* L ∷ L ℕ* L ∷ [])
  S C (a , a′ , b , b′ , o , tt) =
    supply-entry C (primary a) (primary a′) (primary b) (primary b′)
                   (node a) (node a′) (node b) (node b′)
                   (ℓ-part o) (m-part o)

  -- Reading S and decoding the five indices recovers supply-entry.
  decoded : (C : Matrix q q) (a a′ b b′ : Fin (q ℕ* L)) (o : Fin (L ℕ* L)) →
    S C (a , a′ , b , b′ , o , tt) ≈
    supply-entry C (primary a) (primary a′) (primary b) (primary b′)
                   (node a) (node a′) (node b) (node b′)
                   (ℓ-part o) (m-part o)
  decoded C a a′ b b′ o = refl

  -- `combine` puts the primary index first, so decoding inverts it.
  primary-combine : (h : Fin q) (ℓ : Fin L) → primary (combine h ℓ) ≡ h
  primary-combine h ℓ = PE.cong proj₁ (remQuot-combine {q} {L} h ℓ)

  node-combine : (h : Fin q) (ℓ : Fin L) → node (combine h ℓ) ≡ ℓ
  node-combine h ℓ = PE.cong proj₂ (remQuot-combine {q} {L} h ℓ)

  ℓ-combine : (ℓ m : Fin L) → ℓ-part (combine ℓ m) ≡ ℓ
  ℓ-combine ℓ m = PE.cong proj₁ (remQuot-combine {L} {L} ℓ m)

  m-combine : (ℓ m : Fin L) → m-part (combine ℓ m) ≡ m
  m-combine ℓ m = PE.cong proj₂ (remQuot-combine {L} {L} ℓ m)

  -- Packing the components and reading S recovers supply-entry.
  combine-eq : (C : Matrix q q) (h h′ k k′ : Fin q) (ℓ₁ ℓ′ m m′ ℓ₀ m₀ : Fin L) →
    S C (combine h ℓ₁ , combine h′ ℓ′ , combine k m , combine k′ m′ , combine ℓ₀ m₀ , tt) ≈
    supply-entry C h h′ k k′ ℓ₁ ℓ′ m m′ ℓ₀ m₀
  combine-eq C h h′ k k′ ℓ₁ ℓ′ m m′ ℓ₀ m₀ = reflexive (PE.cong read packed)
    where
    read : Fin q × Fin q × Fin q × Fin q × Fin L × Fin L × Fin L × Fin L × Fin L × Fin L → Carrier
    read (h₀ , h₁ , k₀ , k₁ , ℓa , ℓb , ma , mb , ℓc , mc) =
      supply-entry C h₀ h₁ k₀ k₁ ℓa ℓb ma mb ℓc mc

    packed : (primary (combine h ℓ₁) , primary (combine h′ ℓ′) , primary (combine k m) , primary (combine k′ m′)
             , node (combine h ℓ₁) , node (combine h′ ℓ′) , node (combine k m) , node (combine k′ m′)
             , ℓ-part (combine ℓ₀ m₀) , m-part (combine ℓ₀ m₀))
           ≡ (h , h′ , k , k′ , ℓ₁ , ℓ′ , m , m′ , ℓ₀ , m₀)
    packed = PE.cong₂ _,_ (primary-combine h ℓ₁) (PE.cong₂ _,_ (primary-combine h′ ℓ′)
           (PE.cong₂ _,_ (primary-combine k m) (PE.cong₂ _,_ (primary-combine k′ m′)
           (PE.cong₂ _,_ (node-combine h ℓ₁) (PE.cong₂ _,_ (node-combine h′ ℓ′)
           (PE.cong₂ _,_ (node-combine k m) (PE.cong₂ _,_ (node-combine k′ m′)
           (PE.cong₂ _,_ (ℓ-combine ℓ₀ m₀) (m-combine ℓ₀ m₀)))))))))

  matched : (C : Matrix q q) {h h′ k k′ : Fin q} {ℓ₁ ℓ′ m m′ ℓ₀ m₀ : Fin L} →
    h ≡ h′ → k ≡ k′ → ℓ₁ ≡ ℓ₀ → ℓ′ ≡ ℓ₀ → m ≡ m₀ → m′ ≡ m₀ →
    S C (combine h ℓ₁ , combine h′ ℓ′ , combine k m , combine k′ m′ , combine ℓ₀ m₀ , tt) ≈ C h k
  matched C {h} {h′} {k} {k′} {ℓ₁} {ℓ′} {m} {m′} {ℓ₀} {m₀} h≡ k≡ ℓ≡ ℓ′≡ m≡ m′≡ =
    trans (combine-eq C h h′ k k′ ℓ₁ ℓ′ m m′ ℓ₀ m₀)
          (supply-matched C h≡ k≡ ℓ≡ ℓ′≡ m≡ m′≡)

  -- Either primary mismatch gives zero, for arbitrary node labels.
  off : (C : Matrix q q) {h h′ k k′ : Fin q} (ℓ₁ ℓ′ m m′ ℓ₀ m₀ : Fin L) → h ≢ h′ ⊎ k ≢ k′ →
    S C (combine h ℓ₁ , combine h′ ℓ′ , combine k m , combine k′ m′ , combine ℓ₀ m₀ , tt) ≈ 0#
  off C {h} {h′} {k} {k′} ℓ₁ ℓ′ m m′ ℓ₀ m₀ (inj₁ h≢) =
    trans (combine-eq C h h′ k k′ ℓ₁ ℓ′ m m′ ℓ₀ m₀)
          (supply-off-left C h≢ k k′ ℓ₁ ℓ′ m m′ ℓ₀ m₀)
  off C {h} {h′} {k} {k′} ℓ₁ ℓ′ m m′ ℓ₀ m₀ (inj₂ k≢) =
    trans (combine-eq C h h′ k k′ ℓ₁ ℓ′ m m′ ℓ₀ m₀)
          (supply-off-right C h h′ k≢ ℓ₁ ℓ′ m m′ ℓ₀ m₀)
