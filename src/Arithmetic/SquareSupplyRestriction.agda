{-# OPTIONS --safe --without-K #-}
-- Restriction witness for the source tensor of Eto's Theorem 7.8.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, paragraph "The source", p. 33,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
-- The input carries T_C and one wire label at O for each vertex. Its entry is
-- SquareWireSupply.source-entry. The output is SquareSupplyTensor.At.S, whose
-- centre index is the packed pair (ℓ₀, m₀). SquareWireSupply.supply identifies
-- the contracted entry with S.
--
-- Tensor.Restriction.Restricts asks for one matrix per leg, and both tensors
-- have five legs. The four vertex matrices are identities on Fin (q · L).
-- delta-left selects the whole packed index. The centre matrix reads one index
-- of Fin (((L · L) · L) · L). Data.Fin.Base.combine puts the earlier factor
-- first, so the order is (o, o′, p, p′), the wires toward (a, a′, b, b′).
-- SquareWireSupply.restrictO sums Σ_o Σ_p Σ_o′ Σ_p′. ∑-comm exchanges the two
-- middle sums. This is the restriction, not the contraction of the five output
-- matrices.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareSupplyRestriction {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
  using (Carrier; _≈_; _*_; refl; reflexive; sym; trans; *-congˡ; *-assoc; setoid; semiring)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _ℕ*_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; cong; cong₂)
open import Relation.Binary.Reasoning.Setoid setoid
open import Tensor.Finite R
  using (Tensor; Maps; Matrix; []; _∷_; act; _≈ᵗ_; I; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; delta-left)
open import Tensor.Restriction R using (Restricts; restricts)
open import Matrix.Kronecker R using (sum-combine)
open import Arithmetic.SquareWireProjection semiring using () renaming (centre to P)
open import Arithmetic.SquareWireSupply semiring using (source-entry; restrictO; supply)
import Arithmetic.SquareSupplyTensor R as SupplyTensor

module At (q L : ℕ) where

  open SupplyTensor.At q L using (S; primary; node; ℓ-part; m-part)

  vertex : ℕ
  vertex = q ℕ* L

  -- Left-associated product. The factors are the wires toward a, a′, b, b′.
  wires : ℕ
  wires = L ℕ* L ℕ* L ℕ* L

  o-part : Fin wires → Fin L
  o-part w = proj₁ (remQuot {L} L (proj₁ (remQuot {L ℕ* L} L (proj₁ (remQuot {L ℕ* L ℕ* L} L w)))))

  o′-part : Fin wires → Fin L
  o′-part w = proj₂ (remQuot {L} L (proj₁ (remQuot {L ℕ* L} L (proj₁ (remQuot {L ℕ* L ℕ* L} L w)))))

  p-part : Fin wires → Fin L
  p-part w = proj₂ (remQuot {L ℕ* L} L (proj₁ (remQuot {L ℕ* L ℕ* L} L w)))

  p′-part : Fin wires → Fin L
  p′-part w = proj₂ (remQuot {L ℕ* L ℕ* L} L w)

  -- T_C ⊗ four wires. The last leg is (o, o′, p, p′).
  source : Matrix q q → Tensor (vertex ∷ vertex ∷ vertex ∷ vertex ∷ wires ∷ [])
  source C (a , a′ , b , b′ , w , tt) =
    source-entry C (primary a) (primary a′) (primary b) (primary b′)
                   (node a) (node a′) (node b) (node b′)
                   (o-part w) (o′-part w) (p-part w) (p′-part w)

  -- M (ℓ₀, m₀) (o, o′, p, p′) = P ℓ₀ m₀ o p · P o p o′ p′.
  selector : Matrix (L ℕ* L) wires
  selector out w =
    P (ℓ-part out) (m-part out) (o-part w) (p-part w)
    * P (o-part w) (p-part w) (o′-part w) (p′-part w)

  maps : Maps (vertex ∷ vertex ∷ vertex ∷ vertex ∷ L ℕ* L ∷ [])
              (vertex ∷ vertex ∷ vertex ∷ vertex ∷ wires ∷ [])
  maps = I ∷ I ∷ I ∷ I ∷ selector ∷ []

  private

    pack : Fin L → Fin L → Fin L → Fin L → Fin wires
    pack o o′ p p′ = combine (combine (combine o o′) p) p′

    o-pack : ∀ o o′ p p′ → o-part (pack o o′ p p′) ≡ o
    o-pack o o′ p p′ =
      PE.trans
        (cong (λ t → proj₁ (remQuot {L} L (proj₁ (remQuot {L ℕ* L} L (proj₁ t)))))
              (remQuot-combine {L ℕ* L ℕ* L} {L} (combine (combine o o′) p) p′))
        (PE.trans
          (cong (λ t → proj₁ (remQuot {L} L (proj₁ t)))
                (remQuot-combine {L ℕ* L} {L} (combine o o′) p))
          (cong proj₁ (remQuot-combine {L} {L} o o′)))

    o′-pack : ∀ o o′ p p′ → o′-part (pack o o′ p p′) ≡ o′
    o′-pack o o′ p p′ =
      PE.trans
        (cong (λ t → proj₂ (remQuot {L} L (proj₁ (remQuot {L ℕ* L} L (proj₁ t)))))
              (remQuot-combine {L ℕ* L ℕ* L} {L} (combine (combine o o′) p) p′))
        (PE.trans
          (cong (λ t → proj₂ (remQuot {L} L (proj₁ t)))
                (remQuot-combine {L ℕ* L} {L} (combine o o′) p))
          (cong proj₂ (remQuot-combine {L} {L} o o′)))

    p-pack : ∀ o o′ p p′ → p-part (pack o o′ p p′) ≡ p
    p-pack o o′ p p′ =
      PE.trans
        (cong (λ t → proj₂ (remQuot {L ℕ* L} L (proj₁ t)))
              (remQuot-combine {L ℕ* L ℕ* L} {L} (combine (combine o o′) p) p′))
        (cong proj₂ (remQuot-combine {L ℕ* L} {L} (combine o o′) p))

    p′-pack : ∀ o o′ p p′ → p′-part (pack o o′ p p′) ≡ p′
    p′-pack o o′ p p′ =
      cong proj₂ (remQuot-combine {L ℕ* L ℕ* L} {L} (combine (combine o o′) p) p′)

    parts-pack : ∀ o o′ p p′ →
      (o-part (pack o o′ p p′) , o′-part (pack o o′ p p′) , p-part (pack o o′ p p′) , p′-part (pack o o′ p p′))
        ≡ (o , o′ , p , p′)
    parts-pack o o′ p p′ =
      cong₂ _,_ (o-pack o o′ p p′)
        (cong₂ _,_ (o′-pack o o′ p p′)
          (cong₂ _,_ (p-pack o o′ p p′) (p′-pack o o′ p p′)))

    sum-wires : (g : Fin wires → Carrier) →
      sum {wires} g ≈
      sum {L} (λ o → sum {L} (λ o′ → sum {L} (λ p → sum {L} (λ p′ → g (pack o o′ p p′)))))
    sum-wires g =
      trans (sum-combine (L ℕ* L ℕ* L) {L} g)
        (trans (sum-combine (L ℕ* L) {L} (λ xyz → sum {L} (λ p′ → g (combine xyz p′))))
               (sum-combine L {L} (λ xy → sum {L} (λ p → sum {L} (λ p′ → g (combine (combine xy p) p′))))))

    -- Fin order (o, o′, p, p′) against restrictO's order (o, p, o′, p′).
    swap-middle : (h : Fin L → Fin L → Fin L → Fin L → Carrier) →
      sum {L} (λ o → sum {L} (λ o′ → sum {L} (λ p → sum {L} (λ p′ → h o o′ p p′)))) ≈
      sum {L} (λ o → sum {L} (λ p → sum {L} (λ o′ → sum {L} (λ p′ → h o o′ p p′))))
    swap-middle h =
      sum-cong-≋ {L} (λ o → ∑-comm {L} {L} (λ o′ p → sum {L} (λ p′ → h o o′ p p′)))

    pull : ∀ {n} (c : Carrier) (k : Fin n → Carrier) →
      sum {n} (λ i → c * k i) ≈ c * sum {n} k
    pull c k = sym (*-distribˡ-sum c k)

    pull₂ : (c : Carrier) (k : Fin L → Fin L → Carrier) →
      sum {L} (λ i → sum {L} (λ j → c * k i j)) ≈ c * sum {L} (λ i → sum {L} (λ j → k i j))
    pull₂ c k =
      trans (sum-cong-≋ {L} (λ i → pull c (k i)))
            (pull c (λ i → sum {L} (k i)))

    wire-sum : (f : Fin L → Fin L → Fin L → Fin L → Carrier) (out : Fin (L ℕ* L)) →
      sum {wires} (λ w → selector out w * f (o-part w) (o′-part w) (p-part w) (p′-part w)) ≈
      restrictO f (ℓ-part out) (m-part out)
    wire-sum f out = begin
      sum {wires} (λ w → selector out w * f (o-part w) (o′-part w) (p-part w) (p′-part w))
        ≈⟨ sum-wires (λ w → selector out w * f (o-part w) (o′-part w) (p-part w) (p′-part w)) ⟩
      sum {L} (λ o → sum {L} (λ o′ → sum {L} (λ p → sum {L} (λ p′ →
        selector out (pack o o′ p p′) *
        f (o-part (pack o o′ p p′)) (o′-part (pack o o′ p p′))
          (p-part (pack o o′ p p′)) (p′-part (pack o o′ p p′))))))
        ≈⟨ sum-cong-≋ {L} (λ o → sum-cong-≋ {L} (λ o′ → sum-cong-≋ {L} (λ p → sum-cong-≋ {L} (λ p′ →
             reflexive (on-pack o o′ p p′))))) ⟩
      sum {L} (λ o → sum {L} (λ o′ → sum {L} (λ p → sum {L} (λ p′ →
        (P ℓ₀ m₀ o p * P o p o′ p′) * f o o′ p p′))))
        ≈⟨ swap-middle (λ o o′ p p′ → (P ℓ₀ m₀ o p * P o p o′ p′) * f o o′ p p′) ⟩
      sum {L} (λ o → sum {L} (λ p → sum {L} (λ o′ → sum {L} (λ p′ →
        (P ℓ₀ m₀ o p * P o p o′ p′) * f o o′ p p′))))
        ≈⟨ sum-cong-≋ {L} (λ o → sum-cong-≋ {L} (λ p → sum-cong-≋ {L} (λ o′ → sum-cong-≋ {L} (λ p′ →
             *-assoc (P ℓ₀ m₀ o p) (P o p o′ p′) (f o o′ p p′))))) ⟩
      sum {L} (λ o → sum {L} (λ p → sum {L} (λ o′ → sum {L} (λ p′ →
        P ℓ₀ m₀ o p * (P o p o′ p′ * f o o′ p p′)))))
        ≈⟨ sum-cong-≋ {L} (λ o → sum-cong-≋ {L} (λ p →
             pull₂ (P ℓ₀ m₀ o p) (λ o′ p′ → P o p o′ p′ * f o o′ p p′))) ⟩
      restrictO f ℓ₀ m₀
      ∎
      where
      ℓ₀ = ℓ-part out
      m₀ = m-part out

      on-pack : ∀ o o′ p p′ →
        selector out (pack o o′ p p′) *
          f (o-part (pack o o′ p p′)) (o′-part (pack o o′ p p′))
            (p-part (pack o o′ p p′)) (p′-part (pack o o′ p p′))
          ≡ (P ℓ₀ m₀ o p * P o p o′ p′) * f o o′ p p′
      on-pack o o′ p p′ =
        cong (λ { (o₀ , o′₀ , p₀ , p′₀) →
                  (P ℓ₀ m₀ o₀ p₀ * P o₀ p₀ o′₀ p′₀) * f o₀ o′₀ p₀ p′₀ })
             (parts-pack o o′ p p′)

    pick₄ : ∀ {n} (a a′ b b′ : Fin n) →
      (k : Fin n → Fin n → Fin n → Fin n → Carrier) →
      sum {n} (λ ia → I a ia * sum {n} (λ ia′ → I a′ ia′ *
        sum {n} (λ ib → I b ib * sum {n} (λ ib′ → I b′ ib′ * k ia ia′ ib ib′))))
        ≈ k a a′ b b′
    pick₄ {n} a a′ b b′ k =
      trans (sum-cong-≋ {n} (λ ia → *-congˡ
        (sum-cong-≋ {n} (λ ia′ → *-congˡ
          (sum-cong-≋ {n} (λ ib → *-congˡ (delta-left b′ (k ia ia′ ib))))))))
      (trans (sum-cong-≋ {n} (λ ia → *-congˡ
        (sum-cong-≋ {n} (λ ia′ → *-congˡ (delta-left b (λ ib → k ia ia′ ib b′))))))
      (trans (sum-cong-≋ {n} (λ ia → *-congˡ (delta-left a′ (λ ia′ → k ia ia′ b b′))))
             (delta-left a (λ ia → k ia a′ b b′))))

  -- Identities on the vertices and the selector at O send the four-wire tensor to S.
  at-entry : (C : Matrix q q) → act maps (source C) ≈ᵗ S C
  at-entry C (a , a′ , b , b′ , out , tt) = begin
    act maps (source C) (a , a′ , b , b′ , out , tt)
      ≈⟨ refl ⟩
    sum {vertex} (λ ia → I a ia * sum {vertex} (λ ia′ → I a′ ia′ * sum {vertex} (λ ib →
      I b ib * sum {vertex} (λ ib′ → I b′ ib′ * sum {wires} (λ w →
        selector out w * source C (ia , ia′ , ib , ib′ , w , tt))))))
      ≈⟨ pick₄ a a′ b b′ (λ ia ia′ ib ib′ → sum {wires} (λ w →
           selector out w * source C (ia , ia′ , ib , ib′ , w , tt))) ⟩
    sum {wires} (λ w → selector out w * source C (a , a′ , b , b′ , w , tt))
      ≈⟨ wire-sum (source-entry C (primary a) (primary a′) (primary b) (primary b′)
                                 (node a) (node a′) (node b) (node b′)) out ⟩
    restrictO (source-entry C (primary a) (primary a′) (primary b) (primary b′)
                            (node a) (node a′) (node b) (node b′))
              (ℓ-part out) (m-part out)
      ≈⟨ supply C (primary a) (primary a′) (primary b) (primary b′)
                 (node a) (node a′) (node b) (node b′) (ℓ-part out) (m-part out) ⟩
    S C (a , a′ , b , b′ , out , tt)
    ∎

  supply-restricts : (C : Matrix q q) → Restricts (source C) (S C)
  supply-restricts C = restricts maps (at-entry C)
