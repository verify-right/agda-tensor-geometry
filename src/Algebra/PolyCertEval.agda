{-# OPTIONS --safe --without-K #-}
-- A cone element in the Grothendieck ring of a Strassen-preordered commutative semiring is the
-- class of a pair (L , Z) with Z ≲ L and Z ≲ ⟨z⟩.  A nonnegative multiplier is the class of
-- (H , 0).  A refutation
--     −⟨w+1⟩ ≈ P + D·(ι V − ι U)
-- therefore clears, without cancellation and without subtraction in the semiring, to
--     H·U + (Z + s) ≈ H·V + ⟨w+1⟩ + (L + s)
-- for the slack s of the Grothendieck equality.  With 1 ≲ U and V ≲ ⟨v⟩, and with Z + s bounded
-- by the Strassen axiom `bounded`, this is the hypothesis of `Algebra.PolyCertRoot.root-catalyst-works`.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, "P3 extension" (turn the root certificate into a restriction).
module Algebra.PolyCertEval where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (natCast; IsStrassenPreorder)
open import Algebra.AsymptoticComparison using (natCast-+; natCast-*)
import Algebra.GrothendieckRing as GR
open import Algebra.PolyCertRoot using (Premise; prem; sumLhs; sumRhs; root-catalyst; root-catalyst-works)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Level using (_⊔_)
open import Relation.Binary.Core using (Rel)

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (S : IsStrassenPreorder R _≲_) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  nat = natCast R
  G : Set c
  G = GR.G R
  infix 4 _≈ᴳ_
  infixl 6 _+ᴳ_
  infixl 7 _*ᴳ_
  _≈ᴳ_ = GR._≈ᴳ_ R
  _+ᴳ_ = GR._+ᴳ_ R
  _*ᴳ_ = GR._*ᴳ_ R
  -ᴳ_ = GR.-ᴳ_ R
  ι = GR.ι R
  ≈ᴳ-refl = GR.≈ᴳ-refl R
  ≈ᴳ-sym = GR.≈ᴳ-sym R
  ≈ᴳ-trans = GR.≈ᴳ-trans R
  +ᴳ-cong = GR.+ᴳ-cong R
  neg-cong = GR.neg-cong R
  *ᴳ-cong = GR.*ᴳ-cong R
  -- Image of ℕ in G, by 0ᴳ and 1ᴳ. Not natCast of the bundled Grothendieck ring.
  natG : ℕ → G
  natG zero = GR.0ᴳ R
  natG (suc n) = GR.1ᴳ R +ᴳ natG n
  open import Relation.Binary.Reasoning.Setoid setoid

  -- equality with Grothendieck witness 0#
  slack0 : ∀ {a b c′ d} → (a + d) ≈ (c′ + b) → (a , b) ≈ᴳ (c′ , d)
  slack0 h = 0# , trans (+-identityʳ _) (trans h (sym (+-identityʳ _)))

  ι-+ : ∀ a b → (ι a +ᴳ ι b) ≈ᴳ ι (a + b)
  ι-+ a b = slack0 (trans (+-identityʳ (a + b))
                     (sym (trans (+-congˡ (+-identityˡ 0#)) (+-identityʳ (a + b)))))

  ι-* : ∀ a b → (ι a *ᴳ ι b) ≈ᴳ ι (a * b)
  ι-* a b = slack0 (begin
    (a * b + 0# * 0#) + 0#      ≈⟨ +-congʳ (+-congˡ (zeroˡ 0#)) ⟩
    (a * b + 0#) + 0#           ≈⟨ +-identityʳ _ ⟩
    a * b + 0#                  ≈⟨ +-identityʳ _ ⟩
    a * b                       ≈⟨ sym (+-identityʳ (a * b)) ⟩
    a * b + 0#                  ≈⟨ +-congˡ (sym (trans (+-cong (zeroʳ a) (zeroˡ b)) (+-identityˡ 0#))) ⟩
    a * b + (a * 0# + 0# * b)   ∎)

  -- (H , 0) · (L , Z) = (H·L , H·Z)
  pair-mul : ∀ H L Z → (ι H *ᴳ (L , Z)) ≈ᴳ (H * L , H * Z)
  pair-mul H L Z = slack0 (begin
    (H * L + 0# * Z) + H * Z    ≈⟨ +-congʳ (+-congˡ (zeroˡ Z)) ⟩
    (H * L + 0#) + H * Z        ≈⟨ +-congʳ (+-identityʳ (H * L)) ⟩
    H * L + H * Z               ≈⟨ +-congˡ (sym (+-identityʳ (H * Z))) ⟩
    H * L + (H * Z + 0#)        ≈⟨ +-congˡ (+-congˡ (sym (zeroˡ L))) ⟩
    H * L + (H * Z + 0# * L)    ∎)

  -- ι a − ι b = (a , b)
  ι-sub : ∀ a b → (ι a +ᴳ (-ᴳ ι b)) ≈ᴳ (a , b)
  ι-sub a b = slack0 (trans (+-congʳ (+-identityʳ a)) (sym (+-congˡ (+-identityˡ b))))

  ι-nat : ∀ n → natG n ≈ᴳ ι (nat n)
  ι-nat zero = ≈ᴳ-refl
  ι-nat (suc n) = ≈ᴳ-trans (+ᴳ-cong ≈ᴳ-refl (ι-nat n)) (ι-+ 1# (nat n))

  private
    0≲1 : 0# ≲ 1#
    0≲1 = ≲-trans (natCast-monotone (ℕ.z≤n {1})) (≲-reflexive (+-identityʳ 1#))

    sum-bound : ∀ {a b m n} → a ≲ nat m → b ≲ nat n → (a + b) ≲ nat (m ℕ.+ n)
    sum-bound {m = m} {n} p q = ≲-trans (add-mono p q) (≲-reflexive (sym (natCast-+ R m n)))

    mul-bound : ∀ {a b m n} → a ≲ nat m → b ≲ nat n → (a * b) ≲ nat (m ℕ.* n)
    mul-bound {m = m} {n} p q = ≲-trans (mul-mono p q) (≲-reflexive (sym (natCast-* R m n)))

    rearrange : ∀ H U V L Z δ s →
      ((0# + (Z + H * U)) + s) ≈ (((L + H * V) + δ) + s) →
      (H * U + (Z + s)) ≈ ((H * V + δ) + (L + s))
    rearrange H U V L Z δ s h = begin
      H * U + (Z + s)                 ≈⟨ sym (+-assoc (H * U) Z s) ⟩
      (H * U + Z) + s                 ≈⟨ +-congʳ (+-comm (H * U) Z) ⟩
      (Z + H * U) + s                 ≈⟨ +-congʳ (sym (+-identityˡ (Z + H * U))) ⟩
      (0# + (Z + H * U)) + s          ≈⟨ h ⟩
      ((L + H * V) + δ) + s           ≈⟨ +-assoc (L + H * V) δ s ⟩
      (L + H * V) + (δ + s)           ≈⟨ +-congʳ (+-comm L (H * V)) ⟩
      (H * V + L) + (δ + s)           ≈⟨ +-assoc (H * V) L (δ + s) ⟩
      H * V + (L + (δ + s))           ≈⟨ +-congˡ (sym (+-assoc L δ s)) ⟩
      H * V + ((L + δ) + s)           ≈⟨ +-congˡ (+-congʳ (+-comm L δ)) ⟩
      H * V + ((δ + L) + s)           ≈⟨ +-congˡ (+-assoc δ L s) ⟩
      H * V + (δ + (L + s))           ≈⟨ sym (+-assoc (H * V) δ (L + s)) ⟩
      (H * V + δ) + (L + s)           ∎

  -- A cone value is a class (L , Z) in the Grothendieck ring.  The order is the Strassen
  -- preorder of R: it uses no cancellation.  The natural bound is part of that preorder.
  record Rep (g : G) : Set (c ⊔ ℓ ⊔ ℓ′) where
    constructor rep
    field
      L Z : Carrier
      z : ℕ
      Z≲L : Z ≲ L
      Z≲n : Z ≲ nat z
      eq : g ≈ᴳ (L , Z)

  module _ {I : Set} (x : I → G) (x-ι : ∀ i → Σ Carrier λ v → x i ≈ᴳ ι v) where

    -- Local cone. Not PolyCertCone on the bundled Grothendieck ring: that
    -- normalizes the ring record. ConeG is large enough to hold Rep.
    data NnG : G → ℕ → Set (c ⊔ ℓ) where
      nn-nat : ∀ k → NnG (natG k) k
      nn-var : ∀ i → NnG (x i) 1
      nn-add : ∀ {D E a b} → NnG D a → NnG E b → NnG (D +ᴳ E) (a ℕ.+ b)
      nn-mul : ∀ {D E a b} → NnG D a → NnG E b → NnG (D *ᴳ E) (a ℕ.* b)
      nn-resp : ∀ {D D′ a} → D ≈ᴳ D′ → NnG D a → NnG D′ a

    data ConeG (Γ : G → Set (c ⊔ ℓ ⊔ ℓ′)) : G → Set (c ⊔ ℓ ⊔ ℓ′) where
      row  : ∀ {g} → Γ g → ConeG Γ g
      one  : ConeG Γ (GR.1ᴳ R)
      add  : ∀ {p q} → ConeG Γ p → ConeG Γ q → ConeG Γ (p +ᴳ q)
      mulN : ∀ {D a q} → NnG D a → ConeG Γ q → ConeG Γ (D *ᴳ q)
      resp : ∀ {p q} → p ≈ᴳ q → ConeG Γ p → ConeG Γ q

    -- Nonnegative combinations have negative part 0.
    nn-slack : ∀ {D a} → NnG D a → Σ Carrier λ H → D ≈ᴳ ι H
    nn-slack (nn-nat k) = nat k , ι-nat k
    nn-slack (nn-var i) = x-ι i
    nn-slack (nn-add nD nE) =
      let H , eH = nn-slack nD
          E , eE = nn-slack nE
      in (H + E) , ≈ᴳ-trans (+ᴳ-cong eH eE) (ι-+ H E)
    nn-slack (nn-mul nD nE) =
      let H , eH = nn-slack nD
          E , eE = nn-slack nE
      in (H * E) , ≈ᴳ-trans (*ᴳ-cong eH eE) (ι-* H E)
    nn-slack (nn-resp e nD) =
      let H , eH = nn-slack nD
      in H , ≈ᴳ-trans (≈ᴳ-sym e) eH

    -- Every cone element is represented, when every row is.
    cone-rep : ∀ {Γ g} → (∀ {p} → Γ p → Rep p) → ConeG Γ g → Rep g
    cone-rep rows (row p) = rows p
    cone-rep rows one = rep 1# 0# 0 0≲1 ≲-refl ≈ᴳ-refl
    cone-rep rows (add cp cq) =
      let r1 = cone-rep rows cp
          r2 = cone-rep rows cq
      in rep (Rep.L r1 + Rep.L r2) (Rep.Z r1 + Rep.Z r2) (Rep.z r1 ℕ.+ Rep.z r2)
           (add-mono (Rep.Z≲L r1) (Rep.Z≲L r2))
           (sum-bound {m = Rep.z r1} {n = Rep.z r2} (Rep.Z≲n r1) (Rep.Z≲n r2))
           (+ᴳ-cong (Rep.eq r1) (Rep.eq r2))
    cone-rep rows (mulN nD cq) =
      let H , eD = nn-slack nD
          r = cone-rep rows cq
          h , H≲ = bounded H
      in rep (H * Rep.L r) (H * Rep.Z r) (h ℕ.* Rep.z r)
           (mul-mono ≲-refl (Rep.Z≲L r))
           (mul-bound {m = h} {n = Rep.z r} H≲ (Rep.Z≲n r))
           (≈ᴳ-trans (*ᴳ-cong eD (Rep.eq r)) (pair-mul H (Rep.L r) (Rep.Z r)))
    cone-rep rows (resp e cp) =
      let r = cone-rep rows cp
      in rep (Rep.L r) (Rep.Z r) (Rep.z r) (Rep.Z≲L r) (Rep.Z≲n r)
           (≈ᴳ-trans (≈ᴳ-sym e) (Rep.eq r))

    -- Cleared refutation of ι V − ι U.  The slack s stays on both sides.
    record Bridge (U V : Carrier) (w : ℕ) : Set (c ⊔ ℓ ⊔ ℓ′) where
      constructor bridgeOf
      field
        H L Z s : Carrier
        Z≲L : Z ≲ L
        eq : (H * U + (Z + s)) ≈ ((H * V + nat (suc w)) + (L + s))
        zB : ℕ
        Zs≲ : (Z + s) ≲ nat zB

    bridge : ∀ {Γ : G → Set (c ⊔ ℓ ⊔ ℓ′)} {P D : G} {a : ℕ} (U V : Carrier) (w : ℕ) →
             ConeG Γ P → NnG D a →
             (-ᴳ natG (suc w)) ≈ᴳ (P +ᴳ (D *ᴳ (ι V +ᴳ (-ᴳ ι U)))) →
             (∀ {p} → Γ p → Rep p) → Bridge U V w
    bridge {P = P} {D} U V w cP nD e rows =
      bridgeOf H L Z s Z≲L (rearrange H U V L Z (nat (suc w)) s s-eq) zB Zs≲
      where
        rP = cone-rep rows cP
        L = Rep.L rP
        Z = Rep.Z rP
        Z≲L = Rep.Z≲L rP
        eP = Rep.eq rP
        nι = nn-slack nD
        H = proj₁ nι
        eD = proj₂ nι
        diff≈ = ι-sub V U
        prod≈ = ≈ᴳ-trans (*ᴳ-cong eD diff≈) (pair-mul H V U)
        summed = +ᴳ-cong eP prod≈
        step = ≈ᴳ-trans (≈ᴳ-sym (neg-cong (ι-nat (suc w)))) (≈ᴳ-trans e summed)
        s = proj₁ step
        s-eq = proj₂ step
        bZs = bounded (Z + s)
        zB = proj₁ bZs
        Zs≲ = proj₂ bZs

    -- The cleared identity is the hypothesis of the root catalyst.
    module _ (zero-least : ∀ a → 0# ≲ a) {U V : Carrier} {w : ℕ} (B : Bridge U V w) (v : ℕ)
             (U≥1 : 1# ≲ U) (V≤v : V ≲ nat v) where
      open Bridge B
      private
        one-sum : ∀ x → (1# * x + 0#) ≈ x
        one-sum x = trans (+-congʳ (*-identityˡ x)) (+-identityʳ x)
        ps : List (Premise R S zero-least)
        ps = prem 1# (L + s) (Z + s) (add-mono Z≲L ≲-refl) ∷ []
        sumR≲ : sumRhs R S zero-least ps ≲ nat zB
        sumR≲ = ≲-trans (≲-reflexive (one-sum (Z + s))) Zs≲
        eqRoot : (H * U + sumRhs R S zero-least ps) ≈ ((H * V + nat (suc w)) + sumLhs R S zero-least ps)
        eqRoot = begin
          H * U + sumRhs R S zero-least ps ≈⟨ +-congˡ (one-sum (Z + s)) ⟩
          H * U + (Z + s)                   ≈⟨ eq ⟩
          (H * V + nat (suc w)) + (L + s)   ≈⟨ +-congˡ (sym (one-sum (L + s))) ⟩
          (H * V + nat (suc w)) + sumLhs R S zero-least ps ∎

      bridge-catalyst : Carrier
      bridge-catalyst = root-catalyst R S zero-least H U V w zB v ps U≥1 sumR≲ V≤v eqRoot

      bridge-works : (V * bridge-catalyst) ≲ (U * bridge-catalyst)
      bridge-works = root-catalyst-works R S zero-least H U V w zB v ps U≥1 sumR≲ V≤v eqRoot
