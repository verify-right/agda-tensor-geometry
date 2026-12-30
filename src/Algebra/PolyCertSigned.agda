{-# OPTIONS --safe --without-K #-}
-- Signed rows as a pair of natural polynomials, and the root-catalyst lower bound on a bridge.
--
-- A signed row is (A , B) : Poly n × Poly n.  Its value at ρ is ι(ev A ρ) − ι(ev B ρ) in the
-- Grothendieck ring.  The semiring R is not given a subtraction.  Evaluation commutes with ι
-- by induction on the exponent, the variable vector and the term list, using
-- `PolyCertEval.ι-nat`, `ι-*` and `ι-+`.
--
-- `PolyCertEval.bridge` exports the catalyst inequality only.  The same premises satisfy
-- `PolyCertRoot.root-catalyst-lower`.  The last row of a bridge is the unscaled ιV − ιU.
-- Source: HANDOFF-CODEX-HARD-PROBLEMS.md, implementation round, §3.
module Algebra.PolyCertSigned where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (natCast; pow; IsStrassenPreorder)
open import Algebra.PolyCertSyntax using (Poly; Mon)
open import Algebra.PolyCertSyntax as Syn using ()
open import Algebra.PolyCertEval using (Bridge; ι; natG; ι-+; ι-*; ι-nat)
open import Algebra.PolyCertRoot using (Premise; prem; sumLhs; sumRhs; root-catalyst; root-catalyst-works; root-catalyst-lower)
import Algebra.GrothendieckRing as GR
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)
open import Relation.Binary.Core using (Rel)

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (S : IsStrassenPreorder R _≲_) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  G = GR.G R
  infix 4 _≈ᴳ_
  infixl 6 _+ᴳ_
  infixl 7 _*ᴳ_
  _≈ᴳ_ = GR._≈ᴳ_ R
  _+ᴳ_ = GR._+ᴳ_ R
  _*ᴳ_ = GR._*ᴳ_ R
  -ᴳ_ = GR.-ᴳ_ R
  ≈ᴳ-refl = GR.≈ᴳ-refl R
  ≈ᴳ-trans = GR.≈ᴳ-trans R
  +ᴳ-cong = GR.+ᴳ-cong R
  *ᴳ-cong = GR.*ᴳ-cong R
  neg-cong = GR.neg-cong R
  private
    nat = natCast R
    pw = pow R

  powG : G → ℕ → G
  powG x zero = GR.1ᴳ R
  powG x (suc n) = x *ᴳ powG x n

  ι-pow : ∀ a n → powG (ι R S a) n ≈ᴳ ι R S (pw a n)
  ι-pow a zero = ≈ᴳ-refl
  ι-pow a (suc n) = ≈ᴳ-trans (*ᴳ-cong ≈ᴳ-refl (ι-pow a n)) (ι-* R S a (pw a n))

  monEvG : ∀ {n} → Mon n → Vec G n → G
  monEvG [] [] = GR.1ᴳ R
  monEvG (e ∷ es) (x ∷ xs) = powG x e *ᴳ monEvG es xs

  ι-monEv : ∀ {n} (e : Mon n) (ρ : Vec Carrier n) →
            monEvG e (Vec.map (ι R S) ρ) ≈ᴳ ι R S (Syn.monEv R e ρ)
  ι-monEv [] [] = ≈ᴳ-refl
  ι-monEv (e ∷ es) (x ∷ ρ) =
    ≈ᴳ-trans (*ᴳ-cong (ι-pow x e) (ι-monEv es ρ)) (ι-* R S (pw x e) (Syn.monEv R es ρ))

  evG : ∀ {n} → Poly n → Vec G n → G
  evG [] _ = GR.0ᴳ R
  evG ((k , e) ∷ p) ρ = natG R S k *ᴳ monEvG e ρ +ᴳ evG p ρ

  -- ev into R, then ι, agrees with ev into G along ι.
  ι-ev : ∀ {n} (p : Poly n) (ρ : Vec Carrier n) →
         evG p (Vec.map (ι R S) ρ) ≈ᴳ ι R S (Syn.ev R p ρ)
  ι-ev [] ρ = ≈ᴳ-refl
  ι-ev ((k , e) ∷ p) ρ =
    ≈ᴳ-trans (+ᴳ-cong (≈ᴳ-trans (*ᴳ-cong (ι-nat R S k) (ι-monEv e ρ))
                               (ι-* R S (nat k) (Syn.monEv R e ρ)))
                      (ι-ev p ρ))
             (ι-+ R S (nat k * Syn.monEv R e ρ) (Syn.ev R p ρ))

  -- One signed row.  Subtraction occurs only as −ᴳ on the image of ι.
  record Signed (n : ℕ) : Set where
    constructor _⊖ₚ_
    field
      pos neg : Poly n

  evSigned : ∀ {n} → Signed n → Vec Carrier n → G
  evSigned (pos ⊖ₚ neg) ρ = ι R S (Syn.ev R pos ρ) +ᴳ (-ᴳ ι R S (Syn.ev R neg ρ))

  evSigned-ι : ∀ {n} (s : Signed n) (ρ : Vec Carrier n) →
    (evG (Signed.pos s) (Vec.map (ι R S) ρ) +ᴳ (-ᴳ evG (Signed.neg s) (Vec.map (ι R S) ρ)))
      ≈ᴳ evSigned s ρ
  evSigned-ι (pos ⊖ₚ neg) ρ = +ᴳ-cong (ι-ev pos ρ) (neg-cong (ι-ev neg ρ))

  -- Lower bound for the catalyst already built by `PolyCertEval.bridge`.
  module _ {I : Set} (x : I → G) (x-ι : ∀ i → Σ Carrier (λ v → x i ≈ᴳ ι R S v))
           (zero-least : ∀ a → 0# ≲ a) {U V : Carrier} {w : ℕ}
           (B : Bridge R S x x-ι U V w) (v : ℕ)
           (U≥1 : 1# ≲ U) (V≤v : V ≲ nat v) where
    open Bridge B
    open import Relation.Binary.Reasoning.Setoid setoid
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

    bridge-lower : 1 ℕ.≤ zB → 1# ≲ root-catalyst R S zero-least H U V w zB v ps U≥1 sumR≲ V≤v eqRoot
    bridge-lower = root-catalyst-lower R S zero-least H U V w zB v ps U≥1 sumR≲ V≤v eqRoot
