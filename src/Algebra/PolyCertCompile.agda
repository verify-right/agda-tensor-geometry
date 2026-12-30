{-# OPTIONS --safe --without-K #-}
-- Compiling a polynomial into an interval expression preserves its
-- semiring evaluation, also after mapping to the Grothendieck ring.
module Algebra.PolyCertCompile where

open import Algebra.Bundles using (CommutativeSemiring; CommutativeRing)
open import Algebra.StrassenPreorder using (natCast; pow; IsStrassenPreorder)
open import Algebra.PolyCertInterval using (Expr; var; lit; _⊞_; _⊠_; power; mixed; compile)
import Algebra.PolyCertSyntax as Syn
import Algebra.PolyCertEval as E
import Algebra.GrothendieckRing as GR
open import Algebra.PolyCertRing using (completion)
open import Data.Nat.Base using (ℕ; suc) renaming (zero to z)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Relation.Binary.Core using (Rel)

module _ {c ℓ} (R : CommutativeSemiring c ℓ) {I : Set}
         (x : I → CommutativeSemiring.Carrier R) where
  open CommutativeSemiring R

  val : Expr I → Carrier
  val (var i) = x i
  val (lit k) = natCast R k
  val (p ⊞ q) = val p + val q
  val (p ⊠ q) = val p * val q

  private
    val-power : ∀ i e → val (power i e) ≈ pow R (x i) e
    val-power i z = +-identityʳ 1#
    val-power i (suc e) = *-cong refl (val-power i e)

    val-mixed : ∀ {n} (e : Syn.Mon n) (is : Vec I n) →
      val (mixed e is) ≈ Syn.monEv R e (map x is)
    val-mixed [] [] = +-identityʳ 1#
    val-mixed (e ∷ es) (i ∷ is) = *-cong (val-power i e) (val-mixed es is)

  val-compile : ∀ {n} (p : Syn.Poly n) (is : Vec I n) →
    val (compile p is) ≈ Syn.ev R p (map x is)
  val-compile [] is = refl
  val-compile ((k , e) ∷ p) is = +-cong (*-cong refl (val-mixed e is)) (val-compile p is)

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ)
         {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′} (S : IsStrassenPreorder R _≲_)
         {I : Set} (x : I → CommutativeSemiring.Carrier R) where
  private
    G = CommutativeRing.commutativeSemiring (completion R)
    emb = GR.ι R
    infix 4 _≈ᴳ_
    _≈ᴳ_ = GR._≈ᴳ_ R

    nat-agrees : ∀ k → natCast G k ≈ᴳ E.natG R S k
    nat-agrees z = GR.≈ᴳ-refl R
    nat-agrees (suc k) = GR.+ᴳ-cong R (GR.≈ᴳ-refl R) (nat-agrees k)

  ι-val : ∀ e → val G (λ i → emb (x i)) e ≈ᴳ emb (val R x e)
  ι-val (var i) = GR.≈ᴳ-refl R
  ι-val (lit k) = GR.≈ᴳ-trans R (nat-agrees k) (E.ι-nat R S k)
  ι-val (p ⊞ q) = GR.≈ᴳ-trans R (GR.+ᴳ-cong R (ι-val p) (ι-val q))
    (E.ι-+ R S (val R x p) (val R x q))
  ι-val (p ⊠ q) = GR.≈ᴳ-trans R (GR.*ᴳ-cong R (ι-val p) (ι-val q))
    (E.ι-* R S (val R x p) (val R x q))

  ι-compile : ∀ {n} (p : Syn.Poly n) (is : Vec I n) →
    val G (λ i → emb (x i)) (compile p is) ≈ᴳ emb (Syn.ev R p (map x is))
  ι-compile p is = GR.≈ᴳ-trans R (ι-val (compile p is))
    (E.slack0 R S (CommutativeSemiring.+-congʳ R (val-compile R x p is)))
