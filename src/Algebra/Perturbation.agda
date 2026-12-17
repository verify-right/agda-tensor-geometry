{-# OPTIONS --safe --without-K #-}
-- The basic perturbation lemma for special contractions (total-module form).
--
-- Let c be a special contraction of (M, d) onto (N, dN) with ι, π, h, let δ be an additive endomorphism of M with
-- (d + δ)² = d² (`pert`), and let S be a two-sided inverse of 1 + δh (for δh nilpotent, the finite geometric series).
-- With X = Sδ, `perturb` is a special contraction of (M, d + δ) onto (N, dN + πXι) with
--   ι′ = ι − hXι,  π′ = π − πXh,  h′ = h − hXh.
-- The ring identities are `Algebra.PerturbationAlgebra` in the endomorphism ring `Algebra.EndomorphismRing.End M`.
-- Reference: TauCeti, Algebra/Homology/Contraction/Perturbation.lean (`perturb`), revision 46e44f31436;
-- M. Crainic, On the perturbation lemma, and some of its applications, arXiv:math/0403266.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.Perturbation {a ℓa b ℓb} {M : AbelianGroup a ℓa} {N : AbelianGroup b ℓb} where

open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; SpecialContraction; hom-ε; _∘ₐ_)
import Algebra.EndomorphismRing as ER
import Algebra.PerturbationAlgebra as PA
import Algebra.GeometricInverse as GI
import Data.Nat.Base
import Data.Product.Base

private
  module M = AbelianGroup M
  module N = AbelianGroup N
  module E = ER M
  open import Algebra.Properties.AbelianGroup M using () renaming (⁻¹-∙-comm to ⁻¹-∙-commM)
  open import Algebra.Properties.Group M.group using () renaming (inverseʳ-unique to invʳM; ⁻¹-involutive to invinvM)
  open import Algebra.Properties.Group N.group using () renaming (inverseʳ-unique to invʳN)

  -- Additive maps preserve inverses.
  hom-⁻¹M : ∀ {c ℓ} {A : AbelianGroup c ℓ} (f : AddMap A M) x → f ⟨$⟩ (AbelianGroup._⁻¹ A x) M.≈ (f ⟨$⟩ x) M.⁻¹
  hom-⁻¹M {A = A} f x = invʳM (f ⟨$⟩ x) (f ⟨$⟩ (AbelianGroup._⁻¹ A x))
    (M.trans (M.sym (AddMap.hom f x _)) (M.trans (AddMap.cong f (AbelianGroup.inverseʳ A x)) (hom-ε f)))

  hom-⁻¹N : ∀ {c ℓ} {A : AbelianGroup c ℓ} (f : AddMap A N) x → f ⟨$⟩ (AbelianGroup._⁻¹ A x) N.≈ (f ⟨$⟩ x) N.⁻¹
  hom-⁻¹N {A = A} f x = invʳN (f ⟨$⟩ x) (f ⟨$⟩ (AbelianGroup._⁻¹ A x))
    (N.trans (N.sym (AddMap.hom f x _)) (N.trans (AddMap.cong f (AbelianGroup.inverseʳ A x)) (hom-ε f)))

module _ {d : AddMap M M} {dN : AddMap N N} (c : SpecialContraction M N d dN)
         (δ S : AddMap M M)
         (pert : E._≈E_ (((d E.*E δ) E.+E (δ E.*E d)) E.+E (δ E.*E δ)) E.0E)
         (Sl : E._≈E_ (S E.*E (E.1E E.+E (δ E.*E SpecialContraction.h c))) E.1E)
         (Sr : E._≈E_ ((E.1E E.+E (δ E.*E SpecialContraction.h c)) E.*E S) E.1E) where
  private
    module C = SpecialContraction c
    module EN = ER N
    h = C.h
    module A = PA.Laws E.End d δ h S pert Sl Sr
    open import Algebra.Bundles using (Ring)
    module R = Ring E.End
    _$_ : ∀ {x y ℓx ℓy} {X : AbelianGroup x ℓx} {Y : AbelianGroup y ℓy} → AddMap X Y → AbelianGroup.Carrier X → AbelianGroup.Carrier Y
    f $ x = f ⟨$⟩ x
    infixr 20 _$_

    X = A.X
    e = A.e
    oneMinusHX oneMinusXH : AddMap M M
    oneMinusHX = R._-_ R.1# (h R.* X)
    oneMinusXH = R._-_ R.1# (X R.* h)

    -- ι π = e pointwise.
    ιπe : ∀ z → C.ι $ C.π $ z M.≈ e $ z
    ιπe z = M.trans (M.sym (M.identityʳ _)) (M.trans (M.∙-congˡ (M.sym (M.inverseʳ ((d $ h $ z) M.∙ (h $ d $ z)))))
      (M.trans (M.sym (M.assoc _ _ _)) (M.trans (M.∙-congʳ (C.ιπ z)) (M.sym (⁻¹-∙-commM′ z)))))
      where
      ⁻¹-∙-commM′ : ∀ z → (z M.∙ (d $ h $ z) M.⁻¹) M.∙ (h $ d $ z) M.⁻¹ M.≈ z M.∙ ((d $ h $ z) M.∙ (h $ d $ z)) M.⁻¹
      ⁻¹-∙-commM′ z = M.trans (M.assoc _ _ _) (M.∙-congˡ (⁻¹-∙-commM _ _))

  d′ : AddMap M M
  d′ = d E.+E δ

  ι′ : AddMap N M
  ι′ = oneMinusHX ∘ₐ C.ι

  π′ : AddMap M N
  π′ = C.π ∘ₐ oneMinusXH

  h′ : AddMap M M
  h′ = A.k

  dN′ : AddMap N N
  dN′ = dN EN.+E (C.π ∘ₐ (X ∘ₐ C.ι))

  private
    ε⁻¹ : M.ε M.⁻¹ M.≈ M.ε
    ε⁻¹ = Algebra.Properties.Group.ε⁻¹≈ε M.group
      where import Algebra.Properties.Group
    ε⁻¹N : N.ε N.⁻¹ N.≈ N.ε
    ε⁻¹N = Algebra.Properties.Group.ε⁻¹≈ε N.group
      where import Algebra.Properties.Group

    -- x ∙ y⁻¹ ≈ x when y ≈ ε.
    drop : ∀ {x y} → y M.≈ M.ε → x M.∙ y M.⁻¹ M.≈ x
    drop e = M.trans (M.∙-congˡ (M.trans (M.⁻¹-cong e) ε⁻¹)) (M.identityʳ _)

    -- k z = h ((1 − Xh) z).
    k≈ : ∀ z → h′ $ z M.≈ h $ (oneMinusXH $ z)
    k≈ z = M.sym (M.trans (AddMap.hom h _ _) (M.∙-congˡ (hom-⁻¹M h _)))

    -- (1 − Xh) fixes the image of h.
    fix-h : ∀ w → oneMinusXH $ (h $ w) M.≈ h $ w
    fix-h w = drop (M.trans (AddMap.cong X (C.hh w)) (hom-ε X))

    -- h vanishes on the image of ι′.
    hι′ : ∀ y → h $ (oneMinusHX $ (C.ι $ y)) M.≈ M.ε
    hι′ y = M.trans (AddMap.hom h _ _) (M.trans (M.∙-cong (C.hι y) (M.trans (hom-⁻¹M h _) (M.trans (M.⁻¹-cong (C.hh _)) ε⁻¹))) (M.identityˡ M.ε))

  perturb : SpecialContraction M N d′ dN′
  perturb = record
    { ι = ι′ ; π = π′ ; h = h′
    ; ι-d = λ y → M.trans (A.incl-commute (C.ι $ y))
        (AddMap.cong oneMinusHX (M.sym (M.trans (AddMap.hom C.ι _ _) (M.∙-cong (M.sym (C.ι-d y)) (ιπe _)))))
    ; π-d = λ x → N.trans (AddMap.cong C.π (A.proj-commute x))
        (N.trans (AddMap.hom C.π _ _) (N.∙-cong (C.π-d _) (AddMap.cong C.π (AddMap.cong X (M.sym (ιπe _))))))
    ; πι = λ y → N.trans (AddMap.cong C.π (drop (M.trans (AddMap.cong X (hι′ y)) (hom-ε X))))
        (N.trans (AddMap.hom C.π _ _) (N.trans (N.∙-cong (C.πι y) (N.trans (hom-⁻¹N C.π _) (N.trans (N.⁻¹-cong (C.πh _)) ε⁻¹N))) (N.identityʳ y)))
    ; ιπ = λ x → M.trans (M.∙-congʳ (AddMap.cong oneMinusHX (ιπe _))) (A.homotopy-identity x)
    ; hι = λ y → M.trans (M.∙-cong (hι′ y) (M.trans (M.⁻¹-cong (M.trans (AddMap.cong h (M.trans (AddMap.cong X (hι′ y)) (hom-ε X))) (hom-ε h))) ε⁻¹))
                         (M.identityˡ M.ε)
    ; πh = λ x → N.trans (AddMap.cong C.π (M.trans (AddMap.cong oneMinusXH (k≈ x)) (fix-h _))) (C.πh _)
    ; hh = λ x → M.trans (k≈ (h′ $ x)) (M.trans (AddMap.cong h (M.trans (AddMap.cong oneMinusXH (k≈ x)) (fix-h _))) (C.hh _)) }

-- The finite perturbation lemma: a nilpotence bound (δh)ⁿ = 0 supplies the inverse of 1 + δh (geometric series).
module Nilpotent {d : AddMap M M} {dN : AddMap N N} (c : SpecialContraction M N d dN) (δ : AddMap M M)
    (pert : E._≈E_ (((d E.*E δ) E.+E (δ E.*E d)) E.+E (δ E.*E δ)) E.0E)
    (n : Data.Nat.Base.ℕ) (nil : E._≈E_ (GI.q E.End (δ E.*E SpecialContraction.h c) n) E.0E) where
  private
    δh = δ E.*E SpecialContraction.h c
    inv = GI.inverse E.End δh n nil

  S : AddMap M M
  S = GI.G E.End δh n

  perturbed : SpecialContraction M N (d E.+E δ) (dN′ c δ S pert (Data.Product.Base.proj₂ inv) (Data.Product.Base.proj₁ inv))
  perturbed = perturb c δ S pert (Data.Product.Base.proj₂ inv) (Data.Product.Base.proj₁ inv)
