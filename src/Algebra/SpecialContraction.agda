{-# OPTIONS --safe --without-K #-}
-- Special contractions of differential abelian groups (total-module form).
--
-- A special contraction of (M, dM) onto (N, dN): additive maps ι : N → M, π : M → N, h : M → M with
--   dM ι = ι dN,   π dM = dN π,   π ι = 1,   ι π = 1 − (dM h + h dM),   h ι = 0,   π h = 0,   h h = 0.
-- `refl`: the identity contraction (h = 0). `dN²`: dN dN = π dM dM ι, so dM² = 0 ⇒ dN² = 0.
-- `Compose.composite`: contractions of M onto N and of N onto P give one of M onto P with h = h₁ + ι₁ h₂ π₁.
-- Same notion as `LinearSpecialContraction` in TauCeti (TauCeti/Algebra/Homology/Contraction/Linear/Basic.lean,
-- revision 46e44f31436); here stated for setoid abelian groups and proved directly.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.SpecialContraction where

open import Level using (_⊔_)
open import Algebra.Properties.AbelianGroup using (⁻¹-∙-comm)

record AddMap {a ℓa b ℓb} (M : AbelianGroup a ℓa) (N : AbelianGroup b ℓb) : Set (a ⊔ ℓa ⊔ b ⊔ ℓb) where
  private
    module M = AbelianGroup M
    module N = AbelianGroup N
  field
    _⟨$⟩_ : M.Carrier → N.Carrier
    cong : ∀ {x y} → x M.≈ y → _⟨$⟩_ x N.≈ _⟨$⟩_ y
    hom : ∀ x y → _⟨$⟩_ (x M.∙ y) N.≈ (_⟨$⟩_ x N.∙ _⟨$⟩_ y)
open AddMap public using (_⟨$⟩_)

module _ {a ℓa b ℓb} {M : AbelianGroup a ℓa} {N : AbelianGroup b ℓb} where
  private
    module M = AbelianGroup M
    module N = AbelianGroup N
    open import Algebra.Properties.Group N.group using (identityˡ-unique)

  -- An additive map preserves 0 and inverses.
  hom-ε : (f : AddMap M N) → f ⟨$⟩ M.ε N.≈ N.ε
  hom-ε f = identityˡ-unique (f ⟨$⟩ M.ε) (f ⟨$⟩ M.ε) (N.sym (N.trans (AddMap.cong f (M.sym (M.identityˡ M.ε))) (AddMap.hom f M.ε M.ε)))

record SpecialContraction {a ℓa b ℓb} (M : AbelianGroup a ℓa) (N : AbelianGroup b ℓb)
    (dM : AddMap M M) (dN : AddMap N N) : Set (a ⊔ ℓa ⊔ b ⊔ ℓb) where
  private
    module M = AbelianGroup M
    module N = AbelianGroup N
  field
    ι : AddMap N M
    π : AddMap M N
    h : AddMap M M
    ι-d : ∀ y → dM ⟨$⟩ (ι ⟨$⟩ y) M.≈ ι ⟨$⟩ (dN ⟨$⟩ y)
    π-d : ∀ x → π ⟨$⟩ (dM ⟨$⟩ x) N.≈ dN ⟨$⟩ (π ⟨$⟩ x)
    πι : ∀ y → π ⟨$⟩ (ι ⟨$⟩ y) N.≈ y
    ιπ : ∀ x → (ι ⟨$⟩ (π ⟨$⟩ x)) M.∙ ((dM ⟨$⟩ (h ⟨$⟩ x)) M.∙ (h ⟨$⟩ (dM ⟨$⟩ x))) M.≈ x
    hι : ∀ y → h ⟨$⟩ (ι ⟨$⟩ y) M.≈ M.ε
    πh : ∀ x → π ⟨$⟩ (h ⟨$⟩ x) N.≈ N.ε
    hh : ∀ x → h ⟨$⟩ (h ⟨$⟩ x) M.≈ M.ε

  -- dN² is the compression of dM².
  dN² : ∀ y → dN ⟨$⟩ (dN ⟨$⟩ y) N.≈ π ⟨$⟩ (dM ⟨$⟩ (dM ⟨$⟩ (ι ⟨$⟩ y)))
  dN² y = N.sym (N.trans (AddMap.cong π (AddMap.cong dM (ι-d y)))
            (N.trans (AddMap.cong π (ι-d (dN ⟨$⟩ y))) (πι (dN ⟨$⟩ (dN ⟨$⟩ y)))))

  dN²-zero : (∀ x → dM ⟨$⟩ (dM ⟨$⟩ x) M.≈ M.ε) → ∀ y → dN ⟨$⟩ (dN ⟨$⟩ y) N.≈ N.ε
  dN²-zero z y = N.trans (dN² y) (N.trans (AddMap.cong π (z _)) (hom-ε π))

module _ {a ℓa} {M : AbelianGroup a ℓa} where
  private module M = AbelianGroup M

  idMap : AddMap M M
  idMap = record { _⟨$⟩_ = λ x → x ; cong = λ e → e ; hom = λ _ _ → M.refl }

  zeroMap : AddMap M M
  zeroMap = record { _⟨$⟩_ = λ _ → M.ε ; cong = λ _ → M.refl ; hom = λ _ _ → M.sym (M.identityˡ M.ε) }

  refl : (dM : AddMap M M) → SpecialContraction M M dM dM
  refl dM = record
    { ι = idMap ; π = idMap ; h = zeroMap
    ; ι-d = λ _ → M.refl ; π-d = λ _ → M.refl ; πι = λ _ → M.refl
    ; ιπ = λ x → M.trans (M.∙-congˡ (M.trans (M.∙-congʳ (hom-ε dM)) (M.identityˡ M.ε))) (M.identityʳ x)
    ; hι = λ _ → M.refl ; πh = λ _ → hom-ε {M = M} {N = M} idMap ; hh = λ _ → M.refl }

-- Composition of maps.
module _ {a ℓa b ℓb c ℓc} {A : AbelianGroup a ℓa} {B : AbelianGroup b ℓb} {C : AbelianGroup c ℓc} where
  private
    module C = AbelianGroup C
  _∘ₐ_ : AddMap B C → AddMap A B → AddMap A C
  g ∘ₐ f = record { _⟨$⟩_ = λ x → g ⟨$⟩ (f ⟨$⟩ x) ; cong = λ e → AddMap.cong g (AddMap.cong f e)
                  ; hom = λ x y → C.trans (AddMap.cong g (AddMap.hom f x y)) (AddMap.hom g _ _) }

module Compose {a ℓa b ℓb c ℓc} {M : AbelianGroup a ℓa} {N : AbelianGroup b ℓb} {P : AbelianGroup c ℓc}
    {dM : AddMap M M} {dN : AddMap N N} {dP : AddMap P P}
    (c₁ : SpecialContraction M N dM dN) (c₂ : SpecialContraction N P dN dP) where
  private
    module M = AbelianGroup M
    module N = AbelianGroup N
    module P = AbelianGroup P
    module S₁ = SpecialContraction c₁
    module S₂ = SpecialContraction c₂
    open import Relation.Binary.Reasoning.Setoid M.setoid
    _$_ : ∀ {x y ℓx ℓy} {X : AbelianGroup x ℓx} {Y : AbelianGroup y ℓy} → AddMap X Y → AbelianGroup.Carrier X → AbelianGroup.Carrier Y
    f $ x = f ⟨$⟩ x
    infixr 20 _$_

    -- (a ∙ b) ∙ (c ∙ d) ≈ (a ∙ c) ∙ (b ∙ d)
    swap : ∀ p q r s → (p M.∙ q) M.∙ (r M.∙ s) M.≈ (p M.∙ r) M.∙ (q M.∙ s)
    swap p q r s = M.trans (M.assoc p q (r M.∙ s)) (M.trans (M.∙-congˡ (M.trans (M.sym (M.assoc q r s))
      (M.trans (M.∙-congʳ (M.comm q r)) (M.assoc r q s)))) (M.sym (M.assoc p r (q M.∙ s))))

  hmap : AddMap M M
  hmap = record
    { _⟨$⟩_ = λ x → S₁.h $ x M.∙ (S₁.ι $ S₂.h $ S₁.π $ x)
    ; cong = λ e → M.∙-cong (AddMap.cong S₁.h e) (AddMap.cong S₁.ι (AddMap.cong S₂.h (AddMap.cong S₁.π e)))
    ; hom = λ x y → M.trans (M.∙-cong (AddMap.hom S₁.h x y)
                      (M.trans (AddMap.cong S₁.ι (M′.trans′ (AddMap.cong S₂.h (AddMap.hom S₁.π x y)) (AddMap.hom S₂.h _ _))) (AddMap.hom S₁.ι _ _)))
                    (swap _ _ _ _) }
    where module M′ where trans′ = N.trans

  composite : SpecialContraction M P dM dP
  composite = record
    { ι = S₁.ι ∘ₐ S₂.ι
    ; π = S₂.π ∘ₐ S₁.π
    ; h = hmap
    ; ι-d = λ y → M.trans (S₁.ι-d (S₂.ι $ y)) (AddMap.cong S₁.ι (S₂.ι-d y))
    ; π-d = λ x → P.trans (AddMap.cong S₂.π (S₁.π-d x)) (S₂.π-d (S₁.π $ x))
    ; πι = λ y → P.trans (AddMap.cong S₂.π (S₁.πι (S₂.ι $ y))) (S₂.πι y)
    ; ιπ = ιπ
    ; hι = λ y → M.trans (M.∙-cong (S₁.hι (S₂.ι $ y)) (M.trans (AddMap.cong S₁.ι (N.trans (AddMap.cong S₂.h (S₁.πι (S₂.ι $ y))) (S₂.hι y))) (hom-ε S₁.ι)))
                        (M.identityˡ M.ε)
    ; πh = λ x → P.trans (AddMap.hom (S₂.π ∘ₐ S₁.π) _ _)
                 (P.trans (P.∙-cong (P.trans (AddMap.cong S₂.π (S₁.πh x)) (hom-ε S₂.π))
                                     (P.trans (AddMap.cong S₂.π (S₁.πι _)) (S₂.πh (S₁.π $ x))))
                          (P.identityˡ P.ε))
    ; hh = hh }
    where
    y : M.Carrier → N.Carrier
    y x = S₁.π $ x
    ιπ : ∀ x → (S₁.ι $ S₂.ι $ S₂.π $ S₁.π $ x) M.∙ ((dM $ hmap $ x) M.∙ (hmap $ dM $ x)) M.≈ x
    ιπ x = begin
      (S₁.ι $ S₂.ι $ S₂.π $ y x) M.∙ ((dM $ hmap $ x) M.∙ (hmap $ dM $ x))
        ≈⟨ M.∙-congˡ (M.∙-cong (AddMap.hom dM _ _) (M.∙-congˡ (AddMap.cong S₁.ι (AddMap.cong S₂.h (S₁.π-d x))))) ⟩
      (S₁.ι $ S₂.ι $ S₂.π $ y x) M.∙ (((dM $ S₁.h $ x) M.∙ (dM $ S₁.ι $ S₂.h $ y x)) M.∙ ((S₁.h $ dM $ x) M.∙ (S₁.ι $ S₂.h $ dN $ y x)))
        ≈⟨ M.∙-congˡ (M.trans (M.∙-congʳ (M.∙-congˡ (S₁.ι-d _))) (swap _ _ _ _)) ⟩
      (S₁.ι $ S₂.ι $ S₂.π $ y x) M.∙ (((dM $ S₁.h $ x) M.∙ (S₁.h $ dM $ x)) M.∙ ((S₁.ι $ dN $ S₂.h $ y x) M.∙ (S₁.ι $ S₂.h $ dN $ y x)))
        ≈⟨ M.∙-congˡ (M.comm _ _) ⟩
      (S₁.ι $ S₂.ι $ S₂.π $ y x) M.∙ (((S₁.ι $ dN $ S₂.h $ y x) M.∙ (S₁.ι $ S₂.h $ dN $ y x)) M.∙ ((dM $ S₁.h $ x) M.∙ (S₁.h $ dM $ x)))
        ≈⟨ M.sym (M.assoc _ _ _) ⟩
      ((S₁.ι $ S₂.ι $ S₂.π $ y x) M.∙ ((S₁.ι $ dN $ S₂.h $ y x) M.∙ (S₁.ι $ S₂.h $ dN $ y x))) M.∙ ((dM $ S₁.h $ x) M.∙ (S₁.h $ dM $ x))
        ≈⟨ M.∙-congʳ (M.trans (M.∙-congˡ (M.sym (AddMap.hom S₁.ι _ _))) (M.sym (AddMap.hom S₁.ι _ _))) ⟩
      (S₁.ι $ ((S₂.ι $ S₂.π $ y x) N.∙ ((dN $ S₂.h $ y x) N.∙ (S₂.h $ dN $ y x)))) M.∙ ((dM $ S₁.h $ x) M.∙ (S₁.h $ dM $ x))
        ≈⟨ M.∙-congʳ (AddMap.cong S₁.ι (S₂.ιπ (y x))) ⟩
      (S₁.ι $ y x) M.∙ ((dM $ S₁.h $ x) M.∙ (S₁.h $ dM $ x))
        ≈⟨ S₁.ιπ x ⟩
      x ∎
    hh : ∀ x → hmap $ hmap $ x M.≈ M.ε
    hh x = M.trans (M.∙-cong
        (M.trans (AddMap.hom S₁.h _ _) (M.trans (M.∙-cong (S₁.hh x) (S₁.hι _)) (M.identityˡ M.ε)))
        (M.trans (AddMap.cong S₁.ι (AddMap.cong S₂.h
           (N.trans (AddMap.hom S₁.π _ _) (N.trans (N.∙-cong (S₁.πh x) (S₁.πι _)) (N.identityˡ _)))))
           (M.trans (AddMap.cong S₁.ι (S₂.hh (y x))) (hom-ε S₁.ι))))
      (M.identityˡ M.ε)

-- Normalization: a homotopy with h² = 0 and h d h = h, and a splitting ι π of 1 − (dh + hd) with π ι = 1, give a
-- special contraction onto N with the compressed differential π d ι (`FromSplitting.contraction`). This is the
-- algebra behind TauCeti's Gaussian elimination (Linear/GaussianElimination.lean).
module FromSplitting {a ℓa b ℓb} {M : AbelianGroup a ℓa} {N : AbelianGroup b ℓb}
    (d : AddMap M M) (ι : AddMap N M) (π : AddMap M N) (h : AddMap M M)
    (dd : ∀ x → AbelianGroup._≈_ M (d ⟨$⟩ (d ⟨$⟩ x)) (AbelianGroup.ε M))
    (πι : ∀ y → AbelianGroup._≈_ N (π ⟨$⟩ (ι ⟨$⟩ y)) y)
    (ιπ : ∀ x → AbelianGroup._≈_ M (AbelianGroup._∙_ M (ι ⟨$⟩ (π ⟨$⟩ x)) (AbelianGroup._∙_ M (d ⟨$⟩ (h ⟨$⟩ x)) (h ⟨$⟩ (d ⟨$⟩ x)))) x)
    (hh : ∀ x → AbelianGroup._≈_ M (h ⟨$⟩ (h ⟨$⟩ x)) (AbelianGroup.ε M))
    (hdh : ∀ x → AbelianGroup._≈_ M (h ⟨$⟩ (d ⟨$⟩ (h ⟨$⟩ x))) (h ⟨$⟩ x)) where
  private
    module M = AbelianGroup M
    module N = AbelianGroup N
    open import Algebra.Properties.Group M.group using () renaming (identityʳ-unique to uniqʳM; identityˡ-unique to uniqˡM)
    open import Algebra.Properties.Group N.group using () renaming (identityʳ-unique to uniqʳN)
    _$_ : ∀ {x y ℓx ℓy} {X : AbelianGroup x ℓx} {Y : AbelianGroup y ℓy} → AddMap X Y → AbelianGroup.Carrier X → AbelianGroup.Carrier Y
    f $ x = f ⟨$⟩ x
    infixr 20 _$_

    hψ : ∀ x → h $ ι $ π $ x M.≈ M.ε
    hψ x = uniqˡM (h $ ι $ π $ x) (h $ x)
      (M.trans (M.∙-congˡ (M.sym (M.trans (AddMap.hom h _ _) (M.trans (M.∙-cong (hdh x) (hh _)) (M.identityʳ _)))))
               (M.trans (M.sym (AddMap.hom h _ _)) (AddMap.cong h (ιπ x))))

    hι : ∀ y → h $ ι $ y M.≈ M.ε
    hι y = M.trans (AddMap.cong h (AddMap.cong ι (N.sym (πι y)))) (hψ (ι $ y))

    hdι : ∀ y → h $ d $ ι $ y M.≈ M.ε
    hdι y = M.trans (M.sym (M.identityˡ _)) (uniqʳM (ι $ y) (M.ε M.∙ (h $ d $ ι $ y))
      (M.trans (M.∙-cong (AddMap.cong ι (N.sym (πι y))) (M.∙-congʳ (M.sym (M.trans (AddMap.cong d (hι y)) (hom-ε d))))) (ιπ (ι $ y))))

    ψd : ∀ y → ι $ π $ d $ ι $ y M.≈ d $ ι $ y
    ψd y = M.trans (M.sym (M.identityʳ _)) (M.trans (M.∙-congˡ (M.sym (M.trans (M.∙-cong (M.trans (AddMap.cong d (hdι y)) (hom-ε d))
              (M.trans (AddMap.cong h (dd _)) (hom-ε h))) (M.identityˡ M.ε)))) (ιπ (d $ ι $ y)))

    -- π applied to the splitting identity.
    πid : ∀ z → (π $ z) N.∙ ((π $ d $ h $ z) N.∙ (π $ h $ d $ z)) N.≈ π $ z
    πid z = N.trans (N.∙-cong (N.sym (πι (π $ z))) (N.sym (AddMap.hom π _ _))) (N.trans (N.sym (AddMap.hom π _ _)) (AddMap.cong π (ιπ z)))

    πh : ∀ x → π $ h $ x N.≈ N.ε
    πh x = uniqʳN (π $ h $ x) (π $ h $ x)
      (N.trans (N.∙-congˡ (N.sym (N.trans (N.∙-cong (N.trans (AddMap.cong π (M.trans (AddMap.cong d (hh x)) (hom-ε d))) (hom-ε π)) (AddMap.cong π (hdh x))) (N.identityˡ _))))
               (πid (h $ x)))

    πdh : ∀ z → π $ d $ h $ z N.≈ N.ε
    πdh z = N.trans (N.sym (N.identityʳ _)) (N.trans (N.∙-congˡ (N.sym (πh (d $ z)))) (uniqʳN (π $ z) _ (πid z)))

    πdψ : ∀ x → π $ d $ ι $ π $ x N.≈ π $ d $ x
    πdψ x = N.trans (N.sym (N.identityʳ _)) (N.trans (N.∙-congˡ (N.sym (N.trans (AddMap.cong π (AddMap.hom d _ _))
              (N.trans (AddMap.hom π _ _) (N.trans (N.∙-cong (N.trans (AddMap.cong π (dd _)) (hom-ε π)) (πdh (d $ x))) (N.identityˡ N.ε))))))
              (N.trans (N.sym (AddMap.hom π _ _)) (AddMap.cong π (M.trans (M.sym (AddMap.hom d _ _)) (AddMap.cong d (ιπ x))))))

  dN : AddMap N N
  dN = π ∘ₐ (d ∘ₐ ι)

  contraction : SpecialContraction M N d dN
  contraction = record
    { ι = ι ; π = π ; h = h
    ; ι-d = λ y → M.sym (ψd y)
    ; π-d = λ x → N.sym (πdψ x)
    ; πι = πι ; ιπ = ιπ ; hι = hι ; πh = πh ; hh = hh }

-- With d² = 0, h² = 0 and h d h = h, P = d h + h d is idempotent (`P-idem`).
module Idempotent {a ℓa} {M : AbelianGroup a ℓa} (d h : AddMap M M)
    (dd : ∀ x → AbelianGroup._≈_ M (d ⟨$⟩ (d ⟨$⟩ x)) (AbelianGroup.ε M))
    (hh : ∀ x → AbelianGroup._≈_ M (h ⟨$⟩ (h ⟨$⟩ x)) (AbelianGroup.ε M))
    (hdh : ∀ x → AbelianGroup._≈_ M (h ⟨$⟩ (d ⟨$⟩ (h ⟨$⟩ x))) (h ⟨$⟩ x)) where
  private
    module M = AbelianGroup M
    _$_ : AddMap M M → M.Carrier → M.Carrier
    f $ x = f ⟨$⟩ x
    infixr 20 _$_

  P : M.Carrier → M.Carrier
  P x = (d $ h $ x) M.∙ (h $ d $ x)

  P-cong : ∀ {x y} → x M.≈ y → P x M.≈ P y
  P-cong e = M.∙-cong (AddMap.cong d (AddMap.cong h e)) (AddMap.cong h (AddMap.cong d e))

  P-hom : ∀ x y → P (x M.∙ y) M.≈ P x M.∙ P y
  P-hom x y = M.trans (M.∙-cong (M.trans (AddMap.cong d (AddMap.hom h x y)) (AddMap.hom d _ _))
                                (M.trans (AddMap.cong h (AddMap.hom d x y)) (AddMap.hom h _ _)))
                      (M.trans (M.assoc _ _ _) (M.trans (M.∙-congˡ (M.trans (M.sym (M.assoc _ _ _))
                        (M.trans (M.∙-congʳ (M.comm _ _)) (M.assoc _ _ _)))) (M.sym (M.assoc _ _ _))))

  P-idem : ∀ x → P (P x) M.≈ P x
  P-idem x = M.trans (P-hom _ _) (M.∙-cong
    (M.trans (M.∙-cong (AddMap.cong d (hdh x)) (M.trans (AddMap.cong h (dd _)) (hom-ε h))) (M.identityʳ _))
    (M.trans (M.∙-cong (M.trans (AddMap.cong d (hh (d $ x))) (hom-ε d)) (hdh (d $ x))) (M.identityˡ _)))

-- An isomorphism is a special contraction with zero homotopy: (M, d) onto (N, ψ d φ) for φ : N → M, ψ : M → N
-- mutually inverse (`Iso.contraction`). Used to move a pivot to the first coordinates.
module Iso {a ℓa b ℓb} {M : AbelianGroup a ℓa} {N : AbelianGroup b ℓb}
    (d : AddMap M M) (φ : AddMap N M) (ψ : AddMap M N)
    (ψφ : ∀ y → AbelianGroup._≈_ N (ψ ⟨$⟩ (φ ⟨$⟩ y)) y)
    (φψ : ∀ x → AbelianGroup._≈_ M (φ ⟨$⟩ (ψ ⟨$⟩ x)) x) where
  private
    module M = AbelianGroup M
    module N = AbelianGroup N

  dN : AddMap N N
  dN = ψ ∘ₐ (d ∘ₐ φ)

  contraction : SpecialContraction M N d dN
  contraction = record
    { ι = φ ; π = ψ ; h = zeroMap
    ; ι-d = λ y → M.sym (φψ (d ⟨$⟩ (φ ⟨$⟩ y)))
    ; π-d = λ x → AddMap.cong ψ (AddMap.cong d (M.sym (φψ x)))
    ; πι = ψφ
    ; ιπ = λ x → M.trans (M.∙-congˡ (M.trans (M.∙-congʳ (hom-ε d)) (M.identityˡ M.ε))) (M.trans (M.identityʳ _) (φψ x))
    ; hι = λ _ → M.refl
    ; πh = λ _ → hom-ε ψ
    ; hh = λ _ → M.refl }

-- Homology through a contraction onto a zero differential: H(M, d) ≅ N explicitly.
--   `rep-cycle`: ι y is a cycle;  `witness`: a cycle z equals ι (π z) plus the boundary d (h z);
--   `π-boundary`: π kills boundaries;  `ι-faithful`: ι y is a boundary only if y = 0.
module Homology {a ℓa b ℓb} {M : AbelianGroup a ℓa} {N : AbelianGroup b ℓb} {d : AddMap M M} {dN : AddMap N N}
    (c : SpecialContraction M N d dN) (vanish : ∀ y → AbelianGroup._≈_ N (dN ⟨$⟩ y) (AbelianGroup.ε N)) where
  private
    module M = AbelianGroup M
    module N = AbelianGroup N
    module C = SpecialContraction c

  rep-cycle : ∀ y → d ⟨$⟩ (C.ι ⟨$⟩ y) M.≈ M.ε
  rep-cycle y = M.trans (C.ι-d y) (M.trans (AddMap.cong C.ι (vanish y)) (hom-ε C.ι))

  witness : ∀ z → d ⟨$⟩ z M.≈ M.ε → (C.ι ⟨$⟩ (C.π ⟨$⟩ z)) M.∙ (d ⟨$⟩ (C.h ⟨$⟩ z)) M.≈ z
  witness z cyc = M.trans (M.∙-congˡ (M.sym (M.trans (M.∙-congˡ (M.trans (AddMap.cong C.h cyc) (hom-ε C.h))) (M.identityʳ _)))) (C.ιπ z)

  π-boundary : ∀ w → C.π ⟨$⟩ (d ⟨$⟩ w) N.≈ N.ε
  π-boundary w = N.trans (C.π-d w) (vanish _)

  ι-faithful : ∀ y w → C.ι ⟨$⟩ y M.≈ d ⟨$⟩ w → y N.≈ N.ε
  ι-faithful y w e = N.trans (N.sym (C.πι y)) (N.trans (AddMap.cong C.π e) (π-boundary w))

  -- π detects nontrivial classes: a cycle with π z = 0 is a boundary (of h z).
  π-detects : ∀ z → d ⟨$⟩ z M.≈ M.ε → C.π ⟨$⟩ z N.≈ N.ε → z M.≈ d ⟨$⟩ (C.h ⟨$⟩ z)
  π-detects z cyc πz = M.trans (M.sym (witness z cyc)) (M.trans (M.∙-congʳ (M.trans (AddMap.cong C.ι πz) (hom-ε C.ι))) (M.identityˡ _))

-- Canonical form of a square-zero differential through a contraction onto a zero differential (atg_11 §1,
-- coordinate-free): with P_H = ιπ, P_A = hd, P_B = dh,
--   P_H + P_B + P_A = 1 (`C.ιπ`), d h d = d (`dhd`), h d h = h (`hdh`), each P idempotent and P_X P_Y = 0 for X ≠ Y,
--   d vanishes on im P_H and im P_B, and d : im P_A → im P_B is inverse to h : im P_B → im P_A (`dhd`, `hdh`).
-- So C = im P_H ⊕ im P_A ⊕ im P_B with d = [[0,0,0],[0,0,1],[0,0,0]] in these summands (Bravyi–Hastings §1.1).
module Canonical {a ℓa b ℓb} {M : AbelianGroup a ℓa} {N : AbelianGroup b ℓb} {d : AddMap M M} {dN : AddMap N N}
    (c : SpecialContraction M N d dN) (vanish : ∀ y → AbelianGroup._≈_ N (dN ⟨$⟩ y) (AbelianGroup.ε N))
    (dd : ∀ x → AbelianGroup._≈_ M (d ⟨$⟩ (d ⟨$⟩ x)) (AbelianGroup.ε M)) where
  private
    module M = AbelianGroup M
    module N = AbelianGroup N
    module C = SpecialContraction c
    _$_ : AddMap M M → M.Carrier → M.Carrier
    f $ x = f ⟨$⟩ x
    dι : ∀ y → d ⟨$⟩ (C.ι ⟨$⟩ y) M.≈ M.ε
    dι y = M.trans (C.ι-d y) (M.trans (AddMap.cong C.ι (vanish y)) (hom-ε C.ι))
    πd : ∀ x → C.π ⟨$⟩ (d ⟨$⟩ x) N.≈ N.ε
    πd x = N.trans (C.π-d x) (vanish _)
    -- x = ι(πx) + (d(hx) + h(dx)).
    split : ∀ x → x M.≈ (C.ι ⟨$⟩ (C.π ⟨$⟩ x)) M.∙ ((d $ (C.h $ x)) M.∙ (C.h $ (d $ x)))
    split x = M.sym (C.ιπ x)

  dhd : ∀ x → d $ (C.h $ (d $ x)) M.≈ d $ x
  dhd x = M.sym (M.trans (AddMap.cong d (split x))
    (M.trans (AddMap.hom d _ _) (M.trans (M.∙-cong (dι _) (M.trans (AddMap.hom d _ _) (M.∙-congʳ (dd _))))
      (M.trans (M.identityˡ _) (M.identityˡ _)))))

  hdh : ∀ x → C.h $ (d $ (C.h $ x)) M.≈ C.h $ x
  hdh x = M.sym (M.trans (AddMap.cong C.h (split x))
    (M.trans (AddMap.hom C.h _ _) (M.trans (M.∙-cong (C.hι _) (M.trans (AddMap.hom C.h _ _) (M.∙-congˡ (C.hh _))))
      (M.trans (M.identityˡ _) (M.identityʳ _)))))

  -- Orthogonality of the projectors (the remaining products vanish by hι, πh, hh and d²).
  PH-PB : ∀ x → C.ι ⟨$⟩ (C.π ⟨$⟩ (d $ (C.h $ x))) M.≈ M.ε
  PH-PB x = M.trans (AddMap.cong C.ι (πd _)) (hom-ε C.ι)
  PH-PA : ∀ x → C.ι ⟨$⟩ (C.π ⟨$⟩ (C.h $ (d $ x))) M.≈ M.ε
  PH-PA x = M.trans (AddMap.cong C.ι (C.πh _)) (hom-ε C.ι)
  PB-PH : ∀ y → d $ (C.h $ (C.ι ⟨$⟩ y)) M.≈ M.ε
  PB-PH y = M.trans (AddMap.cong d (C.hι y)) (hom-ε d)
  PA-PH : ∀ y → C.h $ (d $ (C.ι ⟨$⟩ y)) M.≈ M.ε
  PA-PH y = M.trans (AddMap.cong C.h (dι y)) (hom-ε C.h)
  PB-PA : ∀ x → d $ (C.h $ (C.h $ (d $ x))) M.≈ M.ε
  PB-PA x = M.trans (AddMap.cong d (C.hh _)) (hom-ε d)
  PA-PB : ∀ x → C.h $ (d $ (d $ (C.h $ x))) M.≈ M.ε
  PA-PB x = M.trans (AddMap.cong C.h (dd _)) (hom-ε C.h)

  -- Idempotence.
  PB-idem : ∀ x → d $ (C.h $ (d $ (C.h $ x))) M.≈ d $ (C.h $ x)
  PB-idem x = dhd (C.h $ x)
  PA-idem : ∀ x → C.h $ (d $ (C.h $ (d $ x))) M.≈ C.h $ (d $ x)
  PA-idem x = hdh (d $ x)
  PH-idem : ∀ x → C.ι ⟨$⟩ (C.π ⟨$⟩ (C.ι ⟨$⟩ (C.π ⟨$⟩ x))) M.≈ C.ι ⟨$⟩ (C.π ⟨$⟩ x)
  PH-idem x = AddMap.cong C.ι (C.πι _)
