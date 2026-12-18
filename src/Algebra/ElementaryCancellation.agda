{-# OPTIONS --safe --without-K #-}
-- Elementary cancellation (Gaussian elimination) of a pair of generators joined by an invertible coefficient.
--
-- On R^{k+2} with coordinates x = 0, y = 1 and the rest, let d be R-linear with d² = 0 and u = (d eₓ)_y invertible
-- (u · u⁻ = 1). The homotopy h z = (z_y u⁻) · eₓ satisfies h² = 0 (x ≠ y) and h d h = h (u invertible).
-- With ψ = 1 − (dh + hd), ι w = ψ(0, 0, w) and π z = the last k coordinates of ψ z, `Algebra.SpecialContraction.
-- FromSplitting` gives `contraction`: a special contraction of (R^{k+2}, d) onto R^k with reduced differential π d ι.
-- (Its coefficients are the Schur complements ⟨d i, j⟩ − ⟨d i, y⟩ u⁻ ⟨d x, j⟩, TauCeti Linear/GaussianElimination.lean
-- `gaussianElimination_single_apply`; the coefficient formula is `Schur.schur` below.)
-- Reference: D. Bar-Natan, Fast Khovanov homology computations, J. Knot Theory Ramifications 16 (2007), Lemma 4.2.
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
open import Data.Nat.Base using (ℕ; zero; suc)
module Algebra.ElementaryCancellation {c ℓ} (R : CommutativeRing c ℓ) (k : ℕ) where

open import Algebra.Graded R using (Homog; Supp; supp-+; supp-neg; supp-≡; homog-∘)

open CommutativeRing R
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Integer.Base using (ℤ; pred) renaming (suc to sucℤ)
import Data.Integer.Properties as ℤ
open import Data.Integer.Properties using (suc-pred; pred-suc)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
import Algebra.Construct.Pointwise as PW
open import Algebra.SpecialContraction using (AddMap; _⟨$⟩_; SpecialContraction; hom-ε; _∘ₐ_)
import Algebra.SpecialContraction as SC
import Polynomial.IntegerSolver R as S
open S using (_:=_; _:+_; _:*_; :-_)

V : ℕ → AbelianGroup c ℓ
V n = PW.abelianGroup (Fin n) +-abelianGroup

private
  module G = AbelianGroup (V (suc (suc k)))
  module Gk = AbelianGroup (V k)
  y : Fin (suc (suc k))
  y = fs fz

_⊙_ : ∀ {n} → Carrier → (Fin n → Carrier) → Fin n → Carrier
(a ⊙ v) i = a * v i

eₓ : Fin (suc (suc k)) → Carrier
eₓ fz = 1#
eₓ (fs i) = 0#

module _ (d : AddMap (V (suc (suc k))) (V (suc (suc k))))
         (d-scale : ∀ a v i → (d ⟨$⟩ (a ⊙ v)) i ≈ a * (d ⟨$⟩ v) i)
         (dd : ∀ v i → (d ⟨$⟩ (d ⟨$⟩ v)) i ≈ 0#)
         (u⁻ : Carrier) (unit : (d ⟨$⟩ eₓ) y * u⁻ ≈ 1#) where

  private
    _$_ : AddMap (V (suc (suc k))) (V (suc (suc k))) → (Fin (suc (suc k)) → Carrier) → Fin (suc (suc k)) → Carrier
    f $ v = f ⟨$⟩ v
    infixr 20 _$_

    ⊙-cong : ∀ {a b} {v w : Fin (suc (suc k)) → Carrier} → a ≈ b → (∀ i → v i ≈ w i) → ∀ i → (a ⊙ v) i ≈ (b ⊙ w) i
    ⊙-cong e f i = *-cong e (f i)

  hmap : AddMap (V (suc (suc k))) (V (suc (suc k)))
  hmap = record
    { _⟨$⟩_ = λ z → (z y * u⁻) ⊙ eₓ
    ; cong = λ e → ⊙-cong (*-cong (e y) refl) (λ _ → refl)
    ; hom = λ z w i → trans (*-cong (distribʳ u⁻ (z y) (w y)) refl) (distribʳ (eₓ i) _ _) }

  private
    hh : ∀ z i → (hmap ⟨$⟩ (hmap ⟨$⟩ z)) i ≈ 0#
    hh z i = trans (*-cong (trans (*-cong (zeroʳ _) refl) (zeroˡ u⁻)) refl) (zeroˡ (eₓ i))

    hdh : ∀ z i → (hmap ⟨$⟩ (d ⟨$⟩ (hmap ⟨$⟩ z))) i ≈ (hmap ⟨$⟩ z) i
    hdh z i = *-cong (trans (*-cong (d-scale (z y * u⁻) eₓ y) refl)
                (trans (*-assoc _ _ _) (trans (*-cong refl unit) (*-identityʳ _)))) refl

  private
    module I = SC.Idempotent d hmap dd hh hdh
    P = I.P
    open import Algebra.Properties.Group (AbelianGroup.group +-abelianGroup) using (inverseʳ-unique)
    Vn = V (suc (suc k))

    hε : ∀ i → (hmap ⟨$⟩ (λ _ → 0#)) i ≈ 0#
    hε = hom-ε {M = Vn} {N = Vn} hmap
    dε : ∀ i → (d ⟨$⟩ (λ _ → 0#)) i ≈ 0#
    dε = hom-ε {M = Vn} {N = Vn} d

    P-ε : ∀ i → P (λ _ → 0#) i ≈ 0#
    P-ε i = trans (+-cong (trans (AddMap.cong d hε i) (dε i)) (trans (AddMap.cong hmap dε i) (hε i))) (+-identityʳ 0#)

    Pneg : ∀ z i → P (λ j → - z j) i ≈ - P z i
    Pneg z i = inverseʳ-unique (P z i) (P (λ j → - z j) i)
      (trans (sym (I.P-hom z (λ j → - z j) i)) (trans (I.P-cong (λ j → -‿inverseʳ (z j)) i) (P-ε i)))

  ψ : AddMap Vn Vn
  ψ = record
    { _⟨$⟩_ = λ z i → z i + - P z i
    ; cong = λ e i → +-cong (e i) (-‿cong (I.P-cong e i))
    ; hom = λ z w i → trans (+-cong refl (trans (-‿cong (I.P-hom z w i)) (sym (-‿+-comm′ _ _))))
                         (S.solve 4 (λ a b x y′ → (a :+ b) :+ ((:- x) :+ (:- y′)) := (a :+ (:- x)) :+ (b :+ (:- y′))) refl (z i) (w i) (P z i) (P w i)) }
    where open import Algebra.Properties.AbelianGroup +-abelianGroup using () renaming (⁻¹-∙-comm to -‿+-comm′)

  private
    ψψ : ∀ z i → (ψ ⟨$⟩ (ψ ⟨$⟩ z)) i ≈ (ψ ⟨$⟩ z) i
    ψψ z i = trans (+-cong refl (-‿cong (trans (I.P-hom z (λ j → - P z j) i) (+-cong refl (trans (Pneg (P z) i) (-‿cong (I.P-idem z i)))))))
      (S.solve 2 (λ a p → (a :+ (:- p)) :+ (:- (p :+ (:- p))) := a :+ (:- p)) refl (z i) (P z i))

    -- P (c eₓ) = c eₓ and P vanishes off the y-line as needed.
    hcx : ∀ a i → (hmap ⟨$⟩ (a ⊙ eₓ)) i ≈ 0#
    hcx a i = trans (*-cong (trans (*-cong (zeroʳ a) refl) (zeroˡ u⁻)) refl) (zeroˡ (eₓ i))

    P-cx : ∀ a i → P (a ⊙ eₓ) i ≈ (a ⊙ eₓ) i
    P-cx a i = trans (+-cong (trans (AddMap.cong d (hcx a) i) (dε i))
                             (*-cong (trans (*-cong (d-scale a eₓ y) refl) (trans (*-assoc _ _ _) (trans (*-cong refl unit) (*-identityʳ a)))) refl))
               (+-identityˡ _)

    ψ-cx : ∀ a i → (ψ ⟨$⟩ (a ⊙ eₓ)) i ≈ 0#
    ψ-cx a i = trans (+-cong refl (-‿cong (P-cx a i))) (-‿inverseʳ _)

    ψ-y : ∀ z → (ψ ⟨$⟩ z) y ≈ 0#
    ψ-y z = trans (+-cong refl (-‿cong (+-cong
              (trans (d-scale (z y * u⁻) eₓ y) (trans (*-assoc _ _ _) (trans (*-cong refl (trans (*-comm _ _) unit)) (*-identityʳ _))))
              (zeroʳ _))))
            (trans (+-cong refl (-‿cong (+-identityʳ _))) (-‿inverseʳ _))
              ▸ λ e → e
      where
      _▸_ : ∀ {p q} → p ≈ q → (p ≈ q → p ≈ q) → p ≈ q
      e ▸ f = f e

  embed : AddMap (V k) Vn
  embed = record { _⟨$⟩_ = λ { w fz → 0# ; w (fs fz) → 0# ; w (fs (fs j)) → w j }
                 ; cong = λ { e fz → refl ; e (fs fz) → refl ; e (fs (fs j)) → e j }
                 ; hom = λ { w v fz → sym (+-identityʳ 0#) ; w v (fs fz) → sym (+-identityʳ 0#) ; w v (fs (fs j)) → refl } }

  restrict : AddMap Vn (V k)
  restrict = record { _⟨$⟩_ = λ z j → z (fs (fs j)) ; cong = λ e j → e (fs (fs j)) ; hom = λ _ _ _ → refl }

  ιm : AddMap (V k) Vn
  ιm = ψ ∘ₐ embed

  πm : AddMap Vn (V k)
  πm = restrict ∘ₐ ψ

  private
    P-embed : ∀ w j → P (embed ⟨$⟩ w) (fs (fs j)) ≈ 0#
    P-embed w j = trans (+-cong (trans (AddMap.cong d (λ i → trans (*-cong (zeroˡ u⁻) refl) (zeroˡ (eₓ i))) (fs (fs j))) (dε _)) (zeroʳ _)) (+-identityʳ 0#)

    πι : ∀ w j → (πm ⟨$⟩ (ιm ⟨$⟩ w)) j ≈ w j
    πι w j = trans (ψψ (embed ⟨$⟩ w) (fs (fs j)))
      (trans (+-cong refl (trans (-‿cong (P-embed w j)) (Algebra.Properties.Group.ε⁻¹≈ε (AbelianGroup.group +-abelianGroup)))) (+-identityʳ _))
      where import Algebra.Properties.Group

    -- embed (restrict z) = z − z₀ eₓ when z_y = 0.
    er : ∀ z → z y ≈ 0# → ∀ i → (embed ⟨$⟩ (restrict ⟨$⟩ z)) i ≈ z i + ((- z fz) ⊙ eₓ) i
    er z zy fz = sym (trans (+-cong refl (*-identityʳ _)) (-‿inverseʳ _))
    er z zy (fs fz) = sym (trans (+-cong zy (zeroʳ _)) (+-identityʳ 0#))
    er z zy (fs (fs j)) = sym (trans (+-cong refl (zeroʳ _)) (+-identityʳ _))

    ιπψ : ∀ x i → (ιm ⟨$⟩ (πm ⟨$⟩ x)) i ≈ (ψ ⟨$⟩ x) i
    ιπψ x i = trans (AddMap.cong ψ (er (ψ ⟨$⟩ x) (ψ-y x)) i)
      (trans (AddMap.hom ψ (ψ ⟨$⟩ x) ((- (ψ ⟨$⟩ x) fz) ⊙ eₓ) i)
      (trans (+-cong (ψψ x i) (ψ-cx _ i)) (+-identityʳ _)))

    ιπ : ∀ x i → (ιm ⟨$⟩ (πm ⟨$⟩ x)) i + P x i ≈ x i
    ιπ x i = trans (+-cong (ιπψ x i) refl) (trans (+-assoc _ _ _) (trans (+-cong refl (-‿inverseˡ _)) (+-identityʳ _)))

  module Splitting = SC.FromSplitting d ιm πm hmap dd πι ιπ hh hdh

  -- The cancellation: (R^{k+2}, d) contracts onto (R^k, π d ι).
  contraction : SpecialContraction Vn (V k) d Splitting.dN
  contraction = Splitting.contraction

  -- Linearity: the reduced differential π d ι is again R-linear.
  private
    open import Algebra.LinearMap R using (Linear; ∘-linear; _·v_)
    open import Algebra.Properties.Ring ring using (-‿distribʳ-*)

    h-lin : Linear hmap
    h-lin a z i = trans (*-cong (*-assoc a (z y) u⁻) refl) (*-assoc a _ (eₓ i))

    d-lin : Linear d
    d-lin a z i = d-scale a z i

    P-lin : ∀ a z i → P (a ·v z) i ≈ a * P z i
    P-lin a z i = trans (+-cong (trans (AddMap.cong d (h-lin a z) i) (d-scale a (hmap ⟨$⟩ z) i)) (trans (AddMap.cong hmap (d-lin a z) i) (h-lin a (d ⟨$⟩ z) i)))
                        (sym (distribˡ a _ _))

    ψ-lin : Linear ψ
    ψ-lin a z i = trans (+-cong refl (trans (-‿cong (P-lin a z i)) (-‿distribʳ-* a (P z i)))) (sym (distribˡ a _ _))

    embed-lin : Linear embed
    embed-lin a w fz = sym (zeroʳ a)
    embed-lin a w (fs fz) = sym (zeroʳ a)
    embed-lin a w (fs (fs j)) = refl

    restrict-lin : Linear restrict
    restrict-lin a z j = refl

  h-linear : Linear hmap
  h-linear = h-lin

  ι-linear : Linear ιm
  ι-linear = ∘-linear {g = ψ} {f = embed} ψ-lin embed-lin

  π-linear : Linear πm
  π-linear = ∘-linear {g = restrict} {f = ψ} restrict-lin ψ-lin

  dN-linear : Linear Splitting.dN
  dN-linear = ∘-linear {g = πm} {f = d ∘ₐ ιm} π-linear (∘-linear {g = d} {f = ιm} d-lin ι-linear)

  -- Graded form: if d raises degree by one and the pivot runs from degree δ x to δ y = δ x + 1, then the homotopy
  -- lowers degree by one and ι, π, ψ preserve it; the reduced complex carries the grading δ (j + 2).
  module Graded (δ : Fin (suc (suc k)) → ℤ) (d-hom : Homog δ δ sucℤ d) (deg-xy : δ y P.≡ sucℤ (δ fz)) where
    δk : Fin k → ℤ
    δk j = δ (fs (fs j))

    h-hom : Homog δ δ pred hmap
    h-hom a z sz fz ne with δ y ℤ.≟ a
    ... | yes e = ⊥-elim (ne (P.trans (P.sym (pred-suc (δ fz))) (P.cong pred (P.trans (P.sym deg-xy) e))))
    ... | no ne′ = trans (*-cong (trans (*-cong (sz y ne′) refl) (zeroˡ u⁻)) refl) (zeroˡ 1#)
    h-hom a z sz (fs i) ne = zeroʳ _

    private
      P-supp : ∀ a z → Supp δ a z → Supp δ a (P z)
      P-supp a z sz = supp-+ (supp-≡ (suc-pred a) (d-hom _ _ (h-hom a z sz))) (supp-≡ (pred-suc a) (h-hom _ _ (d-hom a z sz)))

    ψ-hom : Homog δ δ (λ a → a) ψ
    ψ-hom a z sz = supp-+ sz (supp-neg (P-supp a z sz))

    embed-hom : Homog δk δ (λ a → a) embed
    embed-hom a w sw fz ne = refl
    embed-hom a w sw (fs fz) ne = refl
    embed-hom a w sw (fs (fs j)) ne = sw j ne

    restrict-hom : Homog δ δk (λ a → a) restrict
    restrict-hom a z sz j ne = sz (fs (fs j)) ne

    ι-hom : Homog δk δ (λ a → a) ιm
    ι-hom = homog-∘ {g = ψ} {f = embed} ψ-hom embed-hom

    π-hom : Homog δ δk (λ a → a) πm
    π-hom = homog-∘ {g = restrict} {f = ψ} restrict-hom ψ-hom

    dN-hom : Homog δk δk sucℤ Splitting.dN
    dN-hom = homog-∘ {g = πm} {f = d ∘ₐ ιm} π-hom (homog-∘ {g = d} {f = ιm} d-hom ι-hom)

  -- Schur complement: the reduced differential has coefficients
  --   (π d ι w)_j = (d w̃)_j − ((d w̃)_y u⁻) (d eₓ)_j,   w̃ = embed w (w in the last k coordinates),
  -- i.e. ⟨d eᵢ, e_j⟩ − ⟨d eᵢ, y⟩ u⁻ ⟨d eₓ, e_j⟩ on basis vectors (TauCeti Linear/GaussianElimination.lean,
  -- `gaussianElimination_single_apply`).
  module Schur (w : Fin k → Carrier) (j : Fin k) where
    private
      z0 : Fin (suc (suc k)) → Carrier
      z0 = embed ⟨$⟩ w

      D : Carrier
      D = (d ⟨$⟩ z0) y

      γ : Carrier
      γ = D * u⁻

      E : Carrier
      E = (d ⟨$⟩ eₓ) y

      hz0 : ∀ i → (hmap ⟨$⟩ z0) i ≈ 0#
      hz0 i = trans (*-cong (zeroˡ u⁻) refl) (zeroˡ (eₓ i))

      -- ι w = z0 + (−γ) eₓ.
      ιw : ∀ i → (ιm ⟨$⟩ w) i ≈ z0 i + ((- γ) * eₓ i)
      ιw i = trans (+-cong refl (-‿cong (+-cong (trans (AddMap.cong d hz0 i) (dε i)) refl)))
        (trans (+-cong refl (-‿cong (+-identityˡ _)))
          (S.solve 3 (λ z cc e → z :+ (:- (cc :* e)) := z :+ ((:- cc) :* e)) refl (z0 i) γ (eₓ i)))

      t : Fin (suc (suc k)) → Carrier
      t = d ⟨$⟩ (ιm ⟨$⟩ w)

      t≈ : ∀ i → t i ≈ (d ⟨$⟩ z0) i + ((- γ) * (d ⟨$⟩ eₓ) i)
      t≈ i = trans (AddMap.cong d ιw i) (trans (AddMap.hom d z0 ((- γ) ⊙ eₓ) i) (+-cong refl (d-scale (- γ) eₓ i)))

      ty : t y ≈ 0#
      ty = trans (t≈ y) (trans (S.solve 3 (λ DD uu EE → DD :+ ((:- (DD :* uu)) :* EE) := DD :+ (:- (DD :* (EE :* uu)))) refl D u⁻ E)
        (trans (+-cong refl (-‿cong (trans (*-cong refl unit) (*-identityʳ D)))) (-‿inverseʳ D)))

      ht : ∀ i → (hmap ⟨$⟩ t) i ≈ 0#
      ht i = trans (*-cong (trans (*-cong ty refl) (zeroˡ u⁻)) refl) (zeroˡ (eₓ i))

      Pt : P t (fs (fs j)) ≈ 0#
      Pt = trans (+-cong (trans (AddMap.cong d ht _) (dε _)) (zeroʳ _)) (+-identityʳ 0#)

    schur : (Splitting.dN ⟨$⟩ w) j ≈ (d ⟨$⟩ z0) (fs (fs j)) + ((- γ) * (d ⟨$⟩ eₓ) (fs (fs j)))
    schur = trans (+-cong refl (-‿cong Pt)) (trans (+-cong refl (trans (-‿cong refl) (Algebra.Properties.Group.ε⁻¹≈ε (AbelianGroup.group +-abelianGroup))))
      (trans (+-identityʳ _) (t≈ (fs (fs j)))))
      where import Algebra.Properties.Group
