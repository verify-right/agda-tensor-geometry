{-# OPTIONS --safe --without-K #-}
-- Tensor products of normalized contractions (matrix form), toward Künneth.
--
-- First factor: a × a matrices d₁, h₁ and a grading involution σ (σ² = 1, σ d₁ = − d₁ σ, σ h₁ = − h₁ σ);
-- second factor: b × b matrices d₂, h₂. With e₁ = 1 − d₁h₁ − h₁d₁ the total data on (a·b) × (a·b) are
--   d = d₁ ⊗ 1 + σ ⊗ d₂,   h = h₁ ⊗ 1 + e₁σ ⊗ h₂.
-- `d²`: d d = 0; `Homotopy.tensor-homotopy`: 1 − (dh + hd) = e₁ ⊗ e₂ (via `dh+hd`, first-factor `FirstFactor.d-e`,
-- `σ-e`); `Square.h²`: h h = 0; `Full.hdh`: h d h = h. With ι₁⊗ι₂, π₁⊗π₂ splitting e₁ ⊗ e₂ these are the hypotheses of
-- `SpecialContraction.FromSplitting` (bridge from matrices to additive maps still to be written).
-- `Kunneth`: the splitting (π₁⊗π₂)(ι₁⊗ι₂) = 1, (ι₁⊗ι₂)(π₁⊗π₂) = e₁⊗e₂, the reduced differential, and `kunneth`.
open import Algebra.Bundles using (CommutativeRing; Ring)
open import Data.Nat.Base using (ℕ)
module Algebra.TensorContraction {c ℓ} (R : CommutativeRing c ℓ) (a b : ℕ) where

open CommutativeRing R using (0#; 1#) renaming (Carrier to C)
open import Data.Nat.Base using (_*_)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix; _·_; _≋_; I; ≋-trans; ≋-sym; ≋-refl; ·-identityˡ; ·-identityʳ)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring R) using (_⊗_; mixed-product; ⊗-cong)
open import Matrix.KroneckerRing R using (_⊞_; ⊗-+ˡ; ⊗-0ˡ; ⊗-0ʳ)
import Matrix.SquareRing as SR
import Algebra.NoncommutativeSolver as NS
open import Data.Fin.Base using (Fin) renaming (zero to f0; suc to fs)

private
  module Big = Ring (SR.Mat R (a * b))

module _ (d₁ σ : Matrix a a) (d₂ : Matrix b b)
         (d₁d₁ : (d₁ · d₁) ≋ (λ _ _ → 0#)) (d₂d₂ : (d₂ · d₂) ≋ (λ _ _ → 0#))
         (σσ : (σ · σ) ≋ I) (σd₁ : (σ · d₁) ⊞ (d₁ · σ) ≋ (λ _ _ → 0#)) where

  d : Matrix (a * b) (a * b)
  d = (d₁ ⊗ I) ⊞ (σ ⊗ d₂)

  private
    A B : Matrix (a * b) (a * b)
    A = d₁ ⊗ I
    B = σ ⊗ d₂
    ρ : Fin 2 → Matrix (a * b) (a * b)
    ρ f0 = A
    ρ (fs _) = B
    open NS (SR.Mat R (a * b)) using (var; _⊕_; solve) renaming (_⊗_ to _⊛_)

  d² : (d · d) ≋ (λ _ _ → 0#)
  d² = ≋-trans (solve ρ ((var f0 ⊕ var (fs f0)) ⊛ (var f0 ⊕ var (fs f0)))
                        (((var f0 ⊛ var f0) ⊕ (var f0 ⊛ var (fs f0))) ⊕ ((var (fs f0) ⊛ var f0) ⊕ (var (fs f0) ⊛ var (fs f0)))) _)
       (λ i j → R.trans (R.+-cong (R.trans (R.+-cong (AA i j) refl) (R.+-identityˡ _)) (R.trans (R.+-cong refl (BB i j)) (R.+-identityʳ _)))
                (R.trans (R.+-cong (AB i j) (BA i j)) (R.trans (R.sym (⊗-+ˡ (d₁ · σ) (σ · d₁) d₂ i j))
                  (R.trans (⊗-cong {A = (d₁ · σ) ⊞ (σ · d₁)} {A′ = λ _ _ → 0#} {B = d₂} {B′ = d₂} (λ i′ j′ → R.trans (R.+-comm _ _) (σd₁ i′ j′)) ≋-refl i j)
                           (⊗-0ˡ {m = a} {n = a} d₂ i j)))))
    where
    module R = CommutativeRing R
    refl = R.refl
    AA : (A · A) ≋ (λ _ _ → 0#)
    AA = ≋-trans {a * b} {a * b} (mixed-product d₁ I d₁ I) (≋-trans {a * b} {a * b} (⊗-cong {a} {a} {b} {b} {d₁ · d₁} {λ _ _ → 0#} {I · I} {I · I} d₁d₁ ≋-refl) (⊗-0ˡ {m = a} {n = a} (I · I)))
    BB : (B · B) ≋ (λ _ _ → 0#)
    BB = ≋-trans {a * b} {a * b} (mixed-product σ d₂ σ d₂) (≋-trans {a * b} {a * b} (⊗-cong {a} {a} {b} {b} {σ · σ} {σ · σ} {d₂ · d₂} {λ _ _ → 0#} ≋-refl d₂d₂) (⊗-0ʳ {p = b} {q = b} (σ · σ)))
    AB : (A · B) ≋ ((d₁ · σ) ⊗ d₂)
    AB = ≋-trans {a * b} {a * b} (mixed-product d₁ I σ d₂) (⊗-cong {a} {a} {b} {b} {d₁ · σ} {d₁ · σ} {I · d₂} {d₂} ≋-refl (·-identityˡ d₂))
    BA : (B · A) ≋ ((σ · d₁) ⊗ d₂)
    BA = ≋-trans {a * b} {a * b} (mixed-product σ d₂ d₁ I) (⊗-cong {a} {a} {b} {b} {σ · d₁} {σ · d₁} {d₂ · I} {d₂} ≋-refl (·-identityʳ d₂))

-- First-factor identities in the ring of a × a matrices.
module FirstFactor (d₁ h₁ σ : Matrix a a)
    (d₁d₁ : (d₁ · d₁) ≋ (λ _ _ → 0#))
    (σd₁ : (σ · d₁) ⊞ (d₁ · σ) ≋ (λ _ _ → 0#)) (σh₁ : (σ · h₁) ⊞ (h₁ · σ) ≋ (λ _ _ → 0#)) where
  private
    module Ma = Ring (SR.Mat R a)
    open NS (SR.Mat R a) using (var; 𝟏; _⊕_; ⊝_; solve) renaming (_⊗_ to _⊛_)
    ρ : Fin 3 → Matrix a a
    ρ f0 = d₁
    ρ (fs f0) = h₁
    ρ (fs (fs _)) = σ
    D H S : NS.Expr (SR.Mat R a) 3
    D = var f0
    H = var (fs f0)
    S = var (fs (fs f0))
    E : NS.Expr (SR.Mat R a) 3
    E = (𝟏 ⊕ (⊝ (D ⊛ H))) ⊕ (⊝ (H ⊛ D))
    open import Algebra.Properties.Group Ma.+-group using (x∙y⁻¹≈ε⇒x≈y)
    open import Algebra.Properties.Ring (SR.Mat R a) using (-0#≈0#)
    z : ∀ {x y : Matrix a a} → x Ma.≈ Ma.0# → Ma._*_ x y Ma.≈ Ma.0#
    z {y = y} e = Ma.trans (Ma.*-congʳ e) (Ma.zeroˡ y)
    z′ : ∀ {x y : Matrix a a} → x Ma.≈ Ma.0# → Ma._*_ y x Ma.≈ Ma.0#
    z′ {y = y} e = Ma.trans (Ma.*-congˡ e) (Ma.zeroʳ y)
    s0 : ∀ {x y : Matrix a a} → x Ma.≈ Ma.0# → y Ma.≈ Ma.0# → Ma._+_ x y Ma.≈ Ma.0#
    s0 e f = Ma.trans (Ma.+-cong e f) (Ma.+-identityʳ Ma.0#)
    n0 : ∀ {x : Matrix a a} → x Ma.≈ Ma.0# → Ma.-_ x Ma.≈ Ma.0#
    n0 e = Ma.trans (Ma.-‿cong e) -0#≈0#

  e₁ : Matrix a a
  e₁ = Ma._-_ (Ma._-_ Ma.1# (d₁ · h₁)) (h₁ · d₁)

  -- d₁ e₁ = e₁ d₁ (d₁e₁ − e₁d₁ = −d₁d₁h₁ + h₁d₁d₁).
  d-e : (d₁ · e₁) ≋ (e₁ · d₁)
  d-e = x∙y⁻¹≈ε⇒x≈y _ _ (Ma.trans (solve ρ ((D ⊛ E) ⊕ (⊝ (E ⊛ D))) ((⊝ ((D ⊛ D) ⊛ H)) ⊕ (H ⊛ (D ⊛ D))) _)
    (s0 (n0 (z d₁d₁)) (z′ d₁d₁)))

  -- σ e₁ = e₁ σ (σe₁ − e₁σ = −Ph₁ + d₁Q − Qd₁ + h₁P, P = σd₁ + d₁σ, Q = σh₁ + h₁σ).
  σ-e : (σ · e₁) ≋ (e₁ · σ)
  σ-e = x∙y⁻¹≈ε⇒x≈y _ _ (Ma.trans (solve ρ ((S ⊛ E) ⊕ (⊝ (E ⊛ S)))
          ((((⊝ (((S ⊛ D) ⊕ (D ⊛ S)) ⊛ H)) ⊕ (D ⊛ ((S ⊛ H) ⊕ (H ⊛ S)))) ⊕ (⊝ (((S ⊛ H) ⊕ (H ⊛ S)) ⊛ D))) ⊕ (H ⊛ ((S ⊛ D) ⊕ (D ⊛ S)))) _)
    (s0 (s0 (s0 (n0 (z σd₁)) (z′ σh₁)) (n0 (z σh₁))) (z′ σd₁)))

-- The tensor homotopy: 1 − (dh + hd) = e₁ ⊗ e₂.
module Homotopy (d₁ h₁ σ : Matrix a a) (d₂ h₂ : Matrix b b)
    (d₁d₁ : (d₁ · d₁) ≋ (λ _ _ → 0#)) (σσ : (σ · σ) ≋ I)
    (σd₁ : (σ · d₁) ⊞ (d₁ · σ) ≋ (λ _ _ → 0#)) (σh₁ : (σ · h₁) ⊞ (h₁ · σ) ≋ (λ _ _ → 0#)) where
  private
    module Ma = Ring (SR.Mat R a)
    module Mb = Ring (SR.Mat R b)
    module F = FirstFactor d₁ h₁ σ d₁d₁ σd₁ σh₁
    open import Relation.Binary.Reasoning.Setoid Big.setoid
    open import Matrix.Kronecker (CommutativeRing.commutativeSemiring R) using (identity)
    open import Matrix.KroneckerRing R using (⊗-+ʳ; ⊗-negʳ; ⊗-negˡ)

  e₁ = F.e₁
  e₂ : Matrix b b
  e₂ = Mb._-_ (Mb._-_ Mb.1# (d₂ · h₂)) (h₂ · d₂)

  dT hT : Matrix (a * b) (a * b)
  dT = (d₁ ⊗ I) ⊞ (σ ⊗ d₂)
  hT = (h₁ ⊗ I) ⊞ ((e₁ · σ) ⊗ h₂)

  private
    T : Matrix a a → Matrix b b → Matrix (a * b) (a * b)
    T X Y = X ⊗ Y
    mp : ∀ X Y Z W → (T X Y · T Z W) ≋ T (X · Z) (Y · W)
    mp X Y Z W = mixed-product X Y Z W
    tc : ∀ {X X′ Y Y′} → X ≋ X′ → Y ≋ Y′ → T X Y ≋ T X′ Y′
    tc {X} {X′} {Y} {Y′} e f = ⊗-cong {a} {a} {b} {b} {X} {X′} {Y} {Y′} e f
    +l : ∀ X X′ Y → Big._+_ (T X Y) (T X′ Y) Big.≈ T (Ma._+_ X X′) Y
    +l X X′ Y = Big.sym (⊗-+ˡ X X′ Y)
    +r : ∀ X Y Y′ → Big._+_ (T X Y) (T X Y′) Big.≈ T X (Mb._+_ Y Y′)
    +r X Y Y′ = Big.sym (⊗-+ʳ X Y Y′)
    T0 : ∀ {X} Y → X Ma.≈ Ma.0# → T X Y Big.≈ Big.0#
    T0 {X} Y e = Big.trans (tc {X} {λ _ _ → 0#} {Y} {Y} e (Mb.refl {Y})) (⊗-0ˡ {m = a} {n = a} Y)

    A₁ B₁ A₂ B₂ : Matrix (a * b) (a * b)
    A₁ = T d₁ I
    B₁ = T σ d₂
    A₂ = T h₁ I
    B₂ = T (e₁ · σ) h₂

    ρ : Fin 4 → Matrix (a * b) (a * b)
    ρ f0 = A₁
    ρ (fs f0) = B₁
    ρ (fs (fs f0)) = A₂
    ρ (fs (fs (fs _))) = B₂
    open NS (SR.Mat R (a * b)) using (var; _⊕_; solve) renaming (_⊗_ to _⊛_)
    vA₁ vB₁ vA₂ vB₂ : NS.Expr (SR.Mat R (a * b)) 4
    vA₁ = var f0
    vB₁ = var (fs f0)
    vA₂ = var (fs (fs f0))
    vB₂ = var (fs (fs (fs f0)))

    expand : Big._+_ (dT · hT) (hT · dT) Big.≈
      Big._+_ (Big._+_ (A₁ · A₂) (A₂ · A₁)) (Big._+_ (Big._+_ (A₁ · B₂) (B₂ · A₁)) (Big._+_ (Big._+_ (B₁ · A₂) (A₂ · B₁)) (Big._+_ (B₁ · B₂) (B₂ · B₁))))
    expand = solve ρ (((vA₁ ⊕ vB₁) ⊛ (vA₂ ⊕ vB₂)) ⊕ ((vA₂ ⊕ vB₂) ⊛ (vA₁ ⊕ vB₁)))
      (((vA₁ ⊛ vA₂) ⊕ (vA₂ ⊛ vA₁)) ⊕ (((vA₁ ⊛ vB₂) ⊕ (vB₂ ⊛ vA₁)) ⊕ (((vB₁ ⊛ vA₂) ⊕ (vA₂ ⊛ vB₁)) ⊕ ((vB₁ ⊛ vB₂) ⊕ (vB₂ ⊛ vB₁))))) _

    open import Matrix.Base (CommutativeRing.semiring R) using (·-assoc)
    sumTL : ∀ X X′ Y Y₁ Y₂ → Y₁ Mb.≈ Y → Y₂ Mb.≈ Y → Big._+_ (T X Y₁) (T X′ Y₂) Big.≈ T (Ma._+_ X X′) Y
    sumTL X X′ Y Y₁ Y₂ e₁′ e₂′ = Big.trans (Big.+-cong (tc {X} {X} {Y₁} {Y} Ma.refl e₁′) (tc {X′} {X′} {Y₂} {Y} Ma.refl e₂′)) (+l X X′ Y)

    p1 : Big._+_ (A₁ · A₂) (A₂ · A₁) Big.≈ T (Ma._+_ (d₁ · h₁) (h₁ · d₁)) I
    p1 = Big.trans (Big.+-cong (mp d₁ I h₁ I) (mp h₁ I d₁ I)) (sumTL (d₁ · h₁) (h₁ · d₁) I (I · I) (I · I) (·-identityˡ I) (·-identityˡ I))

    -- d₁ (e₁ σ) + (e₁ σ) d₁ = e₁ (d₁ σ + σ d₁) = 0
    first0 : Ma._+_ (d₁ · (e₁ · σ)) ((e₁ · σ) · d₁) Ma.≈ Ma.0#
    first0 = Ma.trans (Ma.+-cong (Ma.trans (Ma.sym (·-assoc d₁ e₁ σ)) (Ma.trans (Ma.*-congʳ F.d-e) (·-assoc e₁ d₁ σ))) (·-assoc e₁ σ d₁))
      (Ma.trans (Ma.sym (Ma.distribˡ e₁ (d₁ · σ) (σ · d₁))) (Ma.trans (Ma.*-congˡ (Ma.trans (Ma.+-comm _ _) σd₁)) (Ma.zeroʳ e₁)))

    p2 : Big._+_ (A₁ · B₂) (B₂ · A₁) Big.≈ Big.0#
    p2 = Big.trans (Big.+-cong (mp d₁ I (e₁ · σ) h₂) (mp (e₁ · σ) h₂ d₁ I))
      (Big.trans (sumTL (d₁ · (e₁ · σ)) ((e₁ · σ) · d₁) h₂ (I · h₂) (h₂ · I) (·-identityˡ h₂) (·-identityʳ h₂)) (T0 h₂ first0))

    p3 : Big._+_ (B₁ · A₂) (A₂ · B₁) Big.≈ Big.0#
    p3 = Big.trans (Big.+-cong (mp σ d₂ h₁ I) (mp h₁ I σ d₂))
      (Big.trans (sumTL (σ · h₁) (h₁ · σ) d₂ (d₂ · I) (I · d₂) (·-identityʳ d₂) (·-identityˡ d₂)) (T0 d₂ σh₁))

    σeσ : (σ · (e₁ · σ)) Ma.≈ e₁
    σeσ = Ma.trans (Ma.sym (·-assoc σ e₁ σ)) (Ma.trans (Ma.*-congʳ F.σ-e) (Ma.trans (·-assoc e₁ σ σ) (Ma.trans (Ma.*-congˡ σσ) (·-identityʳ e₁))))
    eσσ : ((e₁ · σ) · σ) Ma.≈ e₁
    eσσ = Ma.trans (·-assoc e₁ σ σ) (Ma.trans (Ma.*-congˡ σσ) (·-identityʳ e₁))

    p4 : Big._+_ (B₁ · B₂) (B₂ · B₁) Big.≈ T e₁ (Mb._+_ (d₂ · h₂) (h₂ · d₂))
    p4 = Big.trans (Big.+-cong (Big.trans (mp σ d₂ (e₁ · σ) h₂) (tc {σ · (e₁ · σ)} {e₁} {d₂ · h₂} {d₂ · h₂} σeσ Mb.refl)) (Big.trans (mp (e₁ · σ) h₂ σ d₂) (tc {(e₁ · σ) · σ} {e₁} {h₂ · d₂} {h₂ · d₂} eσσ Mb.refl)))
      (+r e₁ (d₂ · h₂) (h₂ · d₂))

  open import Algebra.Properties.Group Big.+-group using (x∙y⁻¹≈ε⇒x≈y)

  -- dh + hd = (d₁h₁ + h₁d₁) ⊗ 1 + e₁ ⊗ (d₂h₂ + h₂d₂).
  dh+hd : Big._+_ (dT · hT) (hT · dT) Big.≈ Big._+_ (T (Ma._+_ (d₁ · h₁) (h₁ · d₁)) I) (T e₁ (Mb._+_ (d₂ · h₂) (h₂ · d₂)))
  dh+hd = Big.trans expand (Big.+-cong p1 (Big.trans (Big.+-cong p2 (Big.trans (Big.+-cong p3 p4) (Big.+-identityˡ _))) (Big.+-identityˡ _)))

  private
    ρa : Fin 2 → Matrix a a
    ρa f0 = d₁
    ρa (fs _) = h₁
    ρb : Fin 2 → Matrix b b
    ρb f0 = d₂
    ρb (fs _) = h₂
    one-e₁ : Ma._+_ (d₁ · h₁) (h₁ · d₁) Ma.≈ Ma._-_ Ma.1# e₁
    one-e₁ = NS.solve (SR.Mat R a) ρa
      (NS._⊕_ (NS._⊗_ (NS.var f0) (NS.var (fs f0))) (NS._⊗_ (NS.var (fs f0)) (NS.var f0)))
      (NS._⊕_ NS.𝟏 (NS.⊝_ (NS._⊕_ (NS._⊕_ NS.𝟏 (NS.⊝_ (NS._⊗_ (NS.var f0) (NS.var (fs f0))))) (NS.⊝_ (NS._⊗_ (NS.var (fs f0)) (NS.var f0)))))) _
    one-e₂ : Mb._+_ (d₂ · h₂) (h₂ · d₂) Mb.≈ Mb._-_ Mb.1# e₂
    one-e₂ = NS.solve (SR.Mat R b) ρb
      (NS._⊕_ (NS._⊗_ (NS.var f0) (NS.var (fs f0))) (NS._⊗_ (NS.var (fs f0)) (NS.var f0)))
      (NS._⊕_ NS.𝟏 (NS.⊝_ (NS._⊕_ (NS._⊕_ NS.𝟏 (NS.⊝_ (NS._⊗_ (NS.var f0) (NS.var (fs f0))))) (NS.⊝_ (NS._⊗_ (NS.var (fs f0)) (NS.var f0)))))) _

    u v w : Matrix (a * b) (a * b)
    u = T I I
    v = T e₁ I
    w = T e₁ e₂

    ρu : Fin 3 → Matrix (a * b) (a * b)
    ρu f0 = u
    ρu (fs f0) = v
    ρu (fs (fs _)) = w
    tl : T (Ma._-_ Ma.1# e₁) I Big.≈ Big._-_ u v
    tl = Big.trans (⊗-+ˡ I (Ma.-_ e₁) I) (Big.+-cong Big.refl (⊗-negˡ e₁ I))
    tr : T e₁ (Mb._-_ Mb.1# e₂) Big.≈ Big._-_ v w
    tr = Big.trans (⊗-+ʳ e₁ I (Mb.-_ e₂)) (Big.+-cong Big.refl (⊗-negʳ e₁ e₂))

  tensor-homotopy : Big._-_ Big.1# (Big._+_ (dT · hT) (hT · dT)) Big.≈ T e₁ e₂
  tensor-homotopy =
    Big.trans (Big.+-cong (Big.sym (identity {a} {b})) (Big.-‿cong (Big.trans dh+hd (Big.+-cong (Big.trans (tc {Ma._+_ (d₁ · h₁) (h₁ · d₁)} {Ma._-_ Ma.1# e₁} {I} {I} one-e₁ Mb.refl) tl)
                                                                                                  (Big.trans (tc {e₁} {e₁} {Mb._+_ (d₂ · h₂) (h₂ · d₂)} {Mb._-_ Mb.1# e₂} Ma.refl one-e₂) tr)))))
    (NS.solve (SR.Mat R (a * b)) ρu
      (NS._⊕_ (NS.var f0) (NS.⊝_ (NS._⊕_ (NS._⊕_ (NS.var f0) (NS.⊝_ (NS.var (fs f0)))) (NS._⊕_ (NS.var (fs f0)) (NS.⊝_ (NS.var (fs (fs f0))))))))
      (NS.var (fs (fs f0))) _)

-- h² = 0 for h = h₁ ⊗ 1 + e₁σ ⊗ h₂, given h₁² = 0, h₁ d₁ h₁ = h₁, h₂² = 0.
module Square (d₁ h₁ σ : Matrix a a) (h₂ : Matrix b b)
    (h₁h₁ : (h₁ · h₁) ≋ (λ _ _ → 0#)) (hdh₁ : ((h₁ · d₁) · h₁) ≋ h₁) (h₂h₂ : (h₂ · h₂) ≋ (λ _ _ → 0#))
    (σh₁ : (σ · h₁) ⊞ (h₁ · σ) ≋ (λ _ _ → 0#)) where
  private
    module Ma = Ring (SR.Mat R a)
    module Mb = Ring (SR.Mat R b)
    open import Matrix.Base (CommutativeRing.semiring R) using (·-assoc)
    e₁ : Matrix a a
    e₁ = Ma._-_ (Ma._-_ Ma.1# (d₁ · h₁)) (h₁ · d₁)
    ρa : Fin 3 → Matrix a a
    ρa f0 = d₁
    ρa (fs f0) = h₁
    ρa (fs (fs _)) = σ
    open NS (SR.Mat R a) using (var; 𝟏; _⊕_; ⊝_; solve) renaming (_⊗_ to _⊛_)
    D H S E : NS.Expr (SR.Mat R a) 3
    D = var f0
    H = var (fs f0)
    S = var (fs (fs f0))
    E = (𝟏 ⊕ (⊝ (D ⊛ H))) ⊕ (⊝ (H ⊛ D))
    z : ∀ {x y : Matrix a a} → x Ma.≈ Ma.0# → Ma._*_ x y Ma.≈ Ma.0#
    z {y = y} e = Ma.trans (Ma.*-congʳ e) (Ma.zeroˡ y)
    z′ : ∀ {x y : Matrix a a} → x Ma.≈ Ma.0# → Ma._*_ y x Ma.≈ Ma.0#
    z′ {y = y} e = Ma.trans (Ma.*-congˡ e) (Ma.zeroʳ y)
    open import Algebra.Properties.Ring (SR.Mat R a) using (-0#≈0#)
    open import Algebra.Properties.Group Ma.+-group using (x∙y⁻¹≈ε⇒x≈y; inverseˡ-unique)

    -- h₁ e₁ = (h₁ − h₁d₁h₁) − h₁h₁d₁ = 0 and e₁ h₁ = (h₁ − d₁h₁h₁) − h₁d₁h₁ = 0.
    he : (h₁ · e₁) Ma.≈ Ma.0#
    he = Ma.trans (solve ρa (H ⊛ E) ((H ⊕ (⊝ ((H ⊛ D) ⊛ H))) ⊕ (⊝ ((H ⊛ H) ⊛ D))) _)
      (Ma.trans (Ma.+-cong (Ma.trans (Ma.+-congˡ (Ma.-‿cong hdh₁)) (Ma.-‿inverseʳ h₁)) (Ma.trans (Ma.-‿cong (z h₁h₁)) -0#≈0#)) (Ma.+-identityʳ Ma.0#))
    eh : (e₁ · h₁) Ma.≈ Ma.0#
    eh = Ma.trans (solve ρa (E ⊛ H) ((H ⊕ (⊝ (D ⊛ (H ⊛ H)))) ⊕ (⊝ ((H ⊛ D) ⊛ H))) _)
      (Ma.trans (Ma.+-cong (Ma.trans (Ma.+-congˡ (Ma.trans (Ma.-‿cong (z′ h₁h₁)) -0#≈0#)) (Ma.+-identityʳ h₁)) (Ma.-‿cong hdh₁)) (Ma.-‿inverseʳ h₁))

    -- (e₁σ) h₁ = e₁ (σ h₁) = − e₁ (h₁ σ) = − (e₁ h₁) σ = 0.
    eσh : ((e₁ · σ) · h₁) Ma.≈ Ma.0#
    eσh = Ma.trans (·-assoc e₁ σ h₁) (Ma.trans (Ma.*-congˡ σh₁′) (Ma.trans (Ma.sym (Algebra.Properties.Ring.-‿distribʳ-* (SR.Mat R a) e₁ (h₁ · σ)))
           (Ma.trans (Ma.-‿cong (Ma.trans (Ma.sym (·-assoc e₁ h₁ σ)) (z eh))) -0#≈0#)))
      where
      import Algebra.Properties.Ring
      σh₁′ : (σ · h₁) Ma.≈ Ma.-_ (h₁ · σ)
      σh₁′ = inverseˡ-unique (σ · h₁) (h₁ · σ) σh₁
    heσ : (h₁ · (e₁ · σ)) Ma.≈ Ma.0#
    heσ = Ma.trans (Ma.sym (·-assoc h₁ e₁ σ)) (z he)

    T : Matrix a a → Matrix b b → Matrix (a * b) (a * b)
    T X Y = X ⊗ Y
    T0ˡ : ∀ {X} Y → X Ma.≈ Ma.0# → T X Y Big.≈ Big.0#
    T0ˡ {X} Y e = Big.trans (⊗-cong {a} {a} {b} {b} {X} {λ _ _ → 0#} {Y} {Y} e (Mb.refl {Y})) (⊗-0ˡ {m = a} {n = a} Y)
    T0ʳ : ∀ X {Y} → Y Mb.≈ Mb.0# → T X Y Big.≈ Big.0#
    T0ʳ X {Y} e = Big.trans (⊗-cong {a} {a} {b} {b} {X} {X} {Y} {λ _ _ → 0#} (Ma.refl {X}) e) (⊗-0ʳ {p = b} {q = b} X)

    A₂ B₂ : Matrix (a * b) (a * b)
    A₂ = T h₁ I
    B₂ = T (e₁ · σ) h₂
    ρ : Fin 2 → Matrix (a * b) (a * b)
    ρ f0 = A₂
    ρ (fs _) = B₂

  hT : Matrix (a * b) (a * b)
  hT = (h₁ ⊗ I) ⊞ ((e₁ · σ) ⊗ h₂)

  h² : (hT · hT) ≋ (λ _ _ → 0#)
  h² = Big.trans (NS.solve (SR.Mat R (a * b)) ρ (NS._⊗_ (NS._⊕_ (NS.var f0) (NS.var (fs f0))) (NS._⊕_ (NS.var f0) (NS.var (fs f0))))
                   (NS._⊕_ (NS._⊕_ (NS._⊗_ (NS.var f0) (NS.var f0)) (NS._⊗_ (NS.var f0) (NS.var (fs f0))))
                           (NS._⊕_ (NS._⊗_ (NS.var (fs f0)) (NS.var f0)) (NS._⊗_ (NS.var (fs f0)) (NS.var (fs f0))))) _)
    (Big.trans (Big.+-cong (Big.+-cong (Big.trans (mixed-product h₁ I h₁ I) (T0ˡ (I · I) h₁h₁))
                                       (Big.trans (mixed-product h₁ I (e₁ · σ) h₂) (T0ˡ (I · h₂) heσ)))
                           (Big.+-cong (Big.trans (mixed-product (e₁ · σ) h₂ h₁ I) (T0ˡ (h₂ · I) eσh))
                                       (Big.trans (mixed-product (e₁ · σ) h₂ (e₁ · σ) h₂) (T0ʳ ((e₁ · σ) · (e₁ · σ)) h₂h₂))))
      (Big.trans (Big.+-cong (Big.+-identityʳ Big.0#) (Big.+-identityʳ Big.0#)) (Big.+-identityʳ Big.0#)))

-- For a normalized homotopy (h² = 0, h d h = h) in any size: h e = 0, e = 1 − dh − hd.
module Normalized {n} (d h : Matrix n n) (hh : (h · h) ≋ (λ _ _ → 0#)) (hdh : ((h · d) · h) ≋ h) where
  private
    module Mn = Ring (SR.Mat R n)
    open NS (SR.Mat R n) using (var; 𝟏; _⊕_; ⊝_; solve) renaming (_⊗_ to _⊛_)
    open import Algebra.Properties.Ring (SR.Mat R n) using (-0#≈0#)
    ρ : Fin 2 → Matrix n n
    ρ f0 = d
    ρ (fs _) = h
    D H : NS.Expr (SR.Mat R n) 2
    D = var f0
    H = var (fs f0)

  e : Matrix n n
  e = Mn._-_ (Mn._-_ Mn.1# (d · h)) (h · d)

  he : (h · e) Mn.≈ Mn.0#
  he = Mn.trans (solve ρ (H ⊛ ((𝟏 ⊕ (⊝ (D ⊛ H))) ⊕ (⊝ (H ⊛ D)))) ((H ⊕ (⊝ ((H ⊛ D) ⊛ H))) ⊕ (⊝ ((H ⊛ H) ⊛ D))) _)
    (Mn.trans (Mn.+-cong (Mn.trans (Mn.+-congˡ (Mn.-‿cong hdh)) (Mn.-‿inverseʳ h))
                         (Mn.trans (Mn.-‿cong (Mn.trans (Mn.*-congʳ hh) (Mn.zeroˡ d))) -0#≈0#)) (Mn.+-identityʳ Mn.0#))

-- All hypotheses together: h d h = h follows from h e = 0, e = e₁ ⊗ e₂.
module Full (d₁ h₁ σ : Matrix a a) (d₂ h₂ : Matrix b b)
    (d₁d₁ : (d₁ · d₁) ≋ (λ _ _ → 0#)) (h₁h₁ : (h₁ · h₁) ≋ (λ _ _ → 0#)) (hdh₁ : ((h₁ · d₁) · h₁) ≋ h₁)
    (h₂h₂ : (h₂ · h₂) ≋ (λ _ _ → 0#)) (hdh₂ : ((h₂ · d₂) · h₂) ≋ h₂)
    (σσ : (σ · σ) ≋ I) (σd₁ : (σ · d₁) ⊞ (d₁ · σ) ≋ (λ _ _ → 0#)) (σh₁ : (σ · h₁) ⊞ (h₁ · σ) ≋ (λ _ _ → 0#)) where
  private
    module Ma = Ring (SR.Mat R a)
    module Mb = Ring (SR.Mat R b)
    module H = Homotopy d₁ h₁ σ d₂ h₂ d₁d₁ σσ σd₁ σh₁
    module Q = Square d₁ h₁ σ h₂ h₁h₁ hdh₁ h₂h₂ σh₁
    module N₁ = Normalized d₁ h₁ h₁h₁ hdh₁
    module N₂ = Normalized d₂ h₂ h₂h₂ hdh₂
    open import Matrix.Base (CommutativeRing.semiring R) using (·-assoc)
    T : Matrix a a → Matrix b b → Matrix (a * b) (a * b)
    T X Y = X ⊗ Y

    -- h (e₁ ⊗ e₂) = (h₁e₁) ⊗ e₂ + (e₁σe₁) ⊗ (h₂e₂) = 0.
    he : (H.hT · T H.e₁ H.e₂) Big.≈ Big.0#
    he = Big.trans (Big.distribʳ (T H.e₁ H.e₂) (T h₁ I) (T (H.e₁ · σ) h₂))
      (Big.trans (Big.+-cong
        (Big.trans (mixed-product h₁ I H.e₁ H.e₂) (Big.trans (⊗-cong {a} {a} {b} {b} {h₁ · H.e₁} {λ _ _ → 0#} {I · H.e₂} {I · H.e₂} N₁.he Mb.refl) (⊗-0ˡ {m = a} {n = a} (I · H.e₂))))
        (Big.trans (mixed-product (H.e₁ · σ) h₂ H.e₁ H.e₂) (Big.trans (⊗-cong {a} {a} {b} {b} {(H.e₁ · σ) · H.e₁} {(H.e₁ · σ) · H.e₁} {h₂ · H.e₂} {λ _ _ → 0#} Ma.refl N₂.he) (⊗-0ʳ {p = b} {q = b} ((H.e₁ · σ) · H.e₁)))))
        (Big.+-identityʳ Big.0#))

    ρ : Fin 2 → Matrix (a * b) (a * b)
    ρ f0 = H.dT
    ρ (fs _) = H.hT

  hdh : ((H.hT · H.dT) · H.hT) Big.≈ H.hT
  hdh = Big.trans (NS.solve (SR.Mat R (a * b)) ρ
                     (NS._⊗_ (NS._⊗_ (NS.var (fs f0)) (NS.var f0)) (NS.var (fs f0)))
                     (NS._⊕_ (NS._⊕_ (NS.var (fs f0)) (NS.⊝_ (NS._⊗_ (NS.var (fs f0)) (NS._⊕_ NS.𝟏 (NS.⊝_ (NS._⊕_ (NS._⊗_ (NS.var f0) (NS.var (fs f0))) (NS._⊗_ (NS.var (fs f0)) (NS.var f0))))))))
                             (NS.⊝_ (NS._⊗_ (NS._⊗_ (NS.var (fs f0)) (NS.var (fs f0))) (NS.var f0)))) _)
    (Big.trans (Big.+-cong (Big.+-congˡ (Big.-‿cong (Big.trans (Big.*-congˡ H.tensor-homotopy) he)))
                           (Big.-‿cong (Big.trans (Big.*-congʳ Q.h²) (Big.zeroˡ H.dT))))
      (Big.trans (Big.+-cong (Big.trans (Big.+-congˡ -0#≈0#′) (Big.+-identityʳ H.hT)) -0#≈0#′) (Big.+-identityʳ H.hT)))
    where open import Algebra.Properties.Ring (SR.Mat R (a * b)) using () renaming (-0#≈0# to -0#≈0#′)

-- Künneth (matrix form). ιᵢ : aᵢ × pᵢ, πᵢ : pᵢ × aᵢ with πᵢιᵢ = 1 and ιᵢπᵢ = eᵢ split the tensor idempotent, and the
-- reduced differential is π d ι = (π₁d₁ι₁) ⊗ 1 + (π₁σι₁) ⊗ (π₂d₂ι₂); it vanishes when both reduced differentials do.
module Kunneth {p₁ p₂ : ℕ} (d₁ σ : Matrix a a) (d₂ : Matrix b b)
    (ι₁ : Matrix a p₁) (π₁ : Matrix p₁ a) (ι₂ : Matrix b p₂) (π₂ : Matrix p₂ b)
    (πι₁ : (π₁ · ι₁) ≋ I) (πι₂ : (π₂ · ι₂) ≋ I) where
  private
    open import Matrix.Base (CommutativeRing.semiring R) using (·-assoc; ·-cong)
    open import Matrix.Kronecker (CommutativeRing.commutativeSemiring R) using (identity)
    module R′ = CommutativeRing R

  πι : ((π₁ ⊗ π₂) · (ι₁ ⊗ ι₂)) ≋ I
  πι = ≋-trans {p₁ * p₂} {p₁ * p₂} (mixed-product π₁ π₂ ι₁ ι₂)
         (≋-trans {p₁ * p₂} {p₁ * p₂} (⊗-cong {p₁} {p₁} {p₂} {p₂} {π₁ · ι₁} {I} {π₂ · ι₂} {I} πι₁ πι₂) (identity {p₁} {p₂}))

  ιπ : ((ι₁ ⊗ ι₂) · (π₁ ⊗ π₂)) ≋ ((ι₁ · π₁) ⊗ (ι₂ · π₂))
  ιπ = mixed-product ι₁ ι₂ π₁ π₂

  private
    open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring R) using (sum-cong-≋)
    open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid R) using (∑-distrib-+)
    ·-⊞ʳ : ∀ {m k n} (A B : Matrix m k) (C : Matrix k n) → ((A ⊞ B) · C) ≋ ((A · C) ⊞ (B · C))
    ·-⊞ʳ {k = k} A B C i j = R′.trans (sum-cong-≋ {k} (λ l → R′.distribʳ (C l j) (A i l) (B i l))) (∑-distrib-+ {k} _ _)
    ·-⊞ˡ : ∀ {m k n} (A : Matrix m k) (B C : Matrix k n) → (A · (B ⊞ C)) ≋ ((A · B) ⊞ (A · C))
    ·-⊞ˡ {k = k} A B C i j = R′.trans (sum-cong-≋ {k} (λ l → R′.distribˡ (A i l) (B l j) (C l j))) (∑-distrib-+ {k} _ _)

    D₁ D₂ : Matrix (a * b) (a * b)
    D₁ = d₁ ⊗ I
    D₂ = σ ⊗ d₂
    ι = ι₁ ⊗ ι₂
    π = π₁ ⊗ π₂

    t₁ : (π · (D₁ · ι)) ≋ ((π₁ · (d₁ · ι₁)) ⊗ I)
    t₁ = ≋-trans {p₁ * p₂} {p₁ * p₂} (·-cong {A = π} {A′ = π} (λ _ _ → R′.refl) (mixed-product d₁ I ι₁ ι₂))
         (≋-trans {p₁ * p₂} {p₁ * p₂} (mixed-product π₁ π₂ (d₁ · ι₁) (I · ι₂))
           (⊗-cong {p₁} {p₁} {p₂} {p₂} {π₁ · (d₁ · ι₁)} {π₁ · (d₁ · ι₁)} {π₂ · (I · ι₂)} {I} (λ _ _ → R′.refl)
             (≋-trans {p₂} {p₂} (·-cong {A = π₂} {A′ = π₂} (λ _ _ → R′.refl) (·-identityˡ ι₂)) πι₂)))

    t₂ : (π · (D₂ · ι)) ≋ ((π₁ · (σ · ι₁)) ⊗ (π₂ · (d₂ · ι₂)))
    t₂ = ≋-trans {p₁ * p₂} {p₁ * p₂} (·-cong {A = π} {A′ = π} (λ _ _ → R′.refl) (mixed-product σ d₂ ι₁ ι₂))
         (mixed-product π₁ π₂ (σ · ι₁) (d₂ · ι₂))

  reduced : ((π₁ ⊗ π₂) · (((d₁ ⊗ I) ⊞ (σ ⊗ d₂)) · (ι₁ ⊗ ι₂)))
            ≋ (((π₁ · (d₁ · ι₁)) ⊗ I) ⊞ ((π₁ · (σ · ι₁)) ⊗ (π₂ · (d₂ · ι₂))))
  reduced = ≋-trans {p₁ * p₂} {p₁ * p₂} (·-cong {A = π} {A′ = π} (λ _ _ → R′.refl) (·-⊞ʳ D₁ D₂ ι))
    (≋-trans {p₁ * p₂} {p₁ * p₂} (·-⊞ˡ π (D₁ · ι) (D₂ · ι)) (λ i j → R′.+-cong (t₁ i j) (t₂ i j)))

  -- Künneth: if both reduced differentials vanish, so does the reduced differential of the tensor product.
  kunneth : (π₁ · (d₁ · ι₁)) ≋ (λ _ _ → 0#) → (π₂ · (d₂ · ι₂)) ≋ (λ _ _ → 0#) →
    ((π₁ ⊗ π₂) · (((d₁ ⊗ I) ⊞ (σ ⊗ d₂)) · (ι₁ ⊗ ι₂))) ≋ (λ _ _ → 0#)
  kunneth z₁ z₂ i j = R′.trans (reduced i j)
    (R′.trans (R′.+-cong (R′.trans (R′.*-congʳ (z₁ _ _)) (R′.zeroˡ _)) (R′.trans (R′.*-congˡ (z₂ _ _)) (R′.zeroʳ _))) (R′.+-identityʳ 0#))
