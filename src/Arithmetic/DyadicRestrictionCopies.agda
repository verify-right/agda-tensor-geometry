{-# OPTIONS --safe --without-K #-}
-- Direct copies commute with the action of legwise maps (building blocks for transitivity of ⪯M).
--
-- For a family of maps As : Maps es ds, `copiesMaps m As` is the legwise block-diagonal family with m diagonal
-- blocks, each equal to the corresponding matrix of As (`Arithmetic.HeightBoundedRestriction.dsumMaps`). Then
--     dsum-act       act (dsumMaps z w As Bs) (direct z S T) ≈ direct w (act As S) (act Bs T)
--     copies-act     act (copiesMaps m As) (copies m T) ≈ copies m (act As T)
--     HtMaps-copies  HtMaps h As ⇒ HtMaps h (copiesMaps m As)
--     HtRestricts-copies  HtRestricts h Z Y ⇒ HtRestricts h (copies m Z) (copies m Y)     (same height h)
-- Also: the shape equality map (m ×) (map (m′ ×) ds) ≡ map ((m · m′) ×) ds (`copies-shape`) and the arithmetic
-- of copy counts (`copies-bound`): m^(k+1) ≤ 2^n and m′^(k+1) ≤ 2^n′ give (m·m′)^(k+1) ≤ 2^(n+n′).
module Arithmetic.DyadicRestrictionCopies where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _^_) renaming (_+_ to _+ₙ_; _*_ to _×ₙ_)
import Data.Nat.Properties as NP
import Data.Fin.Properties as FP
open import Data.List.Base using (List; []; _∷_; map)
import Data.List.Properties as LP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ)
import Data.Rational.Properties as QP
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.HeightBoundedRestrictionEntry
open import Arithmetic.HeightBoundedRestriction
open import Arithmetic.DyadicRestriction using (copies; zipSuc)
open import Arithmetic.DyadicRestrictionRefl using (leftLeg)
open import Arithmetic.DyadicRestrictionTrans using (act-+)
open import Tensor.Finite CS
open import Tensor.Restriction CS using (restricts; Restricts)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops CS using (direct; left; right)
import Matrix.Base (CommutativeSemiring.semiring CS) as MB
open MB using (·-identityˡ; ·-identityʳ)
open import Matrix.BlockCat (CommutativeSemiring.semiring CS) using (vcat; hcat; vcat-·; hcat-vcat; vcat-cong; fin-cases; vcat-↑ˡ; vcat-↑ʳ)
open import Matrix.DirectSum QP.+-*-commutativeRing using (dsum; Zm)
open import Freyd.RingBridge QP.+-*-commutativeRing using (zero-·)

private variable
  ds es fs xs ys zs : Shape

------------------------------------------------------------------------
-- Block-diagonal matrices act blockwise

-- A block-diagonal matrix times a stacked pair of matrices.
dsum-vcat : ∀ {m n p q k} (A : Matrix m n) (B : Matrix p q) (C : Matrix n k) (D : Matrix q k) →
  (dsum A B · vcat C D) ≋ vcat (A · C) (B · D)
dsum-vcat {m} {n} {p} {q} A B C D =
  MB.≋-trans (vcat-· (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B) (vcat C D)) (vcat-cong top bottom)
  where
  top : (hcat A (Zm {m} {q}) · vcat C D) ≋ (A · C)
  top i j = trans (hcat-vcat A (Zm {m} {q}) C D i j) (trans (cong ((A · C) i j ℚ.+_) (zero-· D i j)) (QP.+-identityʳ _))
  bottom : (hcat (Zm {p} {n}) B · vcat C D) ≋ (B · D)
  bottom i j = trans (hcat-vcat (Zm {p} {n}) B C D i j) (trans (cong (ℚ._+ (B · D) i j) (zero-· C i j)) (QP.+-identityˡ _))

-- The two injections of one leg, as stacked identity and zero blocks.
leftMat : ∀ d e → Matrix (d +ₙ e) d
leftMat d e = head (left (leg {d = d} {e = e} end))
  where
  head : ∀ {e′ d′ es′ ds′} → Maps (e′ ∷ es′) (d′ ∷ ds′) → Matrix e′ d′
  head (A ∷ _) = A

rightMat : ∀ d e → Matrix (d +ₙ e) e
rightMat d e = head (right (leg {d = d} {e = e} end))
  where
  head : ∀ {e′ d′ es′ ds′} → Maps (e′ ∷ es′) (d′ ∷ ds′) → Matrix e′ d′
  head (A ∷ _) = A

leftMat-↑ˡ : ∀ d e (a k : Fin d) → leftMat d e (a ↑ˡ e) k ≡ I a k
leftMat-↑ˡ d e a k rewrite FP.splitAt-↑ˡ d a e = refl

leftMat-↑ʳ : ∀ d e (b : Fin e) (k : Fin d) → leftMat d e (d ↑ʳ b) k ≡ 0ℚ
leftMat-↑ʳ d e b k rewrite FP.splitAt-↑ʳ d e b = refl

rightMat-↑ˡ : ∀ d e (a : Fin d) (k : Fin e) → rightMat d e (a ↑ˡ e) k ≡ 0ℚ
rightMat-↑ˡ d e a k rewrite FP.splitAt-↑ˡ d a e = refl

rightMat-↑ʳ : ∀ d e (b k : Fin e) → rightMat d e (d ↑ʳ b) k ≡ I b k
rightMat-↑ʳ d e b k rewrite FP.splitAt-↑ʳ d e b = refl

leftMat-vcat : ∀ d e → leftMat d e ≋ vcat (I {d}) (Zm {e} {d})
leftMat-vcat d e i k = fin-cases d e (λ i → leftMat d e i k ≡ vcat (I {d}) (Zm {e} {d}) i k)
  (λ a → trans (leftMat-↑ˡ d e a k) (sym (vcat-↑ˡ (I {d}) (Zm {e} {d}) a k)))
  (λ b → trans (leftMat-↑ʳ d e b k) (sym (vcat-↑ʳ (I {d}) (Zm {e} {d}) b k))) i

rightMat-vcat : ∀ d e → rightMat d e ≋ vcat (Zm {d} {e}) (I {e})
rightMat-vcat d e i k = fin-cases d e (λ i → rightMat d e i k ≡ vcat (Zm {d} {e}) (I {e}) i k)
  (λ a → trans (rightMat-↑ˡ d e a k) (sym (vcat-↑ˡ (Zm {d} {e}) (I {e}) a k)))
  (λ b → trans (rightMat-↑ʳ d e b k) (sym (vcat-↑ʳ (Zm {d} {e}) (I {e}) b k))) i

private
  zr : ∀ {m k n} (X : Matrix m k) → (X · Zm {k} {n}) ≋ Zm
  zr {k = k} X i j = trans (MB.sum-cong-≋ {k} (λ l → QP.*-zeroʳ (X i l))) (MB.sum-zero k)

-- Block-diagonal matrices commute with the injections of the first and the second block.
dsum-left : ∀ {m n p q} (A : Matrix m n) (B : Matrix p q) → (dsum A B · leftMat n q) ≋ (leftMat m p · A)
dsum-left {m} {n} {p} {q} A B =
  MB.≋-trans (MB.·-cong {A = dsum A B} {A′ = dsum A B} MB.≋-refl (leftMat-vcat n q))
  (MB.≋-trans (dsum-vcat A B (I {n}) (Zm {q} {n}))
  (MB.≋-trans (vcat-cong {A = A · I {n}} {A′ = I {m} · A} {B = B · Zm {q} {n}} {B′ = Zm {p} {m} · A}
                  (λ i j → trans (·-identityʳ A i j) (sym (·-identityˡ A i j)))
                  (λ i j → trans (zr B i j) (sym (zero-· A i j))))
  (MB.≋-sym {A = leftMat m p · A}
    (MB.≋-trans (MB.·-cong {A = leftMat m p} {A′ = vcat (I {m}) (Zm {p} {m})} {B = A} {B′ = A} (leftMat-vcat m p) MB.≋-refl)
                (vcat-· (I {m}) (Zm {p} {m}) A)))))

dsum-right : ∀ {m n p q} (A : Matrix m n) (B : Matrix p q) → (dsum A B · rightMat n q) ≋ (rightMat m p · B)
dsum-right {m} {n} {p} {q} A B =
  MB.≋-trans (MB.·-cong {A = dsum A B} {A′ = dsum A B} MB.≋-refl (rightMat-vcat n q))
  (MB.≋-trans (dsum-vcat A B (Zm {n} {q}) (I {q}))
  (MB.≋-trans (vcat-cong {A = A · Zm {n} {q}} {A′ = Zm {m} {p} · B} {B = B · I {q}} {B′ = I {p} · B}
                  (λ i j → trans (zr A i j) (sym (zero-· B i j)))
                  (λ i j → trans (·-identityʳ B i j) (sym (·-identityˡ B i j))))
  (MB.≋-sym {A = rightMat m p · B}
    (MB.≋-trans (MB.·-cong {A = rightMat m p} {A′ = vcat (Zm {m} {p}) (I {p})} {B = B} {B′ = B} (rightMat-vcat m p) MB.≋-refl)
                (vcat-· (Zm {m} {p}) (I {p}) B)))))

------------------------------------------------------------------------
-- Block-diagonal families act blockwise on direct sums

dsumMaps-left : ∀ {ds es fs xs ys zs} (z : Zip _+ₙ_ ds es fs) (w : Zip _+ₙ_ xs ys zs)
  (As : Maps xs ds) (Bs : Maps ys es) → (dsumMaps z w As Bs ⊙ left z) ≋ᵐ (left w ⊙ As)
dsumMaps-left end end [] [] = []
dsumMaps-left (leg z) (leg w) (A ∷ As) (B ∷ Bs) = dsum-left A B ∷ dsumMaps-left z w As Bs

dsumMaps-right : ∀ {ds es fs xs ys zs} (z : Zip _+ₙ_ ds es fs) (w : Zip _+ₙ_ xs ys zs)
  (As : Maps xs ds) (Bs : Maps ys es) → (dsumMaps z w As Bs ⊙ right z) ≋ᵐ (right w ⊙ Bs)
dsumMaps-right end end [] [] = []
dsumMaps-right (leg z) (leg w) (A ∷ As) (B ∷ Bs) = dsum-right A B ∷ dsumMaps-right z w As Bs

-- The action of a block-diagonal family on a direct sum is the direct sum of the actions.
dsum-act : ∀ {ds es fs xs ys zs} (z : Zip _+ₙ_ ds es fs) (w : Zip _+ₙ_ xs ys zs)
  (As : Maps xs ds) (Bs : Maps ys es) (S : Tensor ds) (T : Tensor es) →
  act (dsumMaps z w As Bs) (direct z S T) ≈ᵗ direct w (act As S) (act Bs T)
dsum-act z w As Bs S T x =
  trans (act-+ M (act (left z) S) (act (right z) T) x)
  (cong₂ ℚ._+_
    (trans (sym (act-comp M (left z) S x))
      (trans (act-cong {As = M ⊙ left z} (dsumMaps-left z w As Bs) (λ _ → refl) x) (act-comp (left w) As S x)))
    (trans (sym (act-comp M (right z) T x))
      (trans (act-cong {As = M ⊙ right z} (dsumMaps-right z w As Bs) (λ _ → refl) x) (act-comp (right w) Bs T x))))
  where M = dsumMaps z w As Bs

------------------------------------------------------------------------
-- Copies

-- m diagonal blocks, each equal to the given matrix on every leg.
copiesMaps : ∀ {es ds} m → Maps es ds → Maps (map (m ×ₙ_) es) (map (m ×ₙ_) ds)
copiesMaps zero    []       = []
copiesMaps zero    (A ∷ As) = (λ ()) ∷ copiesMaps zero As
copiesMaps {es} {ds} (suc m) As = dsumMaps (zipSuc ds m) (zipSuc es m) As (copiesMaps m As)

copies-cong : ∀ {ds} m {S T : Tensor ds} → S ≈ᵗ T → copies m S ≈ᵗ copies m T
copies-cong zero    e x = refl
copies-cong {ds} (suc m) {S} {T} e x =
  cong₂ ℚ._+_ (act-cong {As = left (zipSuc ds m)} ≋ᵐ-refl e x)
              (act-cong {As = right (zipSuc ds m)} ≋ᵐ-refl (copies-cong m e) x)

-- m copies commute with the action: act (copiesMaps m As) (copies m T) ≈ copies m (act As T).
copies-act : ∀ {es ds} m (As : Maps es ds) (T : Tensor ds) →
  act (copiesMaps m As) (copies m T) ≈ᵗ copies m (act As T)
copies-act zero    []       T tt       = refl
copies-act zero    (A ∷ As) T (() , _)
copies-act {es} {ds} (suc m) As T x =
  trans (dsum-act (zipSuc ds m) (zipSuc es m) As (copiesMaps m As) T (copies m T) x)
        (cong (act (left (zipSuc es m)) (act As T) x ℚ.+_)
              (act-cong {As = right (zipSuc es m)} ≋ᵐ-refl (copies-act m As T) x))

HtMaps-copies : ∀ {es ds h} m {As : Maps es ds} → HtMaps h As → HtMaps h (copiesMaps m As)
HtMaps-copies zero    []         = []
HtMaps-copies zero    (hA ∷ hAs) = (λ ()) ∷ HtMaps-copies zero hAs
HtMaps-copies (suc m) hAs        = HtMaps-dsum hAs (HtMaps-copies m hAs)

-- A restriction of height ≤ h restricts m copies to m copies, with maps of the same height.
HtRestricts-copies : ∀ {ds es h} m {Z : Tensor ds} {Y : Tensor es} →
  HtRestricts h Z Y → HtRestricts h (copies m Z) (copies m Y)
HtRestricts-copies m {Z} (restricts As w , hA) =
  restricts (copiesMaps m As) (λ x → trans (copies-act m As Z x) (copies-cong m w x)) , HtMaps-copies m hA

------------------------------------------------------------------------
-- Copies of copies

-- (m ×) (map (m′ ×) ds) = map ((m · m′) ×) ds.
copies-shape : ∀ m m′ ds → map (m ×ₙ_) (map (m′ ×ₙ_) ds) ≡ map ((m ×ₙ m′) ×ₙ_) ds
copies-shape m m′ ds = trans (sym (LP.map-∘ ds))
  (LP.map-cong (λ d → sym (NP.*-assoc m m′ d)) ds)

-- Copy counts multiply: m^(k+1) ≤ 2^n and m′^(k+1) ≤ 2^n′ give (m·m′)^(k+1) ≤ 2^(n+n′).
copies-bound : ∀ k m m′ n n′ → m ^ suc k ≤ 2 ^ n → m′ ^ suc k ≤ 2 ^ n′ → (m ×ₙ m′) ^ suc k ≤ 2 ^ (n +ₙ n′)
copies-bound k m m′ n n′ a b =
  NP.≤-trans (NP.≤-reflexive (NP.^-distribʳ-* (suc k) m m′))
  (NP.≤-trans (NP.*-mono-≤ a b) (NP.≤-reflexive (sym (NP.^-distribˡ-+-* 2 n n′))))

-- Both comparisons of a composite live at the same level n, so the exponent 1/(k+1) is halved:
-- m^(2(k+1)) ≤ 2^n and m′^(2(k+1)) ≤ 2^n give (m·m′)^(k+1) ≤ 2^n.
copies-bound-half : ∀ k m m′ n → m ^ (suc k +ₙ suc k) ≤ 2 ^ n → m′ ^ (suc k +ₙ suc k) ≤ 2 ^ n →
  (m ×ₙ m′) ^ suc k ≤ 2 ^ n
copies-bound-half k m m′ n a b = NP.≮⇒≥ (λ v<u → NP.≤⇒≯ uu≤vv (NP.*-mono-< v<u v<u))
  where
  u v : ℕ
  u = (m ×ₙ m′) ^ suc k
  v = 2 ^ n
  uu≤vv : u ×ₙ u ≤ v ×ₙ v
  uu≤vv = NP.≤-trans (NP.≤-reflexive (trans (sym (NP.^-distribˡ-+-* (m ×ₙ m′) (suc k) (suc k))) (NP.^-distribʳ-* (suc k +ₙ suc k) m m′)))
          (NP.*-mono-≤ a b)
