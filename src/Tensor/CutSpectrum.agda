{-# OPTIONS --safe --without-K #-}
-- Matrix rank is a spectral point on matrices over a finite field 𝔽_q.
--
-- A matrix A restricts to B (A ≼ B) when A ≈ L·B·R for some matrices L, R. Rank is
--   * monotone:        rank (L·A·R) ≤ rank A                     (`mono`, `rank-mono`),
--   * additive:        rank (A ⊕ B) = rank A + rank B            (`rank-diag`),
--   * multiplicative:  rank (A ⊗ B) = rank A · rank B            (`LinearAlgebra.KroneckerRank.kronecker-rank`),
-- and ⊕, ⊗ preserve restriction (`diag-mono`, `⊗-mono`). Here A ⊕ B is the block diagonal `diag A B`.
-- `mono` composes the two product inequalities rank (X·Y) ≤ rank X, rank Y. `rank-diag` follows the proof of
-- `kronecker-rank`: the rank factorizations A = F·R and one-sided inverses G·A·S = I (`LinearAlgebra.RowBasis`)
-- give diag A B = diag F F′ · diag R R′ and diag G G′ · diag A B · diag S S′ = I.
-- For matrices rank decides restriction: rank A ≤ rank B implies A ≼ B (`from-rank`), by padding the
-- factorization of A through the one-sided inverses of B. Consequently, if rank Y < rank X then no positive
-- Kronecker power of X restricts to the same power of Y (`power-obstruction`).
-- A tensor flattening across a cut gives a matrix. Flattening sends tensor restriction to matrix restriction, so the
-- flattening rank is monotone (`Tensor.CutFlattenMono.rank-flatten-mono`), and Kronecker products of cuts give
-- rank (flatten S) · rank (flatten S′) ≤ r for every factorization of rank r of the product cut
-- (`Tensor.CutFlattenProduct`), and rank (flatten (kronCut …)) = rank (flatten S) · rank (flatten S′)
-- (`Tensor.CutFlattenEquality`). Flattening a partywise direct sum has rank equal to the sum of the flattening ranks
-- (`Tensor.CutFlattenSum.rank-flatten-direct`). Together with monotonicity these are the laws of the spectral point
-- `flatteningPoint` of `OAI.Computability.VPVNP.WireTensor` (TensorFlatteningPoint.lean) except the values on the zero and
-- unit tensors, which are not formalized; the library has no restriction-class semiring or `SpectralPoint` record to
-- package them in. `Tensor.CutSpectrumExample` shows why one cut does not decide restriction for three parties.
-- References: Horn and Johnson, Topics in Matrix Analysis (1991), Theorem 4.2.15 (rank of a Kronecker product);
-- V. Strassen, The asymptotic spectrum of tensors, J. Reine Angew. Math. 384 (1988), 102–152,
-- https://doi.org/10.1515/crll.1988.384.102 (spectral points; flattening ranks as examples); Euclidean geometry in the
-- asymptotic spectrum of tensors, §2.1 and Lemma 2.2,
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.CutSpectrum {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as N using (_+_; _*_; _^_; _≤_; _<_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-antisym; <⇒≱; ^-monoˡ-<; ^-monoˡ-≤; m+[n∸m]≡n)
open import Data.Fin.Properties using (_≟_)
import Data.Fin.Base as Fin
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst; subst₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open CommutativeRing Field using (0#; +-identityʳ; +-identityˡ) renaming (_+_ to _+ᶠ_)
import Matrix.Kronecker (CommutativeRing.commutativeSemiring Field) as KR
open import Matrix.BlockCat (CommutativeRing.semiring Field) using (vcat; hcat; vcat-·; ·-hcat; hcat-vcat; vcat-cong; hcat-cong)
open import Matrix.BlockDiagonal Field using (bd-I)
open import Freyd.RingBridge Field using (zero-·)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-left; Id-right)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-identity)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.RankSum isField inverse nontrivial using (rank-through)
open import LinearAlgebra.RowBasis isField inverse nontrivial using (module Factorization)
open import LinearAlgebra.KroneckerRank isField inverse nontrivial using (rank-productˡ; kronecker-rank)

private
  ≈-refl : ∀ {m n} {A : Matrix m n} → A ≈ A
  ≈-refl _ _ = refl

  Id≋I : ∀ k → Id k ≈ KR.I {k}
  Id≋I (N.suc k) Fin.zero Fin.zero = refl
  Id≋I (N.suc k) Fin.zero (Fin.suc j) = refl
  Id≋I (N.suc k) (Fin.suc i) Fin.zero = refl
  Id≋I (N.suc k) (Fin.suc i) (Fin.suc j) = Id≋I k i j

------------------------------------------------------------------------
-- Restriction and monotonicity

infix 4 _≼_
-- A ≼ B: A is obtained from B by row and column operations, A ≈ L·B·R.
_≼_ : ∀ {m n m′ n′} → Matrix m n → Matrix m′ n′ → Set
_≼_ {m} {n} {m′} {n′} A B = Σ (Matrix m m′) λ L → Σ (Matrix n′ n) λ R → (L ∙ B) ∙ R ≈ A

≼-refl : ∀ {m n} (A : Matrix m n) → A ≼ A
≼-refl {m} {n} A = Id m , Id n , ≈-trans (Id-right (Id m ∙ A)) (Id-left A)

≼-trans : ∀ {m n m′ n′ m″ n″} {A : Matrix m n} {B : Matrix m′ n′} {C : Matrix m″ n″} → A ≼ B → B ≼ C → A ≼ C
≼-trans {C = C} (L , R , e) (L′ , R′ , e′) = L ∙ L′ , R′ ∙ R ,
  ≈-trans (∙-congˡ (R′ ∙ R) (∙-assoc L L′ C))
  (≈-trans (≈-sym (∙-assoc (L ∙ (L′ ∙ C)) R′ R))
  (≈-trans (∙-congˡ R (∙-assoc L (L′ ∙ C) R′))
  (≈-trans (∙-congˡ R (∙-congʳ L e′)) e)))

mono : ∀ {m n m′ n′} (L : Matrix m m′) (A : Matrix m′ n′) (R : Matrix n′ n) → Solve.rank ((L ∙ A) ∙ R) ≤ Solve.rank A
mono L A R = ≤-trans (Product.rank-productʳ (L ∙ A) R) (rank-productˡ L A)

rank-mono : ∀ {m n m′ n′} {A : Matrix m n} {B : Matrix m′ n′} → A ≼ B → Solve.rank A ≤ Solve.rank B
rank-mono {B = B} (L , R , e) = subst (_≤ Solve.rank B) (rank-cong e) (mono L B R)

------------------------------------------------------------------------
-- Block diagonal sum

-- diag A B = [[A, 0], [0, B]]; for square blocks this is `Matrix.BlockDiagonal.bd`.
diag : ∀ {a b c d} → Matrix a b → Matrix c d → Matrix (a + c) (b + d)
diag {a} {b} {c} {d} A B = vcat (hcat A (KR.O {a} {d})) (hcat (KR.O {c} {b}) B)

diag-cong : ∀ {a b c d} {A A′ : Matrix a b} {B B′ : Matrix c d} → A ≈ A′ → B ≈ B′ → diag A B ≈ diag A′ B′
diag-cong {a} {b} {c} {d} e f = vcat-cong (hcat-cong e (≈-refl {A = KR.O {a} {d}})) (hcat-cong (≈-refl {A = KR.O {c} {b}}) f)

-- Block diagonals multiply blockwise.
diag-∙ : ∀ {a b c d e f} (X : Matrix a b) (Y : Matrix c d) (Z : Matrix b e) (W : Matrix d f) →
  diag X Y ∙ diag Z W ≈ diag (X ∙ Z) (Y ∙ W)
diag-∙ {a} {b} {c} {d} {e} {f} X Y Z W =
  ≈-trans (vcat-· (hcat X (KR.O {a} {d})) (hcat (KR.O {c} {b}) Y) (diag Z W)) (vcat-cong top bottom)
  where
  top : hcat X (KR.O {a} {d}) ∙ diag Z W ≈ hcat (X ∙ Z) (KR.O {a} {f})
  top i j = trans (hcat-vcat X KR.O (hcat Z KR.O) (hcat KR.O W) i j)
    (trans (cong₂ _+ᶠ_ (·-hcat X Z KR.O i j) (zero-· {a} {d} (hcat KR.O W) i j))
    (trans (+-identityʳ _) (hcat-cong (≈-refl {A = X ∙ Z}) (KR.·-zeroʳ {a} {b} {f} X) i j)))
  bottom : hcat (KR.O {c} {b}) Y ∙ diag Z W ≈ hcat (KR.O {c} {e}) (Y ∙ W)
  bottom i j = trans (hcat-vcat KR.O Y (hcat Z KR.O) (hcat KR.O W) i j)
    (trans (cong₂ _+ᶠ_ (zero-· {c} {b} (hcat Z KR.O) i j) (·-hcat Y KR.O W i j))
    (trans (+-identityˡ _) (hcat-cong (KR.·-zeroʳ {c} {d} {e} Y) (≈-refl {A = Y ∙ W}) i j)))

diag-Id : ∀ a b → diag (Id a) (Id b) ≈ Id (a + b)
diag-Id a b = ≈-trans (diag-cong (Id≋I a) (Id≋I b)) (≈-trans (bd-I {a} {b}) (≈-sym (Id≋I (a + b))))

diag-mono : ∀ {a b c d a′ b′ c′ d′} {A : Matrix a b} {B : Matrix a′ b′} {C : Matrix c d} {D : Matrix c′ d′} →
  A ≼ B → C ≼ D → diag A C ≼ diag B D
diag-mono {B = B} {D = D} (L , R , e) (L′ , R′ , e′) = diag L L′ , diag R R′ ,
  ≈-trans (∙-congˡ (diag R R′) (diag-∙ L L′ B D)) (≈-trans (diag-∙ (L ∙ B) (L′ ∙ D) R R′) (diag-cong e e′))

⊗-mono : ∀ {a b c d a′ b′ c′ d′} {A : Matrix a b} {B : Matrix a′ b′} {C : Matrix c d} {D : Matrix c′ d′} →
  A ≼ B → C ≼ D → A KR.⊗ C ≼ B KR.⊗ D
⊗-mono {B = B} {D = D} (L , R , e) (L′ , R′ , e′) = L KR.⊗ L′ , R KR.⊗ R′ ,
  ≈-trans (∙-congˡ (R KR.⊗ R′) (KR.mixed-product L L′ B D)) (≈-trans (KR.mixed-product (L ∙ B) (L′ ∙ D) R R′) (KR.⊗-cong e e′))

module _ {a b c d} (A : Matrix a b) (B : Matrix c d) where
  private
    module FA = Factorization A
    module FB = Factorization B

  rank-diag : Solve.rank (diag A B) ≡ Solve.rank A + Solve.rank B
  rank-diag = ≤-antisym upper lower
    where
    split : diag A B ≈ diag FA.F FB.F ∙ diag FA.R FB.R
    split = ≈-trans (diag-cong FA.factor FB.factor) (≈-sym (diag-∙ FA.F FB.F FA.R FB.R))
    upper : Solve.rank (diag A B) ≤ Solve.rank A + Solve.rank B
    upper = subst (Solve.rank (diag A B) ≤_) (cong₂ _+_ FA.rank-r FB.rank-r)
      (≤-trans (≤-reflexive (rank-cong split)) (rank-through (diag FA.F FB.F) (diag FA.R FB.R)))
    sandwich : (diag FA.G FB.G ∙ diag A B) ∙ diag FA.S FB.S ≈ Id (FA.r + FB.r)
    sandwich = ≈-trans (∙-congˡ (diag FA.S FB.S) (diag-∙ FA.G FB.G A B))
      (≈-trans (diag-∙ (FA.G ∙ A) (FB.G ∙ B) FA.S FB.S)
      (≈-trans (diag-cong FA.sandwich FB.sandwich) (diag-Id FA.r FB.r)))
    lower : Solve.rank A + Solve.rank B ≤ Solve.rank (diag A B)
    lower = subst (_≤ Solve.rank (diag A B)) (trans (rank-identity _) (cong₂ _+_ FA.rank-r FB.rank-r))
      (≤-trans (≤-reflexive (sym (rank-cong sandwich))) (mono (diag FA.G FB.G) (diag A B) (diag FA.S FB.S)))

------------------------------------------------------------------------
-- For matrices, rank decides restriction

private
  -- [I 0] · [I; 0] = I through any larger inner dimension.
  pad : ∀ {r s} → r ≤ s → Σ (Matrix r s) λ P → Σ (Matrix s r) λ Q → P ∙ Q ≈ Id r
  pad {r} {s} le = subst (λ t → Σ (Matrix r t) λ P → Σ (Matrix t r) λ Q → P ∙ Q ≈ Id r) (m+[n∸m]≡n le) (block (s N.∸ r))
    where
    block : ∀ d → Σ (Matrix r (r + d)) λ P → Σ (Matrix (r + d) r) λ Q → P ∙ Q ≈ Id r
    block d = hcat (Id r) (KR.O {r} {d}) , vcat (Id r) (KR.O {d} {r}) , λ i j →
      trans (hcat-vcat (Id r) (KR.O {r} {d}) (Id r) (KR.O {d} {r}) i j)
      (trans (cong₂ _+ᶠ_ (Id-left (Id r) i j) (zero-· {r} {d} (KR.O {d} {r}) i j)) (+-identityʳ _))

-- A = F_A·R_A = F_A·P·(G_B·B·S_B)·Q·R_A with P·Q = I.
from-rank : ∀ {m n m′ n′} (A : Matrix m n) (B : Matrix m′ n′) → Solve.rank A ≤ Solve.rank B → A ≼ B
from-rank A B le = L , R , eq
  where
  module FA = Factorization A
  module FB = Factorization B
  padding = pad (subst₂ _≤_ (sym FA.rank-r) (sym FB.rank-r) le)
  P = proj₁ padding
  Q = proj₁ (proj₂ padding)
  L = (FA.F ∙ P) ∙ FB.G
  R = (FB.S ∙ Q) ∙ FA.R
  inner : (FB.G ∙ B) ∙ R ≈ Q ∙ FA.R
  inner = ≈-trans (∙-congʳ (FB.G ∙ B) (∙-assoc FB.S Q FA.R))
    (≈-trans (≈-sym (∙-assoc (FB.G ∙ B) FB.S (Q ∙ FA.R)))
    (≈-trans (∙-congˡ (Q ∙ FA.R) FB.sandwich) (Id-left (Q ∙ FA.R))))
  outer : (FA.F ∙ P) ∙ (Q ∙ FA.R) ≈ A
  outer = ≈-trans (∙-assoc FA.F P (Q ∙ FA.R))
    (≈-trans (∙-congʳ FA.F (≈-sym (∙-assoc P Q FA.R)))
    (≈-trans (∙-congʳ FA.F (∙-congˡ FA.R (proj₂ (proj₂ padding))))
    (≈-trans (∙-congʳ FA.F (Id-left FA.R)) (≈-sym FA.factor))))
  eq : (L ∙ B) ∙ R ≈ A
  eq = ≈-trans (∙-congˡ R (∙-assoc (FA.F ∙ P) FB.G B))
    (≈-trans (∙-assoc (FA.F ∙ P) (FB.G ∙ B) R) (≈-trans (∙-congʳ (FA.F ∙ P) inner) outer))

------------------------------------------------------------------------
-- Kronecker powers

rank-power : ∀ {m n} k (A : Matrix m n) → Solve.rank (KR.power k A) ≡ Solve.rank A ^ k
rank-power N.zero A = trans (rank-cong unit) (rank-identity 1)
  where
  unit : KR.power 0 A ≈ Id 1
  unit Fin.zero Fin.zero = refl
rank-power (N.suc k) A = trans (kronecker-rank A (KR.power k A)) (cong (Solve.rank A *_) (rank-power k A))

-- A rank comparison between X and Y transfers to all their Kronecker powers, in both directions.
power-from-rank : ∀ {m n m′ n′} (X : Matrix m n) (Y : Matrix m′ n′) → Solve.rank X ≤ Solve.rank Y →
  ∀ k → KR.power k X ≼ KR.power k Y
power-from-rank X Y le k = from-rank (KR.power k X) (KR.power k Y)
  (subst₂ _≤_ (sym (rank-power k X)) (sym (rank-power k Y)) (^-monoˡ-≤ k le))

power-obstruction : ∀ {m n m′ n′} (X : Matrix m n) (Y : Matrix m′ n′) → Solve.rank Y < Solve.rank X →
  ∀ k → ¬ (KR.power (N.suc k) X ≼ KR.power (N.suc k) Y)
power-obstruction X Y lt k r = <⇒≱
  (subst₂ _<_ (sym (rank-power (N.suc k) Y)) (sym (rank-power (N.suc k) X)) (^-monoˡ-< (N.suc k) lt)) (rank-mono r)
