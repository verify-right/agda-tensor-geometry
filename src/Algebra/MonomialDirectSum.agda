{-# OPTIONS --safe --without-K #-}
-- The direct sum of two matrices presented by scaled unit rows is presented by scaled unit rows.
--
-- If A : m × n has Rk_A scaled rows and B : p × q has Rk_B, then dsum A B (`Matrix.DirectSum`) has Rk_A + Rk_B: the
-- scaled rows of A, then those of B, with the scalars sₐ and sᵦ concatenated.
-- Hence the t-orders of the direct sum are the concatenation of the orders (`Algebra.SpecializationProfile.DirectSum`).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.UniformizerValuation using (Uniformizer)
module Algebra.MonomialDirectSum {c ℓ} (R : CommutativeRing c ℓ) (U : Uniformizer R) where

open CommutativeRing R hiding (zero)
open import Algebra.MonomialMinors R U using (Monomial)
open import Matrix.DirectSum R using (dsum; Zm)
open import Matrix.Base semiring using (Matrix; I)
open import Matrix.BlockCat semiring using (vcat; hcat; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ; fin-cases)
open import Matrix.IdentityBlocks semiring using (I-ll; I-rr; I-lr; I-rl)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Nat.Base using () renaming (_+_ to _+ℕ_)
open import Data.Fin.Base as Fin using (Fin; splitAt; _↑ˡ_; _↑ʳ_)
import Data.Fin.Properties as FP
open import Data.Sum.Base using (inj₁; inj₂; [_,_])
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; _≢_)

-- f on the first Ra positions, g on the next Rb.
pair : ∀ {x} {X : Set x} {Ra Rb} (f : Fin Ra → X) (g : Fin Rb → X) → Fin (Ra +ℕ Rb) → X
pair {Ra = Ra} f g x = [ f , g ] (splitAt Ra x)

pair-prop : ∀ {x} {X : Set x} {Ra Rb} (P′ : X → Set ℓ) (f : Fin Ra → X) (g : Fin Rb → X) →
  (∀ a → P′ (f a)) → (∀ b → P′ (g b)) → ∀ x → P′ (pair f g x)
pair-prop {Ra = Ra} P′ f g hf hg x with splitAt Ra x
... | inj₁ a = hf a
... | inj₂ b = hg b

pair-↑ˡ : ∀ {x} {X : Set x} {Ra Rb} (f : Fin Ra → X) (g : Fin Rb → X) a → pair f g (a ↑ˡ Rb) ≡ f a
pair-↑ˡ {Ra = Ra} {Rb} f g a rewrite FP.splitAt-↑ˡ Ra a Rb = P.refl

pair-↑ʳ : ∀ {x} {X : Set x} {Ra Rb} (f : Fin Ra → X) (g : Fin Rb → X) b → pair f g (Ra ↑ʳ b) ≡ g b
pair-↑ʳ {Ra = Ra} {Rb} f g b rewrite FP.splitAt-↑ʳ Ra Rb b = P.refl

module _ {m n p q RA RB} {A : Matrix m n} {B : Matrix p q} (MA : Monomial A RA) (MB : Monomial B RB) where
  private
    module MA = Monomial MA
    module MB = Monomial MB

  dsum-monomial : Monomial (dsum A B) (RA +ℕ RB)
  dsum-monomial = record
    { ι = pair (λ a → MA.ι a ↑ˡ p) (λ b → m ↑ʳ MB.ι b)
    ; κ = pair (λ a → MA.κ a ↑ˡ q) (λ b → n ↑ʳ MB.κ b)
    ; s = pair MA.s MB.s
    ; s-nz = pair-prop (λ z → ¬ (z ≈ 0#)) MA.s MB.s MA.s-nz MB.s-nz
    ; C = dsum MA.C MB.C
    ; row = row
    ; diag = diag
    ; outside = outside
    }
    where
    row : ∀ x v → dsum A B (pair (λ a → MA.ι a ↑ˡ p) (λ b → m ↑ʳ MB.ι b) x) v ≈ pair MA.s MB.s x * dsum MA.C MB.C x v
    row = fin-cases RA RB _ left right
      where
      left : ∀ a v → dsum A B (pair (λ a → MA.ι a ↑ˡ p) (λ b → m ↑ʳ MB.ι b) (a ↑ˡ RB)) v ≈ pair MA.s MB.s (a ↑ˡ RB) * dsum MA.C MB.C (a ↑ˡ RB) v
      left a v rewrite pair-↑ˡ (λ a → MA.ι a ↑ˡ p) (λ b → m ↑ʳ MB.ι b) a | pair-↑ˡ MA.s MB.s a
        | vcat-↑ˡ (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B) (MA.ι a) v | vcat-↑ˡ (hcat MA.C (Zm {RA} {q})) (hcat (Zm {RB} {n}) MB.C) a v =
        fin-cases n q (λ v → hcat A (Zm {m} {q}) (MA.ι a) v ≈ MA.s a * hcat MA.C (Zm {RA} {q}) a v)
          (λ c → P.subst₂ _≈_ (P.sym (hcat-↑ˡ A (Zm {m} {q}) (MA.ι a) c)) (P.cong (MA.s a *_) (P.sym (hcat-↑ˡ MA.C (Zm {RA} {q}) a c))) (MA.row a c))
          (λ d → P.subst₂ _≈_ (P.sym (hcat-↑ʳ A (Zm {m} {q}) (MA.ι a) d)) (P.cong (MA.s a *_) (P.sym (hcat-↑ʳ MA.C (Zm {RA} {q}) a d))) (sym (zeroʳ _)))
          v
      right : ∀ b v → dsum A B (pair (λ a → MA.ι a ↑ˡ p) (λ b → m ↑ʳ MB.ι b) (RA ↑ʳ b)) v ≈ pair MA.s MB.s (RA ↑ʳ b) * dsum MA.C MB.C (RA ↑ʳ b) v
      right b v rewrite pair-↑ʳ (λ a → MA.ι a ↑ˡ p) (λ b → m ↑ʳ MB.ι b) b | pair-↑ʳ MA.s MB.s b
        | vcat-↑ʳ (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B) (MB.ι b) v | vcat-↑ʳ (hcat MA.C (Zm {RA} {q})) (hcat (Zm {RB} {n}) MB.C) b v =
        fin-cases n q (λ v → hcat (Zm {p} {n}) B (MB.ι b) v ≈ MB.s b * hcat (Zm {RB} {n}) MB.C b v)
          (λ c → P.subst₂ _≈_ (P.sym (hcat-↑ˡ (Zm {p} {n}) B (MB.ι b) c)) (P.cong (MB.s b *_) (P.sym (hcat-↑ˡ (Zm {RB} {n}) MB.C b c))) (sym (zeroʳ _)))
          (λ d → P.subst₂ _≈_ (P.sym (hcat-↑ʳ (Zm {p} {n}) B (MB.ι b) d)) (P.cong (MB.s b *_) (P.sym (hcat-↑ʳ (Zm {RB} {n}) MB.C b d))) (MB.row b d))
          v

    diag : ∀ x y → dsum MA.C MB.C x (pair (λ a → MA.κ a ↑ˡ q) (λ b → n ↑ʳ MB.κ b) y) ≈ I x y
    diag = fin-cases RA RB _ (λ a → fin-cases RA RB _ (LL a) (LR a)) (λ b → fin-cases RA RB _ (RL b) (RR b))
      where
      LL : ∀ a a′ → dsum MA.C MB.C (a ↑ˡ RB) (pair (λ a → MA.κ a ↑ˡ q) (λ b → n ↑ʳ MB.κ b) (a′ ↑ˡ RB)) ≈ I (a ↑ˡ RB) (a′ ↑ˡ RB)
      LL a a′ rewrite pair-↑ˡ (λ a → MA.κ a ↑ˡ q) (λ b → n ↑ʳ MB.κ b) a′ | vcat-↑ˡ (hcat MA.C (Zm {RA} {q})) (hcat (Zm {RB} {n}) MB.C) a (MA.κ a′ ↑ˡ q)
        | hcat-↑ˡ MA.C (Zm {RA} {q}) a (MA.κ a′) = trans (MA.diag a a′) (sym (I-ll RB a a′))
      LR : ∀ a b → dsum MA.C MB.C (a ↑ˡ RB) (pair (λ a → MA.κ a ↑ˡ q) (λ b → n ↑ʳ MB.κ b) (RA ↑ʳ b)) ≈ I (a ↑ˡ RB) (RA ↑ʳ b)
      LR a b rewrite pair-↑ʳ (λ a → MA.κ a ↑ˡ q) (λ b → n ↑ʳ MB.κ b) b | vcat-↑ˡ (hcat MA.C (Zm {RA} {q})) (hcat (Zm {RB} {n}) MB.C) a (n ↑ʳ MB.κ b)
        | hcat-↑ʳ MA.C (Zm {RA} {q}) a (MB.κ b) = sym (I-lr RB a b)
      RL : ∀ b a → dsum MA.C MB.C (RA ↑ʳ b) (pair (λ a → MA.κ a ↑ˡ q) (λ b → n ↑ʳ MB.κ b) (a ↑ˡ RB)) ≈ I (RA ↑ʳ b) (a ↑ˡ RB)
      RL b a rewrite pair-↑ˡ (λ a → MA.κ a ↑ˡ q) (λ b → n ↑ʳ MB.κ b) a | vcat-↑ʳ (hcat MA.C (Zm {RA} {q})) (hcat (Zm {RB} {n}) MB.C) b (MA.κ a ↑ˡ q)
        | hcat-↑ˡ (Zm {RB} {n}) MB.C b (MA.κ a) = sym (I-rl RB a b)
      RR : ∀ b b′ → dsum MA.C MB.C (RA ↑ʳ b) (pair (λ a → MA.κ a ↑ˡ q) (λ b → n ↑ʳ MB.κ b) (RA ↑ʳ b′)) ≈ I (RA ↑ʳ b) (RA ↑ʳ b′)
      RR b b′ rewrite pair-↑ʳ (λ a → MA.κ a ↑ˡ q) (λ b → n ↑ʳ MB.κ b) b′ | vcat-↑ʳ (hcat MA.C (Zm {RA} {q})) (hcat (Zm {RB} {n}) MB.C) b (n ↑ʳ MB.κ b′)
        | hcat-↑ʳ (Zm {RB} {n}) MB.C b (MB.κ b′) = trans (MB.diag b b′) (sym (I-rr RA b b′))

    outside : ∀ r → (∀ x → pair (λ a → MA.ι a ↑ˡ p) (λ b → m ↑ʳ MB.ι b) x ≢ r) → ∀ v → dsum A B r v ≈ 0#
    outside = fin-cases m p _ left right
      where
      left : ∀ i → (∀ x → pair (λ a → MA.ι a ↑ˡ p) (λ b → m ↑ʳ MB.ι b) x ≢ i ↑ˡ p) → ∀ v → dsum A B (i ↑ˡ p) v ≈ 0#
      left i ne v rewrite vcat-↑ˡ (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B) i v =
        fin-cases n q (λ v → hcat A (Zm {m} {q}) i v ≈ 0#)
          (λ c → P.subst (_≈ 0#) (P.sym (hcat-↑ˡ A (Zm {m} {q}) i c)) (MA.outside i niA c))
          (λ d → P.subst (_≈ 0#) (P.sym (hcat-↑ʳ A (Zm {m} {q}) i d)) refl) v
        where
        niA : ∀ a → MA.ι a ≢ i
        niA a eq = ne (a ↑ˡ RB) (P.trans (pair-↑ˡ (λ a → MA.ι a ↑ˡ p) (λ b → m ↑ʳ MB.ι b) a) (P.cong (_↑ˡ p) eq))
      right : ∀ j → (∀ x → pair (λ a → MA.ι a ↑ˡ p) (λ b → m ↑ʳ MB.ι b) x ≢ m ↑ʳ j) → ∀ v → dsum A B (m ↑ʳ j) v ≈ 0#
      right j ne v rewrite vcat-↑ʳ (hcat A (Zm {m} {q})) (hcat (Zm {p} {n}) B) j v =
        fin-cases n q (λ v → hcat (Zm {p} {n}) B j v ≈ 0#)
          (λ c → P.subst (_≈ 0#) (P.sym (hcat-↑ˡ (Zm {p} {n}) B j c)) refl)
          (λ d → P.subst (_≈ 0#) (P.sym (hcat-↑ʳ (Zm {p} {n}) B j d)) (MB.outside j niB d)) v
        where
        niB : ∀ b → MB.ι b ≢ j
        niB b eq = ne (RA ↑ʳ b) (P.trans (pair-↑ʳ (λ a → MA.ι a ↑ˡ p) (λ b → m ↑ʳ MB.ι b) b) (P.cong (m ↑ʳ_) eq))
