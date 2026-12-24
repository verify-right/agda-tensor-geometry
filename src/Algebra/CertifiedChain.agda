{-# OPTIONS --safe --without-K #-}
-- Global resource bounds from local certificates: running a list of stages.
--
-- `Algebra.ResourceComposition` gives the composition law for two stages. A certified pipeline is a list
-- of stages, each with its own profile, and the global certificate is the fold:
--     `run`            run [p₁, …, pₙ] = p₁ ∙ (p₂ ∙ ⋯ ∙ id);
--     `run-++`         run (ps ++ qs) = run ps ∙ run qs — the law of a homomorphism from lists,
--                      so local certificates assemble into a global one however the pipeline is split.
--                      This is the composition half of the certification claim: regrouping the stages
--                      cannot change the bound.
--     `chain-work`     total work is the sum of the stages' work;
--     `chain-retain`   retention is the sum of the stages' retention;
--     `chain-peak`     peak memory is at most the sum of the stages' peaks — an inequality, not an
--                      equality, because a stage's peak overlaps what earlier stages still retain;
--     `chain-lip`      the global error-amplification factor is the product of the stages' factors.
-- `chain-lip` is the same law as `HN.AdjunctionDefect.transport`, which multiplies a rank-Lipschitz
-- budget B by a map's factor k: composing stages multiplies the factors, and the fold's `lip` component
-- is exactly that product. Because the product of naturals is commutative, the order of the stages does
-- not affect it, even though `_∙_` composes the factors in reverse.
-- Scope. These are bounds on a profile, an accounting object. That a program's actual time, memory or
-- error match its profile is a separate obligation about that program, not proved here.
module Algebra.CertifiedChain where

open import Algebra.Bundles using (Semigroup)
open import Algebra.FoldMap using (IsFoldMap; ++-homoˡ)
import Algebra.LeftIdentityMonoid as LeftIdentityMonoid
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _⊔_; _≤_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; _++_; map; sum; product)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Algebra.ResourceComposition using (Profile; profile; work; peak; retain; err; lip; _∙_; id; ∙-assoc; ∙-identityˡ; peak-≤-sum)

∙-semigroup : Semigroup 0ℓ 0ℓ
∙-semigroup = record { Carrier = Profile ; _≈_ = _≡_ ; _∙_ = _∙_ ; isSemigroup = record
  { isMagma = PE.isMagma _∙_ ; assoc = ∙-assoc } }

run : List Profile → Profile
run [] = id
run (p ∷ ps) = p ∙ run ps

-- Splitting a pipeline does not change its certificate.
run-++ : ∀ ps qs → run (ps ++ qs) ≡ run ps ∙ run qs
run-++ = ++-homoˡ ∙-semigroup ∙-identityˡ {h = run} PE.refl (λ _ _ → PE.refl)

-- Profiles do not form a monoid, because f ∙ id = f needs retain f ≤ peak f. They do up to the equality
-- f ∙ id = g ∙ id, and `run` is a foldMap into that monoid. Its values satisfy the missing law.
module Settled = LeftIdentityMonoid ∙-semigroup id ∙-identityˡ

run-isFoldMap : IsFoldMap Settled.monoid (λ p → p) run
run-isFoldMap = Settled.isFoldMap PE.refl (λ _ _ → PE.refl)

run-∙-id : ∀ ps → run ps ∙ id ≡ run ps
run-∙-id = Settled.h-settled {g = λ p → p} PE.refl (λ _ _ → PE.refl)

chain-work : ∀ ps → work (run ps) ≡ sum (map work ps)
chain-work [] = PE.refl
chain-work (p ∷ ps) = PE.cong (work p +_) (chain-work ps)

chain-retain : ∀ ps → retain (run ps) ≡ sum (map retain ps)
chain-retain [] = PE.refl
chain-retain (p ∷ ps) = PE.cong (retain p +_) (chain-retain ps)

chain-lip : ∀ ps → lip (run ps) ≡ product (map lip ps)
chain-lip [] = PE.refl
chain-lip (p ∷ ps) = PE.trans (PE.cong (_* lip p) (chain-lip ps)) (NP.*-comm (product (map lip ps)) (lip p))

-- Peak memory: bounded by the sum of the stages' peaks, since each stage's peak is charged on top of
-- what the earlier stages retain, and retention is bounded by peak.
chain-peak : ∀ ps → (∀ p → retain p ≤ peak p) → peak (run ps) ≤ sum (map peak ps)
chain-peak [] inv = NP.≤-refl
chain-peak (p ∷ ps) inv =
  NP.≤-trans (NP.⊔-least (NP.m≤m+n (peak p) (sum (map peak ps)))
                         (NP.+-mono-≤ (inv p) (chain-peak ps inv)))
             NP.≤-refl
