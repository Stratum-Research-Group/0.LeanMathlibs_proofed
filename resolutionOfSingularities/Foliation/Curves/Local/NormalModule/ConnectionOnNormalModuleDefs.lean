import Foliation.Curves.Local.NormalModule.DenseBlockData
import Foliation.Curves.Local.NormalModule.LieDerivativeConnection
import Foliation.Curves.Local.NormalModule.ExponentArithmetic

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

def ContinuousGaloisMaps (K : IntermediateField k Ω) (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (h h' : Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : algClosureInCompletion K, ‖h - a‖ < ε ∧ ‖h' - ((σ a : algClosureInCompletion K) : Ω)‖ < ε

variable (K) in

def derivationRestrictKa : Derivation k Ω Ω →ₗ[Ω] Derivation k (algClosureInCompletion K) Ω where
  toFun θ := θ.compAlgebraMap (algClosureInCompletion K)
  map_add' θ θ' := by ext a; simp
  map_smul' c θ := by ext a; simp

@[simp] theorem derivationRestrictKa_apply (θ : Derivation k Ω Ω) (a : algClosureInCompletion K) : derivationRestrictKa K θ a = θ (a : Ω) := rfl

variable (K) in

def boundedDerivationsRestricted : Submodule Ω (Derivation k (algClosureInCompletion K) Ω) := (boundedDerivations k Ω).map (derivationRestrictKa K)

variable (K) in

def normalSubmodule : Submodule Ω (DerivationDual k (algClosureInCompletion K) Ω) := (boundedDerivationsRestricted K).dualAnnihilator

def differentialOf (K : IntermediateField k Ω) (h : Ω) : DerivationDual k (algClosureInCompletion K) Ω := by
  classical exact if hh : h ∈ algClosureInCompletion K then dform (k := k) (KK := Ω) (⟨h, hh⟩ : algClosureInCompletion K) else 0

def DenseBlockData.IsDerivationBounded {F : MonomialFrame K} (S : DenseBlockData F) : Prop :=
  ⊥ < derivationOrderOn (algClosureInCompletion K) (fun a => ((S.derivation a : algClosureInCompletion K) : Ω))

namespace DenseBlockData

variable {F : MonomialFrame K} (S : DenseBlockData F)

def relativeDerivations : Submodule Ω (Derivation k (algClosureInCompletion K) Ω) where
  carrier := {θ | ∀ a : algClosureInCompletion K, (a : Ω) ∈ S.towerTopField → θ a = 0}
  zero_mem' := by intro a _; simp
  add_mem' := by intro θ θ' hθ hθ' a ha; simp [hθ a ha, hθ' a ha]
  smul_mem' := by intro c θ hθ a ha; simp [hθ a ha]

def restrictToRelative (ω : DerivationDual k (algClosureInCompletion K) Ω) : Module.Dual Ω S.relativeDerivations := ω ∘ₗ S.relativeDerivations.subtype

def relativeDifferentialDense (l : Fin S.trdeg) : Module.Dual Ω S.relativeDerivations := S.restrictToRelative (differentialOf K (S.denseBlock l))

def liftToNormal (lam : Module.Dual Ω S.relativeDerivations) : DerivationDual k (algClosureInCompletion K) Ω := by
  classical exact if h : ∃ ω ∈ normalSubmodule K, S.restrictToRelative ω = lam then h.choose else 0

def normalConnection (hext : ExtendsDerivation S.derivation S.extendedDerivation) (lam : Module.Dual Ω S.relativeDerivations) : Module.Dual Ω S.relativeDerivations :=
  S.restrictToRelative (lieDeriv hext (S.liftToNormal lam))

def partialDenseDerivation (q : Fin S.trdeg) : Derivation k (algClosureInCompletion K) Ω := (Algebra.linearMap (algClosureInCompletion K) Ω).compDer (S.partialDense q)

def PartialDenseExists : Prop :=
  ∀ q : Fin S.trdeg, ∃ θ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K),
    (∀ a : S.towerTopField, derivationToFun θ a = 0) ∧ ∀ l, derivationToFun θ (S.denseBlock l) = if l = q then 1 else 0

def IsTowerTopGaloisStable : Prop :=
  ∀ σ ∈ decompositionGroup K, ∀ a : algClosureInCompletion K, (a : Ω) ∈ S.towerTopField → ((σ a : algClosureInCompletion K) : Ω) ∈ S.towerTopField

end DenseBlockData

def residueInKappa (F : MonomialFrame K) (a : Ω) : Ω := by
  classical exact if h : ∃ c ∈ residueCoordAlgClosure F, ‖a - c‖ < 1 then h.choose else 0

def newtonSlopeOfCoeffs {n : ℕ} (α : Fin n → Ω) : EReal := newtonSlope n (fun q => addVal (α q))

def residueNormalizedCoeffs (F : MonomialFrame K) {n : ℕ} (α : Fin n → Ω) (s0 : ℝ) : Fin n → Ω :=
  fun q => residueInKappa F (α q * F.valuePow (-(((n : ℝ) - q) * s0)))

def DenseBlockData.residueConnectionMatrix {F : MonomialFrame K} (S : DenseBlockData F) (zd : BlockData Ω S.trdeg) (C s0 : ℝ) :
    Matrix (Fin S.trdeg) (Fin S.trdeg) Ω :=
  fun i q => residueInKappa F (S.normalizedEvalConnection zd C s0 i q)

end

end Foliation.Curves.Local.NormalModule
