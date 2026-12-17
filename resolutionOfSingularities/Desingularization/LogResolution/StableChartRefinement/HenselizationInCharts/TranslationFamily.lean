import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ThickLocalUniformization.HenselFactorOfActionDefs
import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.HahnEmbedding.GradedTrivialAutomorphisms
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Henselization.HenselizationOverGround
open IntermediateField Cardinal
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure IsCardinalSaturated (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (c : Cardinal.{u}) : Prop where
  inf : ℵ₀ < c
  ext : ∀ (L : IntermediateField k Ω), #L < c → ∀ σ : L →ₐ[k] Ω, (∀ z : L, ‖σ z‖ = ‖(z : Ω)‖) →
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : L, j z = σ z
  gauss : ∀ (L : IntermediateField k Ω), #L < c → ∀ (n : ℕ) (r : Fin n → ℝ≥0), (∀ i, 0 < r i) →
    ∃ b : Fin n → Ω, IsGaussTuple (normValuation Ω) L.val b r

variable {K : IntermediateField k Ω}

def IsParamShift (C : ValuationChart (normValuation Ω) K) (j : Fin C.c) (P : K →ₐ[k] Ω) (b : Ω) (Q : K →ₐ[k] Ω) : Prop :=
  (∃ θ : ℝ, θ < 1 ∧ ∀ f : K, (f : Ω) ∈ C.R → ‖Q f - P f‖ ≤ θ) ∧
    ∀ i (f : K), (f : Ω) = C.coords i → Q f = P f + if i = Sum.inr (Sum.inl j) then b else 0

def HasGradedTrivialShifts (C : ValuationChart (normValuation Ω) K) (j : Fin C.c) (r : ℝ≥0) : Prop :=
  ∀ P b, PreservesValuation (normValuation Ω) P → ‖b‖₊ ≤ r → ∃ Q, IsParamShift C j P b Q ∧ Desingularization.AbsorbingWords.SameGraded P Q

def IsSeparatingRadius (C : ValuationChart (normValuation Ω) K) (j : Fin C.c) (r : ℝ≥0) : Prop :=
  0 < r ∧ r < 1 ∧ HasGradedTrivialShifts C j r ∧
    ∀ P b Q, PreservesValuation (normValuation Ω) P → IsGaussTuple (normValuation Ω) P ![b] (fun _ => r) → IsParamShift C j P b Q → ¬ Desingularization.LogResolution.PushedBall.IsNear P Q

def IsTransportByAutomorphism (γ : Ω ≃ₐ[k] Ω) {N : ℕ} (a : Fin N → Ω) (b : Bool) (a' : Fin N → Ω) (Q Q' : K →ₐ[k] Ω) : Prop :=
  ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ f : K, j f = Q f) ∧ (∀ i, j (a i) = a' i) ∧
    ∀ f : K, Q' f = j ((if b then γ else γ.symm) f)

def IsActionByPresentedFunction (g : Subfield Ω) (K : IntermediateField k Ω) (act : (K →ₐ[k] Ω) → (Fin 1 → Ω) → (K →ₐ[k] Ω)) : Prop :=
  ∀ [Algebra g (Desingularization.restrict (normValuation Ω) K).integer],
    (∀ c : g, (((algebraMap g (Desingularization.restrict (normValuation Ω) K).integer c : (Desingularization.restrict (normValuation Ω) K).integer) : K) : Ω) = c) →
    ∀ f : K, f ≠ 0 → ∃ c : (Desingularization.restrict (normValuation Ω) K).integer, Desingularization.restrict (normValuation Ω) K (c : K) = 1 ∧
      ∃ G : (MvPolynomial (Fin 1) (Desingularization.restrict (normValuation Ω) K).integer →+* Ω) → Ω,
        Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.IsPresentedFunctionWithResidue g (smallConstantsIdeal (Desingularization.restrict (normValuation Ω) K) 1) G (MvPolynomial.C c) ∧
        ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) →
          act P s f = P f * G (MvPolynomial.eval₂Hom ((P : K →+* Ω).comp (Desingularization.restrict (normValuation Ω) K).integer.subtype) s)

structure TranslationFamily (g : Subfield Ω) (K' : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (j₀ : Fin N) where
  γ : Ω ≃ₐ[k] Ω
  iso : ∀ z, ‖γ z‖ = ‖z‖
  map_tuple : ∀ i, γ (a i) = a i
  hens_eq : γ '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver g (normValuation Ω) (adjoinTuple K' a) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver g (normValuation Ω) (adjoinTuple K' a)
  linked : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ g, ‖γ c - c‖ ≤ ρ
  act : (K' →ₐ[k] Ω) → (Fin 1 → Ω) → (K' →ₐ[k] Ω)
  acti : (K' →ₐ[k] Ω) → (Fin 1 → Ω) → (K' →ₐ[k] Ω)
  hf : IsActionByPresentedFunction g K' act
  hfi : IsActionByPresentedFunction g K' acti
  lk : ∃ ρ : ℝ, ρ < 1 ∧ ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f : K', (f : Ω) ∈ g →
    ‖act P s f - P f‖ ≤ ρ ∧ ‖acti P s f - P f‖ ≤ ρ
  act_eq : ∀ b a' Q Q', PreservesValuation (normValuation Ω) Q → IsTransportByAutomorphism γ a b a' Q Q' → Q' = (if b then act else acti) Q ![a' j₀]
  gr : ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → Desingularization.AbsorbingWords.SameGraded P (act P s)
  gri : ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → Desingularization.AbsorbingWords.SameGraded P (acti P s)
  inv : ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → acti (act P s) s = P ∧ act (acti P s) s = P
  add : ∀ P s t, PreservesValuation (normValuation Ω) P → ‖s‖ ≤ 1 → ‖t‖ ≤ 1 → act (act P ![t]) ![s] = act P ![s + t]
  ne : ¬ Desingularization.LogResolution.PushedBall.IsNear K'.val (act K'.val ![a j₀])
  grp : ∀ a' a'' : Fin N → Ω, ∀ Q₁ Q₂ Q₃, IsTransportByAutomorphism γ a true a' K'.val Q₁ → IsTransportByAutomorphism γ a true a'' Q₁ Q₂ →
    IsTransportByAutomorphism γ a true (fun i => a' i + a'' i + ((0 : K') : Ω) * a' i * a'' i) K'.val Q₃ → Desingularization.LogResolution.PushedBall.IsNear Q₂ Q₃
  grTrivial : ∀ f ∈ K', f ≠ 0 → ‖γ f - f‖ < ‖f‖

variable (k Ω)

def ExistsSeparatingRadius : Prop := ∀ (c : Cardinal.{u}), IsCardinalSaturated k Ω c → ∀ (g : Subfield Ω) (K : IntermediateField k Ω), #K < c →
  HasLocalMonomialization g (normValuation Ω) K → Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K → ∀ (C : ValuationChart (normValuation Ω) K), C.IsCenterOfFiniteType g → ∀ j : Fin C.c, ∃ r, IsSeparatingRadius C j r

def ExistsTranslationFamily : Prop := ∀ (c : Cardinal.{u}), IsCardinalSaturated k Ω c → ∀ (g : Subfield Ω) (K : IntermediateField k Ω), #K < c →
  ∀ (C : ValuationChart (normValuation Ω) K), C.IsCenterOfFiniteType g → ∀ (j : Fin C.c) (r : ℝ≥0), IsSeparatingRadius C j r →
  ∀ (m : ℕ) (z : Fin m → Ω) (rz : Fin m → ℝ≥0) (i₀ : Fin m), rz i₀ = r → (∀ i, 0 < rz i) →
  ∀ (N : ℕ) (a : Fin N → Ω) (j₀ : Fin N), IsGaussTuple (normValuation Ω) K.val (Fin.append z a) (Fin.append rz 1) →
  ∀ K' : IntermediateField k Ω, K' = adjoinTuple K z →
  ∃ S : TranslationFamily g K' a j₀, (∀ i, S.γ (z i) = z i) ∧
    ∀ i, S.γ (C.coords i) = C.coords i + if i = Sum.inr (Sum.inl j) then z i₀ * a j₀ else 0

end Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
