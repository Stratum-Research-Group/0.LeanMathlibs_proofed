import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LogRegularPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialIdealExtension

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent

universe u

section

variable (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ)

theorem monomialIdealExtendsFromOpen_of_toricResolution (hb : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) (hN : NormalizedBlowupProperties Λ) (hCG : ExtensionByClosure Λ)
    (hM4 : ExtendByClosureMonomial Λ) (hTR : ToricResolutionOfPrincipalBoundary Λ t) (hLC : ExistsNormalizedBlowupCompEq Λ t) (hGP : LogRegularPrincipalOfNormalizedBlowup Λ t) : MonomialIdealExtendsFromOpen Λ t := by
  intro K _ _ _ j F hsc σ V₀ m₀ hV₀o hV₀ne hV₀inv hm₀ hm₀inv hm₀mono hm₀snc
  obtain ⟨hWv, -, -, -, -, -⟩ := hM.var σ.model
  have hVv : IsNormalVariety σ.V := hV.openVar K σ.V σ.W hWv σ.op σ.ne
  have hV₀v : IsNormalVariety V₀ := hV.openVar K V₀ σ.V hVv hV₀o hV₀ne
  obtain ⟨hm₁, hm₁eq, -, hm₁inv⟩ := hCG (W := σ.V) (V := V₀) (J := m₀) hVv hV₀v hm₀
  have hm₁inv' : F.G.IsHomogeneousIdeal σ.V (extendByClosure V₀ m₀) := hm₁inv F.G σ.inv hV₀inv hm₀inv
  have hm₁mono : ∀ R ∈ σ.V, IsMonomialIdealAt (pullback F.X F.π) (extendByClosure V₀ m₀) R :=
    hM4 K j F σ.W σ.V V₀ m₀ σ.model σ.op hV₀o hV₀ne (fun R hR => (σ.snc R hR).1) hm₀ hm₀mono
  have hVo : IsOpenSubspace σ.V σ.V := Domination.isOpenSubspace_self hV hVv
  have hm₁q : F.IsAdmissibleIdeal σ.V (extendByClosure V₀ m₀) := by
    refine ⟨hm₁, hm₁inv', fun R hR => Domination.subset_radicalIn_of_isMonomialIdealAt (hm₁mono R hR) ?_⟩
    obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt hVo hm₁ hR
    exact ⟨f, by rw [hT]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R T hfT, hf0⟩
  obtain ⟨J, hJ, hWJ⟩ := σ.model
  obtain ⟨hm₂q, hm₂eq⟩ := hM.closeUp K j F σ.W σ.V (extendByClosure V₀ m₀) σ.model σ.op σ.ne σ.inv hm₁q
  have hm₂q' : F.IsAdmissibleIdeal (normalizedBlowup F.X J) (extendByClosure σ.V (extendByClosure V₀ m₀)) := by rw [← hWJ]; exact hm₂q
  obtain ⟨J'', -, hJ'', hJ''eq, -⟩ := hM.blowupBlowup K j F J (extendByClosure σ.V (extendByClosure V₀ m₀)) hJ hm₂q'
  have hres := hN.res (W := σ.W) (V := σ.V) (J := extendByClosure σ.V (extendByClosure V₀ m₀)) hWv hm₂q.1 σ.op
  have hcong : normalizedBlowup σ.V (extendByClosure σ.V (extendByClosure V₀ m₀)) = normalizedBlowup σ.V (extendByClosure V₀ m₀) := hN.congr hm₂eq
  have hW₁ : F.IsBlowupModel (normalizedBlowup F.X J'') := ⟨J'', hJ'', rfl⟩
  have hV₁o : IsOpenSubspace (normalizedBlowup σ.V (extendByClosure V₀ m₀)) (normalizedBlowup F.X J'') := by
    rw [hJ''eq, ← hWJ, ← hcong]; exact hres.2
  have hV₁good : ∀ R ∈ normalizedBlowup σ.V (extendByClosure V₀ m₀), IsLogRegularPrincipal (pullback F.X F.π) R :=
    hGP K j F hsc σ.W σ.V (extendByClosure V₀ m₀) σ.model σ.op (fun R hR => Domination.isLogRegularPrincipal_of_isStrictNormalCrossingsPrincipal (σ.snc R hR)) hm₁ hm₁mono
  obtain ⟨hV₁v, -, -, hV₁inv⟩ := hN.var hVv hm₁
  have hV₁inv' := hV₁inv F.G σ.inv hm₁inv'
  obtain ⟨m', hm', hm'mono, hm'snc, hm'triv, hm'inv⟩ := hTR K j F hsc (normalizedBlowup F.X J'') (normalizedBlowup σ.V (extendByClosure V₀ m₀)) hW₁ hV₁o
    (fun R hR => hV₁good R hR)
  obtain ⟨m'', hm'', hm''mono, hm''eq, hm''inv⟩ := hLC K j F hsc σ.W σ.V (extendByClosure V₀ m₀) m' σ.model σ.op
    (fun R hR => (σ.snc R hR).1) hm₁ hm₁mono hm' hm'mono
  have hV₀eq : normalizedBlowup V₀ m₀ = {R' ∈ normalizedBlowup σ.V (extendByClosure V₀ m₀) | ∃ R ∈ V₀, Dominates R' R} :=
    (hN.congr hm₁eq).symm.trans (hN.res hVv hm₁ hV₀o).1
  have hsncV₁ : ∀ R ∈ normalizedBlowup σ.V (extendByClosure V₀ m₀), (∃ R₀ ∈ V₀, Dominates R R₀) →
      R ∈ normalizedBlowup (normalizedBlowup σ.V (extendByClosure V₀ m₀)) m' := by
    intro R hR hd
    apply hm'triv R hR
    apply hm₀snc
    rw [hV₀eq]; exact ⟨hR, hd⟩
  obtain ⟨hV₂v, -, -, -⟩ := hN.var hV₁v hm'
  refine ⟨m'', hm'', hm''inv σ.inv hm₁inv' (hm'inv hV₁inv'), hm''mono, ?_, ?_⟩
  · rw [hm''eq]; exact hm'snc
  · rw [hm''eq, hV₀eq]
    ext R
    constructor
    · rintro ⟨hR, R₀, hR₀, hd⟩
      obtain ⟨R₁, hR₁, hd₁⟩ := Domination.exists_mem_dominates_of_mem_normalizedBlowup hR
      obtain ⟨R₂, hR₂, hd₂⟩ := Domination.exists_mem_dominates_of_mem_normalizedBlowup hR₁
      obtain ⟨A, -, hRA, -⟩ := hV.pt hV₂v hR
      have h02 : R₀ = R₂ := hV.dom_eq hVv (hV₀o.1 hR₀) hR₂ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isLocalSubalgebra_of_mem_spec hb hRA) hd (Domination.dominates_trans hd₁ hd₂)
      subst h02
      have hR₁' := hsncV₁ R₁ hR₁ ⟨R₀, hR₀, hd₂⟩
      have hRR₁ : R = R₁ := Domination.eq_of_dominates hb hV hV₂v hR hR₁' hd₁
      subst hRR₁
      exact ⟨hR₁, R₀, hR₀, hd⟩
    · rintro ⟨hR, hd⟩
      exact ⟨hsncV₁ R hR hd, hd⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialIdealExtension
