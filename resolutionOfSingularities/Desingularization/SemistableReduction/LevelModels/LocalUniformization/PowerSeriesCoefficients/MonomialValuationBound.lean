import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MonomialBoundConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IntegralClosureIdealNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RadicalSingleton
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MonomialRadicalSpan
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem pullback_eq_span_of_dominates (hI : CommutativeAlgebra.IdealSheafProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (A : LocalizedFrame vk) {s : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s)
    {R z : Subalgebra vk.integer A.K} (hR : R ∈ normalizedBlowup A.variety s) (hz : CommutativeAlgebra.IsLocalSubalgebra z) (hzR : Dominates z R) (J0 : IdealSheaf vk A.K) :
    pullback A.variety J0 z = span z (pullback A.variety J0 R) := by
  have hMs : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety s) := ⟨s, hs, rfl⟩
  obtain ⟨hVs, -, hModifs, -⟩ := hM.var hMs
  rw [← hI.pull_pull A.F.var hVs hModifs.1 hz ⟨R, hR, hzR⟩]
  exact hI.pull_at hVs hR hz hzR

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MonomialRadicalSpan

namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MonomialRadicalSpan
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem monomialValuationBound_of_monomialMemIntegralClosure (hMonomialMemIntegralClosure : MonomialMemIntegralClosure vk) (hEU : StrictlyStableIdealExtends vk) (hCL : ChainLiftsToBlowup vk) (hStabilityProperties : StabilityProperties vk)
    (hLL : LogBlowupPreservesLocalStructure vk) (hGO : GoodLocusIsOpen vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk)
    (hNormalizedBlowupProperties : CommutativeAlgebra.NormalizedBlowupProperties vk) (hM : CommutativeAlgebra.ModelProperties vk) (hPt : CommutativeAlgebra.ValuationPointProperties vk) (hG : GaussNormProperties vk) : MonomialValuationBound vk := by
  intro A hcod s J hs hJ w hw R hCn hgood MI hMIq hMI μ hμ
  have hMX : A.F.IsAdmissibleBlowup A.variety := (hM.self A.F).1
  have hMs : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety s) := ⟨s, hs.1, rfl⟩
  obtain ⟨hVs, -, hModifs, -⟩ := hM.var hMs
  have hSS : IsOpenSubspace (normalizedBlowup A.variety s) (normalizedBlowup A.variety s) := ⟨subset_rfl, fun R hR => hV.pt hVs hR⟩
  have hXX : IsOpenSubspace A.variety A.variety := ⟨subset_rfl, fun R hR => hV.pt A.F.var hR⟩
  obtain ⟨hGop, hGinv, -⟩ := hGO A.K A.j A.F (normalizedBlowup A.F.X s) hMs
  have hRG : R ∈ {R ∈ normalizedBlowup A.variety s | HasLogCoordinates A.boundaryIdeal R} := ⟨hCn.1, hgood⟩
  have hGG : IsOpenSubspace {R ∈ normalizedBlowup A.variety s | HasLogCoordinates A.boundaryIdeal R} {R ∈ normalizedBlowup A.variety s | HasLogCoordinates A.boundaryIdeal R} := ⟨subset_rfl, hGop.2⟩
  obtain ⟨-, c', hc'tor, hsame⟩ := hCL A.c hMX hXX A.F.inv s {R ∈ normalizedBlowup A.variety s | HasLogCoordinates A.boundaryIdeal R} hs hGop
  have hS' : IsStrictlyStable c' {R ∈ normalizedBlowup A.variety s | HasLogCoordinates A.boundaryIdeal R} MI :=
    hStabilityProperties.mono c' hMs hGop hGinv _ MI hGG hMIq.1 (fun R' hR' => (hMI R' hR').2)
  have hS : IsStrictlyStable A.c {R ∈ normalizedBlowup A.variety s | HasLogCoordinates A.boundaryIdeal R} MI := by
    refine ⟨hMIq.1, fun R' hR' p hp => hS'.2 R' hR' p ?_⟩
    rcases hp with rfl | ⟨m, hm, hpm⟩
    · exact Or.inl hc'tor.symm
    · obtain ⟨m', hm', hmm'⟩ := exists_mem_of_forall₂ hsame m hm
      exact Or.inr ⟨m', hm', by rw [hmm' R' hR']; exact hpm⟩
  obtain ⟨I, d, hIst, hInbl, hIpull⟩ := hEU A s _ MI hs hGop ⟨R, hRG⟩ hS hMIq.2.2
  have hMI' : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety I) := ⟨I, hIst.1, rfl⟩
  obtain ⟨z, ⟨hz, hwz⟩, -⟩ := hM.centre hMI' hw
  have hzloc : CommutativeAlgebra.IsLocalSubalgebra z := hPt.cen_loc hwz
  have hcl := (hM.closeUp A.K A.j A.F (normalizedBlowup A.variety s) _ MI hMs hGop ⟨R, hRG⟩ hGinv hMIq).1.1
  obtain ⟨R₁, hR₁, hzR⟩ := (hNormalizedBlowupProperties.var hVs hcl).2.1.1 z (hInbl ▸ hz)
  have hR₁R : R₁ = R := hPt.cen_uniq hVs hR₁ hCn.1 (hasCenter_of_dominates hwz hzR) hCn.2
  rw [hR₁R] at hzR
  have hpl := fun J0 => pullback_eq_span_of_dominates hI hM A hs.1 hCn.1 hzloc hzR J0
  have hpsQ := hM.pullbackIdealQuasiCoherent A.K A.j A.F (normalizedBlowup A.variety s) (normalizedBlowup A.variety s) s hMs hSS hs.1
  obtain ⟨g, hg⟩ := (hNormalizedBlowupProperties.var A.F.var hs.1.1).2.2.1 R hCn.1
  obtain ⟨hpsR, -, T0, -, ⟨f0, hf0T, hf0⟩, hT0⟩ := hI.at_pt hSS hpsQ.1 hCn.1
  have hgR : g ∈ R := hpsR (by rw [hg]; exact subset_span (Set.mem_singleton g))
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : f0 ∈ span R {(0 : A.K)} := by rw [← hg, hT0]; exact subset_span hf0T
    obtain ⟨r, -, e⟩ := mem_span_singleton_iff.1 this
    exact hf0 (by rw [e, mul_zero])
  have hgM : g ∈ monomials A.boundaryIdeal R := ⟨hgR, hg0, fun f hf => by
    have := hpsQ.2.2 R hCn.1 hf
    rwa [hg, radical_span_singleton] at this⟩
  have hTM : (fun m => g ^ d * m) '' (MI R ∩ monomials A.boundaryIdeal R) ⊆ monomials A.boundaryIdeal R := by
    rintro _ ⟨m, hm, rfl⟩; exact pow_mul_mem_monomials hgM hm.2 d
  have hPullbackEqSpan : pullback A.variety I R = span R ((fun m => g ^ d * m) '' (MI R ∩ monomials A.boundaryIdeal R)) := by
    rw [hIpull R hRG]
    apply Set.Subset.antisymm
    · apply span_subset_span le_rfl
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha' : a ∈ Submodule.span R {g ^ d} := by
        apply span_singleton_pow_le g d
        have : Submodule.span R (pullback A.variety s R) = Submodule.span R {g} := by
          rw [hg]; exact Submodule.span_eq _
        rw [← this]; exact ha
      obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 ha'
      have hb' : b ∈ span R (MI R ∩ monomials A.boundaryIdeal R) := by rw [← (hMI R hRG).2]; exact hb
      rw [mul_assoc]
      exact mul_mem_span hr (mul_mem_span_image_mul (g ^ d) hb')
    · apply span_subset_span le_rfl
      rintro _ ⟨m, hm, rfl⟩
      refine subset_span ⟨g ^ d, ?_, m, hm.1, rfl⟩
      apply Submodule.pow_mem_pow
      rw [hg]; exact Submodule.subset_span (subset_span (Set.mem_singleton g))
  obtain ⟨hzG, hIsM, -⟩ := hLL A.K A.j A.F s I R z hs.1 hIst.1 hCn.1 hz hzR hgood ⟨_, hTM, hPullbackEqSpan⟩
  obtain ⟨h, hh⟩ := (hNormalizedBlowupProperties.var A.F.var hIst.1.1).2.2.1 z hz
  have hzT : span z ((fun m => g ^ d * m) '' (MI R ∩ monomials A.boundaryIdeal R)) = span z {h} := by
    rw [← hh, hpl I, hPullbackEqSpan, span_span_eq hzR.1]
  have hμT : g ^ d * μ ∈ (fun m => g ^ d * m) '' (MI R ∩ monomials A.boundaryIdeal R) := ⟨μ, hμ, rfl⟩
  have hh0 : h ≠ 0 := by
    rintro rfl
    have : g ^ d * μ ∈ span z {(0 : A.K)} := by rw [← hzT]; exact subset_span hμT
    obtain ⟨r, -, e⟩ := mem_span_singleton_iff.1 this
    exact (hTM hμT).2.1 (by rw [e, mul_zero])
  obtain ⟨_, ⟨μ', hμ', rfl⟩, -, hzT'⟩ := hB.gen_of_princ hzloc hh0 hzT
  have hgd0 : g ^ d ≠ 0 := pow_ne_zero d hg0
  have hMIsub : MI R ⊆ span z {μ'} := by
    rw [(hMI R hRG).2]
    apply span_subset_span hzR.1
    intro x hx
    have : g ^ d * x ∈ span z {g ^ d * μ'} := by rw [← hzT']; exact subset_span ⟨x, hx, rfl⟩
    obtain ⟨r, hr, e⟩ := mem_span_singleton_iff.1 this
    refine mem_span_singleton_iff.2 ⟨r, hr, ?_⟩
    apply mul_left_cancel₀ hgd0
    rw [e]; ring
  have hμ'z : μ' ∈ z := hzR.1 hμ'.2.1
  have hμ'0 : μ' ≠ 0 := hμ'.2.2.1
  have hμ'M : μ' ∈ monomials A.boundaryIdeal z := by
    refine ⟨hμ'z, hμ'0, ?_⟩
    show pullback A.variety A.F.π z ⊆ radical z {μ'}
    rw [hpl A.F.π]
    exact span_subset_radical_singleton hμ'z (fun y hy => radical_mono hzR.1 (hμ'.2.2.2 hy))
  have hJR : pullback A.variety J R ⊆ MI R := subset_of_isLogDerivativeClosure (hMI R hRG).1
  have hJz : pullback A.variety J z ⊆ span z {μ'} := by
    rw [hpl J]; exact span_subset_span le_rfl (fun f hf => hMIsub (hJR hf))
  have hdiv : ∀ f ∈ pullback A.variety J z, f / μ' ∈ z := by
    intro f hf
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 (hJz hf)
    rwa [mul_div_assoc, div_self hμ'0, mul_one]
  have hJRsub : pullback A.variety J R ⊆ R :=
    (hI.at_pt hSS (hM.pullbackIdealQuasiCoherent A.K A.j A.F (normalizedBlowup A.variety s) (normalizedBlowup A.variety s) J hMs hSS hJ.1).1 hCn.1).1
  have hTay : HasLogTaylorExpansion A.boundaryIdeal z (fun _ τ => span z (MI R) =
      span z {g | ∃ f ∈ span z (pullback A.variety J R), ∃ d, g = coeff d (τ f)}) :=
    hIsM (pullback A.variety J R) (MI R) hJRsub (hMI R hRG).1
  have hTay' : HasLogTaylorExpansion A.boundaryIdeal z (fun _ τ =>
      (1 : A.K) ∈ span z {g | ∃ f ∈ pullback A.variety J z, ∃ d, g = coeff d (τ f) / μ'}) := by
    apply hasLogTaylorExpansion_mono hTay
    intro σ τ hτ
    have h1 : μ' ∈ span z {g | ∃ f ∈ span z (pullback A.variety J R), ∃ d, g = coeff d (τ f)} := by
      rw [← hτ]; exact subset_span hμ'.1
    have h2 := mul_mem_span_image_mul μ'⁻¹ h1
    rw [inv_mul_cancel₀ hμ'0] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨f, hf, e, rfl⟩, rfl⟩
    refine ⟨f, by rw [hpl J]; exact hf, e, ?_⟩
    rw [div_eq_mul_inv, mul_comm]
  have hicl := hMonomialMemIntegralClosure A hcod I J hIst hJ w hw z ⟨hz, hwz⟩ hzG μ' hμ'M hdiv hTay'
  have hle := CodimZeroMonomialBound.toFun_le_idealNorm_of_mem_integralClosure vk hV hI hM hPt hG A hIst.1 hJ.1.1 hz hwz hicl hμ'z
  obtain ⟨r, hr, e⟩ := mem_span_singleton_iff.1 (hMIsub hμ.1)
  rw [e, w.mul r (hwz.1 hr) μ' (hwz.1 hμ'z)]
  calc w.v r * w.v μ' ≤ 1 * w.v μ' := mul_le_mul_of_nonneg_right (hwz.2 r hr).1 (w.nonneg _)
    _ = w.v μ' := one_mul _
    _ ≤ A.idealNorm J w := hle

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
