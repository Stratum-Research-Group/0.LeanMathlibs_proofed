import Desingularization.SemistableReduction.SeriesFamilies.MonomialValuationBound
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CodimZeroConditions
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.IdealNormValuation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.MonomialBounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MonomialBounds.pull_eq_spanIn_of_dominates (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s)
    {R z : Subalgebra k A.K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) (hz : BirationalAlgebra.IsLocalSubalgebra z) (hzR : Desingularization.LogRegularModels.Dominates z R) (J0 : Desingularization.LogRegularModels.IdealSheaf k A.K) :
    Desingularization.LogRegularModels.pullback A.space J0 z = Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.pullback A.space J0 R) := by
  have hMs : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space s) := ⟨s, hs, rfl⟩
  obtain ⟨hVs, -, hModifs, -⟩ := hM.var hMs
  rw [← hI.pull_pull A.F.var hVs hModifs.1 hz ⟨R, hR, hzR⟩]
  exact hI.pull_at hVs hR hz hzR

end Desingularization.SemistableReduction.BallFamilies.MonomialBounds

namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.MonomialBounds
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.monomialValuationLeNorm (hMonomialMemIntegralClosure : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MonomialMemIntegralClosure k) (hEU : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k) (hCL : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToBlowupOpen k) (hStableIdealSheafProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k)
    (hLL : LogBlowupLocalProperties k) (hGO : GoodLocusIsOpen k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k)
    (hNormalizedBlowupCharts : BirationalAlgebra.NormalizedBlowupChartDescription k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hPt : BirationalAlgebra.SeminormPointProperties k) (hG : GaussNormProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MonomialValuationLeNorm k := by
  intro A hcod s J hs hJ w hw R hCn hgood MI hMIq hMI μ hμ
  have hMX : A.F.IsNormalizedBlowupModel A.space := (hM.self A.F).1
  have hMs : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space s) := ⟨s, hs.1, rfl⟩
  obtain ⟨hVs, -, hModifs, -⟩ := hM.var hMs
  have hSS : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.normalizedBlowup A.space s) := ⟨subset_rfl, fun R hR => hV.pt hVs hR⟩
  have hXX : Desingularization.LogRegularModels.IsOpenSubspace A.space A.space := ⟨subset_rfl, fun R hR => hV.pt A.F.var hR⟩
  obtain ⟨hGop, hGinv, -⟩ := hGO A.K A.j A.F (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) hMs
  have hRG : R ∈ {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s | IsLogRegular A.uniformizerIdeal R} := ⟨hCn.1, hgood⟩
  have hGG : Desingularization.LogRegularModels.IsOpenSubspace {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s | IsLogRegular A.uniformizerIdeal R} {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s | IsLogRegular A.uniformizerIdeal R} := ⟨subset_rfl, hGop.2⟩
  obtain ⟨-, c', hc'tor, hsame⟩ := hCL A.c hMX hXX A.F.inv s {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s | IsLogRegular A.uniformizerIdeal R} hs hGop
  have hS' : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c' {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s | IsLogRegular A.uniformizerIdeal R} MI :=
    hStableIdealSheafProperties.mono c' hMs hGop hGinv _ MI hGG hMIq.1 (fun R' hR' => (hMI R' hR').2)
  have hS : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable A.c {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s | IsLogRegular A.uniformizerIdeal R} MI := by
    refine ⟨hMIq.1, fun R' hR' p hp => hS'.2 R' hR' p ?_⟩
    rcases hp with rfl | ⟨m, hm, hpm⟩
    · exact Or.inl hc'tor.symm
    · obtain ⟨m', hm', hmm'⟩ := exists_rel_mem_of_forall₂ hsame m hm
      exact Or.inr ⟨m', hm', by rw [hmm' R' hR']; exact hpm⟩
  obtain ⟨I, d, hIst, hInbl, hIpull⟩ := hEU A s _ MI hs hGop ⟨R, hRG⟩ hS hMIq.2.2
  have hMI' : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space I) := ⟨I, hIst.1, rfl⟩
  obtain ⟨z, ⟨hz, hwz⟩, -⟩ := hM.centre hMI' hw
  have hzloc : BirationalAlgebra.IsLocalSubalgebra z := hPt.cen_loc hwz
  have hcl := (hM.closeUp A.K A.j A.F (Desingularization.LogRegularModels.normalizedBlowup A.space s) _ MI hMs hGop ⟨R, hRG⟩ hGinv hMIq).1.1
  obtain ⟨R₁, hR₁, hzR⟩ := (hNormalizedBlowupCharts.var hVs hcl).2.1.1 z (hInbl ▸ hz)
  have hR₁R : R₁ = R := hPt.cen_uniq hVs hR₁ hCn.1 (hasCenter_of_dominates_of_hasCenter hwz hzR) hCn.2
  rw [hR₁R] at hzR
  have hpl := fun J0 => _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MonomialBounds.pull_eq_spanIn_of_dominates hI hM A hs.1 hCn.1 hzloc hzR J0
  have hpsQ := hM.pullbackIdealQuasiCoherent A.K A.j A.F (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.normalizedBlowup A.space s) s hMs hSS hs.1
  obtain ⟨g, hg⟩ := (hNormalizedBlowupCharts.var A.F.var hs.1.1).2.2.1 R hCn.1
  obtain ⟨hpsR, -, T0, -, ⟨f0, hf0T, hf0⟩, hT0⟩ := hI.at_pt hSS hpsQ.1 hCn.1
  have hgR : g ∈ R := hpsR (by rw [hg]; exact subset_spanIn (Set.mem_singleton g))
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : f0 ∈ Desingularization.LogRegularModels.spanIn R {(0 : A.K)} := by rw [← hg, hT0]; exact subset_spanIn hf0T
    obtain ⟨r, -, e⟩ := mem_spanIn_singleton.1 this
    exact hf0 (by rw [e, mul_zero])
  have hgM : g ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R := ⟨hgR, hg0, fun f hf => by
    have := hpsQ.2.2 R hCn.1 hf
    rwa [hg, rad_spanIn_singleton] at this⟩
  have hTM : (fun m => g ^ d * m) '' (MI R ∩ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R) ⊆ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R := by
    rintro _ ⟨m, hm, rfl⟩; exact pow_mul_mem_mono hgM hm.2 d
  have hPullbackEqSpan : Desingularization.LogRegularModels.pullback A.space I R = Desingularization.LogRegularModels.spanIn R ((fun m => g ^ d * m) '' (MI R ∩ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R)) := by
    rw [hIpull R hRG]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_subset le_rfl
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha' : a ∈ Submodule.span R {g ^ d} := by
        apply span_singleton_pow_le g d
        have : Submodule.span R (Desingularization.LogRegularModels.pullback A.space s R) = Submodule.span R {g} := by
          rw [hg]; exact Submodule.span_eq _
        rw [← this]; exact ha
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 ha'
      have hb' : b ∈ Desingularization.LogRegularModels.spanIn R (MI R ∩ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R) := by rw [← (hMI R hRG).2]; exact hb
      rw [mul_assoc]
      exact mul_mem_spanIn_of_mem hr (mul_mem_spanIn_image (g ^ d) hb')
    · apply spanIn_subset_spanIn_of_subset le_rfl
      rintro _ ⟨m, hm, rfl⟩
      refine subset_spanIn ⟨g ^ d, ?_, m, hm.1, rfl⟩
      apply Submodule.pow_mem_pow
      rw [hg]; exact Submodule.subset_span (subset_spanIn (Set.mem_singleton g))
  obtain ⟨hzG, hIsM, -⟩ := hLL A.K A.j A.F s I R z hs.1 hIst.1 hCn.1 hz hzR hgood ⟨_, hTM, hPullbackEqSpan⟩
  obtain ⟨h, hh⟩ := (hNormalizedBlowupCharts.var A.F.var hIst.1.1).2.2.1 z hz
  have hzT : Desingularization.LogRegularModels.spanIn z ((fun m => g ^ d * m) '' (MI R ∩ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R)) = Desingularization.LogRegularModels.spanIn z {h} := by
    rw [← hh, hpl I, hPullbackEqSpan, spanIn_spanIn_of_le hzR.1]
  have hμT : g ^ d * μ ∈ (fun m => g ^ d * m) '' (MI R ∩ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R) := ⟨μ, hμ, rfl⟩
  have hh0 : h ≠ 0 := by
    rintro rfl
    have : g ^ d * μ ∈ Desingularization.LogRegularModels.spanIn z {(0 : A.K)} := by rw [← hzT]; exact subset_spanIn hμT
    obtain ⟨r, -, e⟩ := mem_spanIn_singleton.1 this
    exact (hTM hμT).2.1 (by rw [e, mul_zero])
  obtain ⟨_, ⟨μ', hμ', rfl⟩, -, hzT'⟩ := hB.gen_of_princ hzloc hh0 hzT
  have hgd0 : g ^ d ≠ 0 := pow_ne_zero d hg0
  have hMIsub : MI R ⊆ Desingularization.LogRegularModels.spanIn z {μ'} := by
    rw [(hMI R hRG).2]
    apply spanIn_subset_spanIn_of_subset hzR.1
    intro x hx
    have : g ^ d * x ∈ Desingularization.LogRegularModels.spanIn z {g ^ d * μ'} := by rw [← hzT']; exact subset_spanIn ⟨x, hx, rfl⟩
    obtain ⟨r, hr, e⟩ := mem_spanIn_singleton.1 this
    refine mem_spanIn_singleton.2 ⟨r, hr, ?_⟩
    apply mul_left_cancel₀ hgd0
    rw [e]; ring
  have hμ'z : μ' ∈ z := hzR.1 hμ'.2.1
  have hμ'0 : μ' ≠ 0 := hμ'.2.2.1
  have hμ'M : μ' ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal z := by
    refine ⟨hμ'z, hμ'0, ?_⟩
    show Desingularization.LogRegularModels.pullback A.space A.F.π z ⊆ Desingularization.LogRegularModels.radical z {μ'}
    rw [hpl A.F.π]
    exact spanIn_subset_rad hμ'z (fun y hy => rad_mono hzR.1 (hμ'.2.2.2 hy))
  have hJR : Desingularization.LogRegularModels.pullback A.space J R ⊆ MI R := subset_of_isTaylorCoeffIdeal (hMI R hRG).1
  have hJz : Desingularization.LogRegularModels.pullback A.space J z ⊆ Desingularization.LogRegularModels.spanIn z {μ'} := by
    rw [hpl J]; exact spanIn_subset_spanIn_of_subset le_rfl (fun f hf => hMIsub (hJR hf))
  have hdiv : ∀ f ∈ Desingularization.LogRegularModels.pullback A.space J z, f / μ' ∈ z := by
    intro f hf
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 (hJz hf)
    rwa [mul_div_assoc, div_self hμ'0, mul_one]
  have hJRsub : Desingularization.LogRegularModels.pullback A.space J R ⊆ R :=
    (hI.at_pt hSS (hM.pullbackIdealQuasiCoherent A.K A.j A.F (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.normalizedBlowup A.space s) J hMs hSS hJ.1).1 hCn.1).1
  have hTay : HasLogTaylorExpansion A.uniformizerIdeal z (fun _ τ => Desingularization.LogRegularModels.spanIn z (MI R) =
      Desingularization.LogRegularModels.spanIn z {g | ∃ f ∈ Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.pullback A.space J R), ∃ d, g = coeff d (τ f)}) :=
    hIsM (Desingularization.LogRegularModels.pullback A.space J R) (MI R) hJRsub (hMI R hRG).1
  have hTay' : HasLogTaylorExpansion A.uniformizerIdeal z (fun _ τ =>
      (1 : A.K) ∈ Desingularization.LogRegularModels.spanIn z {g | ∃ f ∈ Desingularization.LogRegularModels.pullback A.space J z, ∃ d, g = coeff d (τ f) / μ'}) := by
    apply hasLogTaylorExpansion_mono hTay
    intro σ τ hτ
    have h1 : μ' ∈ Desingularization.LogRegularModels.spanIn z {g | ∃ f ∈ Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.pullback A.space J R), ∃ d, g = coeff d (τ f)} := by
      rw [← hτ]; exact subset_spanIn hμ'.1
    have h2 := mul_mem_spanIn_image μ'⁻¹ h1
    rw [inv_mul_cancel₀ hμ'0] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨f, hf, e, rfl⟩, rfl⟩
    refine ⟨f, by rw [hpl J]; exact hf, e, ?_⟩
    rw [div_eq_mul_inv, mul_comm]
  have hicl := hMonomialMemIntegralClosure A hcod I J hIst hJ w hw z ⟨hz, hwz⟩ hzG μ' hμ'M hdiv hTay'
  have hle := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimensionZero.valuation_le_idealNorm_of_mem_integralClosure k hV hI hM hPt hG A hIst.1 hJ.1.1 hz hwz hicl hμ'z
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton.1 (hMIsub hμ.1)
  rw [e, w.mul r (hwz.1 hr) μ' (hwz.1 hμ'z)]
  calc w.v r * w.v μ' ≤ 1 * w.v μ' := mul_le_mul_of_nonneg_right (hwz.2 r hr).1 (w.nonneg _)
    _ = w.v μ' := one_mul _
    _ ≤ A.idealNorm J w := hle

end Desingularization.SemistableReduction.BallFamilies
