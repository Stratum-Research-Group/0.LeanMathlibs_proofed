import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialIntegralClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TaylorSpanIntegralClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialRadicals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialSpanBounds
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem pullback_eq_spanIn_of_dominates (hI : BirationalSubalgebras.IdealSheafProperties k) (hM : BirationalSubalgebras.ModelProperties k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s)
    {R z : Subalgebra k A.K} (hR : R ∈ normalizedBlowup A.space s) (hz : BirationalSubalgebras.IsLocalSubalgebra z) (hzR : Dominates z R) (J0 : IdealSheaf k A.K) :
    pullback A.space J0 z = spanIn z (pullback A.space J0 R) := by
  have hMs : A.F.IsNormalizedBlowup (normalizedBlowup A.space s) := ⟨s, hs, rfl⟩
  obtain ⟨hVs, -, hModifs, -⟩ := hM.var hMs
  rw [← hI.pull_pull A.F.var hVs hModifs.1 hz ⟨R, hR, hzR⟩]
  exact hI.pull_at hVs hR hz hzR

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialSpanBounds

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.MonomialSpanBounds
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem monomialValuationBound (hMonomialMemIntegralClosure : MonomialMemIntegralClosure k) (hEU : StrictStableIdealExtends k) (hCL : ChainLiftsToBlowup k) (hStabilityProperties : StabilityProperties k)
    (hLL : LogBlowupPreservesLogRegular k) (hGO : GoodLocusIsOpen k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k)
    (hNormalizedBlowupProperties : BirationalSubalgebras.NormalizedBlowupProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hPt : BirationalSubalgebras.ValuativePointProperties k) (hG : GaussNormProperties k) : MonomialValuationBound k := by
  intro A hcod s J hs hJ w hw R hCn hgood MI hMIq hMI μ hμ
  have hMX : A.F.IsNormalizedBlowup A.space := (hM.self A.F).1
  have hMs : A.F.IsNormalizedBlowup (normalizedBlowup A.space s) := ⟨s, hs.1, rfl⟩
  obtain ⟨hVs, -, hModifs, -⟩ := hM.var hMs
  have hSS : IsOpenIn (normalizedBlowup A.space s) (normalizedBlowup A.space s) := ⟨subset_rfl, fun R hR => hV.pt hVs hR⟩
  have hXX : IsOpenIn A.space A.space := ⟨subset_rfl, fun R hR => hV.pt A.F.var hR⟩
  obtain ⟨hGop, hGinv, -⟩ := hGO A.K A.j A.F (normalizedBlowup A.F.X s) hMs
  have hRG : R ∈ {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} := ⟨hCn.1, hgood⟩
  have hGG : IsOpenIn {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} := ⟨subset_rfl, hGop.2⟩
  obtain ⟨-, c', hc'tor, hsame⟩ := hCL A.c hMX hXX A.F.inv s {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} hs hGop
  have hS' : IsStrictlyStable c' {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} MI :=
    hStabilityProperties.mono c' hMs hGop hGinv _ MI hGG hMIq.1 (fun R' hR' => (hMI R' hR').2)
  have hS : IsStrictlyStable A.c {R ∈ normalizedBlowup A.space s | IsLogRegular A.boundaryIdeal R} MI := by
    refine ⟨hMIq.1, fun R' hR' p hp => hS'.2 R' hR' p ?_⟩
    rcases hp with rfl | ⟨m, hm, hpm⟩
    · exact Or.inl hc'tor.symm
    · obtain ⟨m', hm', hmm'⟩ := exists_mem_of_forall₂ hsame m hm
      exact Or.inr ⟨m', hm', by rw [hmm' R' hR']; exact hpm⟩
  obtain ⟨I, d, hIst, hInbl, hIpull⟩ := hEU A s _ MI hs hGop ⟨R, hRG⟩ hS hMIq.2.2
  have hMI' : A.F.IsNormalizedBlowup (normalizedBlowup A.space I) := ⟨I, hIst.1, rfl⟩
  obtain ⟨z, ⟨hz, hwz⟩, -⟩ := hM.centre hMI' hw
  have hzloc : BirationalSubalgebras.IsLocalSubalgebra z := hPt.cen_loc hwz
  have hcl := (hM.closeUp A.K A.j A.F (normalizedBlowup A.space s) _ MI hMs hGop ⟨R, hRG⟩ hGinv hMIq).1.1
  obtain ⟨R₁, hR₁, hzR⟩ := (hNormalizedBlowupProperties.var hVs hcl).2.1.1 z (hInbl ▸ hz)
  have hR₁R : R₁ = R := hPt.cen_uniq hVs hR₁ hCn.1 (hasCenter_of_dominates hwz hzR) hCn.2
  rw [hR₁R] at hzR
  have hpl := fun J0 => pullback_eq_spanIn_of_dominates hI hM A hs.1 hCn.1 hzloc hzR J0
  have hpsQ := hM.pullbackIdealQuasiCoherent A.K A.j A.F (normalizedBlowup A.space s) (normalizedBlowup A.space s) s hMs hSS hs.1
  obtain ⟨g, hg⟩ := (hNormalizedBlowupProperties.var A.F.var hs.1.1).2.2.1 R hCn.1
  obtain ⟨hpsR, -, T0, -, ⟨f0, hf0T, hf0⟩, hT0⟩ := hI.at_pt hSS hpsQ.1 hCn.1
  have hgR : g ∈ R := hpsR (by rw [hg]; exact subset_spanIn (Set.mem_singleton g))
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : f0 ∈ spanIn R {(0 : A.K)} := by rw [← hg, hT0]; exact subset_spanIn hf0T
    obtain ⟨r, -, e⟩ := mem_spanIn_singleton_iff.1 this
    exact hf0 (by rw [e, mul_zero])
  have hgM : g ∈ monomials A.boundaryIdeal R := ⟨hgR, hg0, fun f hf => by
    have := hpsQ.2.2 R hCn.1 hf
    rwa [hg, radicalIn_spanIn_singleton] at this⟩
  have hTM : (fun m => g ^ d * m) '' (MI R ∩ monomials A.boundaryIdeal R) ⊆ monomials A.boundaryIdeal R := by
    rintro _ ⟨m, hm, rfl⟩; exact pow_mul_mem_monomials hgM hm.2 d
  have hPullbackEqSpan : pullback A.space I R = spanIn R ((fun m => g ^ d * m) '' (MI R ∩ monomials A.boundaryIdeal R)) := by
    rw [hIpull R hRG]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_le le_rfl
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha' : a ∈ Submodule.span R {g ^ d} := by
        apply span_singleton_pow_le g d
        have : Submodule.span R (pullback A.space s R) = Submodule.span R {g} := by
          rw [hg]; exact Submodule.span_eq _
        rw [← this]; exact ha
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 ha'
      have hb' : b ∈ spanIn R (MI R ∩ monomials A.boundaryIdeal R) := by rw [← (hMI R hRG).2]; exact hb
      rw [mul_assoc]
      exact mul_mem_spanIn hr (mul_mem_spanIn_image_mul (g ^ d) hb')
    · apply spanIn_subset_spanIn_of_le le_rfl
      rintro _ ⟨m, hm, rfl⟩
      refine subset_spanIn ⟨g ^ d, ?_, m, hm.1, rfl⟩
      apply Submodule.pow_mem_pow
      rw [hg]; exact Submodule.subset_span (subset_spanIn (Set.mem_singleton g))
  obtain ⟨hzG, hIsM, -⟩ := hLL A.K A.j A.F s I R z hs.1 hIst.1 hCn.1 hz hzR hgood ⟨_, hTM, hPullbackEqSpan⟩
  obtain ⟨h, hh⟩ := (hNormalizedBlowupProperties.var A.F.var hIst.1.1).2.2.1 z hz
  have hzT : spanIn z ((fun m => g ^ d * m) '' (MI R ∩ monomials A.boundaryIdeal R)) = spanIn z {h} := by
    rw [← hh, hpl I, hPullbackEqSpan, spanIn_spanIn_of_le hzR.1]
  have hμT : g ^ d * μ ∈ (fun m => g ^ d * m) '' (MI R ∩ monomials A.boundaryIdeal R) := ⟨μ, hμ, rfl⟩
  have hh0 : h ≠ 0 := by
    rintro rfl
    have : g ^ d * μ ∈ spanIn z {(0 : A.K)} := by rw [← hzT]; exact subset_spanIn hμT
    obtain ⟨r, -, e⟩ := mem_spanIn_singleton_iff.1 this
    exact (hTM hμT).2.1 (by rw [e, mul_zero])
  obtain ⟨_, ⟨μ', hμ', rfl⟩, -, hzT'⟩ := hB.gen_of_princ hzloc hh0 hzT
  have hgd0 : g ^ d ≠ 0 := pow_ne_zero d hg0
  have hMIsub : MI R ⊆ spanIn z {μ'} := by
    rw [(hMI R hRG).2]
    apply spanIn_subset_spanIn_of_le hzR.1
    intro x hx
    have : g ^ d * x ∈ spanIn z {g ^ d * μ'} := by rw [← hzT']; exact subset_spanIn ⟨x, hx, rfl⟩
    obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 this
    refine mem_spanIn_singleton_iff.2 ⟨r, hr, ?_⟩
    apply mul_left_cancel₀ hgd0
    rw [e]; ring
  have hμ'z : μ' ∈ z := hzR.1 hμ'.2.1
  have hμ'0 : μ' ≠ 0 := hμ'.2.2.1
  have hμ'M : μ' ∈ monomials A.boundaryIdeal z := by
    refine ⟨hμ'z, hμ'0, ?_⟩
    show pullback A.space A.F.π z ⊆ radicalIn z {μ'}
    rw [hpl A.F.π]
    exact spanIn_subset_radicalIn_singleton hμ'z (fun y hy => radicalIn_mono hzR.1 (hμ'.2.2.2 hy))
  have hJR : pullback A.space J R ⊆ MI R := subset_of_isTaylorCoeffIdeal (hMI R hRG).1
  have hJz : pullback A.space J z ⊆ spanIn z {μ'} := by
    rw [hpl J]; exact spanIn_subset_spanIn_of_le le_rfl (fun f hf => hMIsub (hJR hf))
  have hdiv : ∀ f ∈ pullback A.space J z, f / μ' ∈ z := by
    intro f hf
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 (hJz hf)
    rwa [mul_div_assoc, div_self hμ'0, mul_one]
  have hJRsub : pullback A.space J R ⊆ R :=
    (hI.at_pt hSS (hM.pullbackIdealQuasiCoherent A.K A.j A.F (normalizedBlowup A.space s) (normalizedBlowup A.space s) J hMs hSS hJ.1).1 hCn.1).1
  have hTay : HasTaylorFamily A.boundaryIdeal z (fun _ τ => spanIn z (MI R) =
      spanIn z {g | ∃ f ∈ spanIn z (pullback A.space J R), ∃ d, g = coeff d (τ f)}) :=
    hIsM (pullback A.space J R) (MI R) hJRsub (hMI R hRG).1
  have hTay' : HasTaylorFamily A.boundaryIdeal z (fun _ τ =>
      (1 : A.K) ∈ spanIn z {g | ∃ f ∈ pullback A.space J z, ∃ d, g = coeff d (τ f) / μ'}) := by
    apply hasTaylorFamily_mono hTay
    intro σ τ hτ
    have h1 : μ' ∈ spanIn z {g | ∃ f ∈ spanIn z (pullback A.space J R), ∃ d, g = coeff d (τ f)} := by
      rw [← hτ]; exact subset_spanIn hμ'.1
    have h2 := mul_mem_spanIn_image_mul μ'⁻¹ h1
    rw [inv_mul_cancel₀ hμ'0] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨f, hf, e, rfl⟩, rfl⟩
    refine ⟨f, by rw [hpl J]; exact hf, e, ?_⟩
    rw [div_eq_mul_inv, mul_comm]
  have hicl := hMonomialMemIntegralClosure A hcod I J hIst hJ w hw z ⟨hz, hwz⟩ hzG μ' hμ'M hdiv hTay'
  have hle := MonomialValuationBound.toFun_le_idealNorm_of_mem_integralClosure k hV hI hM hPt hG A hIst.1 hJ.1.1 hz hwz hicl hμ'z
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 (hMIsub hμ.1)
  rw [e, w.mul r (hwz.1 hr) μ' (hwz.1 hμ'z)]
  calc w.v r * w.v μ' ≤ 1 * w.v μ' := mul_le_mul_of_nonneg_right (hwz.2 r hr).1 (w.nonneg _)
    _ = w.v μ' := one_mul _
    _ ≤ A.idealNorm J w := hle

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
