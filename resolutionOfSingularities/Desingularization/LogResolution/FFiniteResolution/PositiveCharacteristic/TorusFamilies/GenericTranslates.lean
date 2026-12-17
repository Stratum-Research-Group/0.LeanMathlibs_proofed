import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PresentationWords
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}

theorem gaussNorm_wordExpansion_congr (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (c : PresentationChain F V) (hV : IsNormalSeparatedVariety V)
    (hI : F.G.IsCoveredByGradedCharts V) {R : Subalgebra k K} (hR : R ∈ V) {ν : K → ℝ} (hν : IsNonarchimedeanMulSeminorm R ν) {l l' : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt R l) (hl' : c.IsPresentationWordAt R l') : ∀ f ∈ R, gaussNorm ν ((wordExpansion l).τ f) = gaussNorm ν ((wordExpansion l').τ f) := by
  intro f hf
  have hk : ∀ p ∈ l, Preserves p.τ R := fun p hp => (hC.mapsCoeffsInto_of_isMember c hV hI hR (isMember_of_isPresentationWordAt hl p hp)).1
  have hk' : ∀ p ∈ l', Preserves p.τ R := fun p hp => (hC.mapsCoeffsInto_of_isMember c hV hI hR (isMember_of_isPresentationWordAt hl' p hp)).1
  exact gaussNorm_eq_of_coeffSpan_eq hG hν (preserves_wordExpansion hA hk) (preserves_wordExpansion hA hk') hf
    (hC.wordAt_eq c hV hR le_rfl hk hk' hl hl' {f})

theorem le_support_and_eqOn_of_isLocalizationOf {z0 z : Subalgebra k K} {w η : SeminormPoint k K} {ν : K → ℝ} (hz : z ≤ w.R) (hloc : IsLocalizationOf z0 w.R)
    (h0 : z0 ≤ z) (hη0 : z0 ≤ η.R) (hν : IsNonarchimedeanMulSeminorm z ν) (hge : ∀ b ∈ z0, w.v b ≤ ν b)
    (hagree : ∀ f ∈ z0, η.v f = ν f) : z ≤ η.R ∧ ∀ f ∈ z, η.v f = ν f := by
  have key : ∀ f ∈ z, f ∈ η.R ∧ η.v f = ν f := by
    intro f hf
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc.2 f (hz hf)
    have hwb : 0 < w.v b := by
      rcases (w.nonneg b).lt_or_eq with h | h
      · exact h
      · exact absurd ((w.supp b hbu.1).1 h.symm) (not_not.mpr hbu)
    have hνb : 0 < ν b := lt_of_lt_of_le hwb (hge b hb)
    have hηb : η.v b ≠ 0 := by rw [hagree b hb]; exact hνb.ne'
    have hbη : IsUnitIn η.R b := by
      by_contra h
      exact hηb ((η.supp b (hη0 hb)).2 h)
    have hb0 : b ≠ 0 := hbu.2.1
    have hmem : a / b ∈ η.R := by
      rw [div_eq_mul_inv]; exact η.R.mul_mem (hη0 ha) hbη.2.2
    refine ⟨hmem, ?_⟩
    have e1 : a = a / b * b := by field_simp
    have m1 : η.v a = η.v (a / b) * η.v b := by
      conv_lhs => rw [e1]
      exact η.mul _ hmem _ (hη0 hb)
    have m2 : ν a = ν (a / b) * ν b := by
      conv_lhs => rw [e1]
      exact hν.mul _ hf _ (h0 hb)
    rw [hagree a ha, hagree b hb] at m1
    rw [m1] at m2
    exact mul_right_cancel₀ hνb.ne' m2
  exact ⟨fun f hf => (key f hf).1, fun f hf => (key f hf).2⟩

theorem le_support_and_apply_eq_gaussNorm_of_isGaussPoint (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k) (c : PresentationChain F V) (hV : IsNormalSeparatedVariety V)
    (hI : F.G.IsCoveredByGradedCharts V) {w η : SeminormPoint k K} (hg : c.IsGaussPoint w η) {z : Subalgebra k K} (hz : z ∈ V)
    (hw : w.HasCenterOn z) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt z l) :
    z ≤ η.R ∧ η.R ∈ V ∧ ∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f) := by
  obtain ⟨R, hR, hwR, hRη, hηV, l₀, hl₀, hf⟩ := hg
  obtain rfl := hP.cen_uniq hV hR hz hwR hw
  refine ⟨hRη, hηV, fun f hf' => ?_⟩
  rw [hf f hf']
  exact gaussNorm_wordExpansion_congr hA hG hC c hV hI hR (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) hl₀ hl f hf'

theorem isGenericTranslate_of_apply_eq_gaussNorm (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hG : GaussNormProperties k) (hP : ValuativePointProperties k) {V' : BirationalSpace k K} (hV' : IsNormalSeparatedVariety V')
    {z ξ : Subalgebra k K} {w η : SeminormPoint k K} {σ : Type} (τ : K → MvPowerSeries σ K) (hz : z ∈ V') (hξ : ξ ∈ V')
    (hle : z ≤ η.R) (hw : w.HasCenterOn z) (hη : η.HasCenterOn ξ) (hK : Preserves τ z)
    (hf : ∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (τ f)) : IsGenericTranslate τ z ξ := by
  have h1 : ∀ f ∈ z, η.v f ≤ 1 := fun f hf' => by
    rw [hf f hf']; exact (hG.le_gaussNorm (hG.isNonarchimedeanMulSeminorm_of_hasCenter hw) (hK f hf')).2.1
  obtain ⟨ξ', hξ', hηξ'⟩ := hP.cen_ex hle h1
  have hξ'V : ξ' ∈ V' := ((hV.gen hV' hz).1 hξ').1
  obtain rfl := hP.cen_uniq hV' hξ hξ'V hη hηξ'
  exact hG.gen τ (isNoetherianRing_of_mem hB hV hV' hz) hK hw hη hξ' hf

theorem isGenericTranslate_wordExpansion_of_isGaussPoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k) (c : PresentationChain F V)
    (hV' : IsNormalSeparatedVariety V) (hI : F.G.IsCoveredByGradedCharts V) {w η : SeminormPoint k K} (hg : c.IsGaussPoint w η) {z ξ : Subalgebra k K}
    (hz : z ∈ V) (hξ : ξ ∈ V) (hw : w.HasCenterOn z) (hη : η.HasCenterOn ξ) {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt z l) :
    (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) ∧ IsGenericTranslate (wordExpansion l).τ z ξ := by
  obtain ⟨hle, -, hf⟩ := le_support_and_apply_eq_gaussNorm_of_isGaussPoint hA hG hC hP c hV' hI hg hz hw hl
  exact ⟨hf, isGenericTranslate_of_apply_eq_gaussNorm hB hV hG hP hV' _ hz hξ hle hw hη (preserves_wordExpansion_of_isPresentationWordAt hA hC hV' hI hz hl) hf⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussPointCenters
