import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularCentersOfBlowup
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem zero_mem_of_isCoherentIdeal {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {W : BirationalSpace k K}
    (hW : F.G.IsCoveredByGradedCharts W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) : (0 : K) ∈ J R := by
  rw [← spanIn_eq_self hW hJ hR]
  exact zero_mem _

theorem subset_of_isTaylorCoeffIdeal {K : Type u} [Field K] [Algebra k K] {π a MI : IdealSheaf k K} {R : Subalgebra k K}
    (hMI : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTaylorCoeffIdeal π a MI R) : a R ⊆ MI R := by
  obtain ⟨cc, τ, h0, -, e⟩ := hMI
  intro f hf
  rw [e]
  exact subset_span ⟨f, hf, 0, by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]⟩

theorem sSup_image_taylorCoeffIdeal_le_of_mem_normalizedTube (H : LocalResolutionHypotheses k) (hS : MonomializationCalculus k) (hPt : ValuativePointProperties k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) (σ I I₁ a MI : IdealSheaf k A.K)
    (hσ : A.IsStable σ) (hI0 : A.IsStable I) (hI₁ : A.IsStable I₁) (ha : A.IsStable a)
    (heq : ∀ w ∈ A.F.normalizedTube, idealNorm A.space σ w ≤ Real.exp (-1) * idealNorm A.space A.oneIdeal w → IsEventuallyOnNormalizedTube A.F (A.IsEquivalentAt I A.oneIdeal) w)
    (hw : ∀ w ∈ A.F.normalizedTube, A.IsEquivalentAt a I₁ w ∧ A.IsEquivalentAt I₁ I w)
    {R} (hRX : R ∈ A.space) (hσR : σ R ⊆ A.F.π R) (hMI : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTaylorCoeffIdeal A.boundaryIdeal a MI R)
    {w : A.Point} (hwL : w ∈ A.F.normalizedTube) (c : w.HasCenterOn R) : sSup (w.v '' MI R) ≤ sSup (w.v '' a R) := by
  have u : ∀ R' ∈ A.space, w.HasCenterOn R' → R' = R := fun R' h c' => hPt.cen_uniq A.F.var h hRX c' c
  have nσ := idealNorm_eq_sSup_of_unique_center (J := σ) hRX c u
  have nπ := idealNorm_eq_sSup_of_unique_center (J := A.F.π) hRX c u
  have na := idealNorm_eq_sSup_of_unique_center (J := a) hRX c u
  have hone : idealNorm A.space A.oneIdeal w = 1 :=
    ((hPt.norm_ops A.F.var (isCoherentIdeal_oneIdeal A) (isCoherentIdeal_oneIdeal A) ⟨R, hRX, c⟩).2.2.2.2.2.2 R hRX c).2 R.one_mem
  have hσle : idealNorm A.space σ w ≤ Real.exp (-1) * idealNorm A.space A.oneIdeal w := by
    rw [hone, mul_one, ← hwL.2, nσ, nπ]
    exact sSup_image_toFun_mono c hσR (ideal_subset A.F.inv A.F.idl hRX) ⟨0, zero_mem_of_isCoherentIdeal A.F.inv hσ.1.1 hRX⟩
  obtain ⟨N, -, hN, hall⟩ := heq w hwL hσle
  have e0 := hall w ⟨hN, hwL⟩
  have h1 := isStable_oneIdeal H A
  have S := fun I' I'' J' (x : A.IsStable I') (y : A.IsStable I'') (z : A.IsStable J') => hS A w hwL I' I'' J' x y z
  have s1 : A.IsDominatedAt A.oneIdeal I₁ w := (S A.oneIdeal I I₁ h1 hI0 hI₁).1 e0.2 (hw w hwL).2.2
  have s2 : A.IsDominatedAt A.oneIdeal a w := (S A.oneIdeal I₁ a h1 hI₁ ha).1 s1 (hw w hwL).1.2
  have hn : normalizedBlowup A.space A.oneIdeal = A.space := (S A.oneIdeal A.oneIdeal A.oneIdeal h1 h1 h1).2.2.2.2.2.2.2
  obtain ⟨R', hR', c', ht⟩ := s2
  obtain rfl := u R' (hn ▸ hR') c'
  rw [pullback_self hI A ha.1.1 hRX] at ht
  have nn : 0 ≤ idealNorm A.space a w := (hPt.norm_ops A.F.var ha.1.1 ha.1.1 ⟨R', hRX, c⟩).2.2.2.2.1
  have hb := H.see A.K A.j A.F A.space R' (a R') (MI R') (H.sm A.K A.j A.F) hRX (ideal_subset A.F.inv ha.1.1 hRX) hMI
    w hwL.1 c (idealNorm A.space a w) nn ht
  rw [← na]
  exact csSup_le ⟨_, 0, subset_of_isTaylorCoeffIdeal hMI (zero_mem_of_isCoherentIdeal A.F.inv ha.1.1 hRX), rfl⟩
    (by rintro _ ⟨g, hg, rfl⟩; exact hb g hg)

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
