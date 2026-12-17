import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.StableNormalizedBlowup
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem zero_mem_of_isCoherentIdeal {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W : Desingularization.LogRegularModels.Model k K}
    (hW : F.G.IsCoveredByInvariantCharts W) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) {R} (hR : R ∈ W) : (0 : K) ∈ J R := by
  rw [← spanIn_eq_self_of_isCoherentIdeal hW hJ hR]; exact zero_mem _

theorem subset_of_isTaylorCoeffIdeal {K : Type u} [Field K] [Algebra k K] {π a MI : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (hMI : IsTaylorCoeffIdeal π a MI R) : a R ⊆ MI R := by
  obtain ⟨cc, τ, h0, -, e⟩ := hMI
  intro f hf; rw [e]
  exact subset_span ⟨f, hf, 0, by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]⟩

theorem sSup_image_taylorCoeffIdeal_le_of_mem_link (H : Hypotheses k) (hS : PrincipalizationCalculus k) (hPt : SeminormPointProperties k) (hI : CoherentIdealProperties k) (A : LocalizedFrame k) (σ I I₁ a MI : Desingularization.LogRegularModels.IdealSheaf k A.K)
    (hσ : A.IsStable σ) (hI0 : A.IsStable I) (hI₁ : A.IsStable I₁) (ha : A.IsStable a)
    (heq : ∀ w ∈ A.F.link, Desingularization.LogRegularModels.idealNorm A.space σ w ≤ Real.exp (-1) * Desingularization.LogRegularModels.idealNorm A.space A.unitIdeal w → HasNeighborhoodOnLink A.F (A.BoundsMutually I A.unitIdeal) w)
    (hw : ∀ w ∈ A.F.link, A.BoundsMutually a I₁ w ∧ A.BoundsMutually I₁ I w)
    {R} (hRX : R ∈ A.space) (hσR : σ R ⊆ A.F.π R) (hMI : IsTaylorCoeffIdeal A.uniformizerIdeal a MI R)
    {w : A.Point} (hwL : w ∈ A.F.link) (c : w.HasCenter R) : sSup (w.v '' MI R) ≤ sSup (w.v '' a R) := by
  have u : ∀ R' ∈ A.space, w.HasCenter R' → R' = R := fun R' h c' => hPt.cen_uniq A.F.var h hRX c' c
  have nσ := idealNorm_eq_sSup_of_hasCenter (J := σ) hRX c u
  have nπ := idealNorm_eq_sSup_of_hasCenter (J := A.F.π) hRX c u
  have na := idealNorm_eq_sSup_of_hasCenter (J := a) hRX c u
  have hone : Desingularization.LogRegularModels.idealNorm A.space A.unitIdeal w = 1 :=
    ((hPt.norm_ops A.F.var (isCoherentIdeal_unitIdeal A) (isCoherentIdeal_unitIdeal A) ⟨R, hRX, c⟩).2.2.2.2.2.2 R hRX c).2 R.one_mem
  have hσle : Desingularization.LogRegularModels.idealNorm A.space σ w ≤ Real.exp (-1) * Desingularization.LogRegularModels.idealNorm A.space A.unitIdeal w := by
    rw [hone, mul_one, ← hwL.2, nσ, nπ]
    exact sSup_image_toFun_mono c hσR (subset_of_isCoherentIdeal A.F.inv A.F.idl hRX) ⟨0, zero_mem_of_isCoherentIdeal A.F.inv hσ.1.1 hRX⟩
  obtain ⟨N, -, hN, hall⟩ := heq w hwL hσle
  have e0 := hall w ⟨hN, hwL⟩
  have h1 := isStable_unitIdeal H A
  have S := fun I' I'' J' (x : A.IsStable I') (y : A.IsStable I'') (z : A.IsStable J') => hS A w hwL I' I'' J' x y z
  have s1 : A.ModelBoundsTaylorNorm A.unitIdeal I₁ w := (S A.unitIdeal I I₁ h1 hI0 hI₁).1 e0.2 (hw w hwL).2.2
  have s2 : A.ModelBoundsTaylorNorm A.unitIdeal a w := (S A.unitIdeal I₁ a h1 hI₁ ha).1 s1 (hw w hwL).1.2
  have hn : Desingularization.LogRegularModels.normalizedBlowup A.space A.unitIdeal = A.space := (S A.unitIdeal A.unitIdeal A.unitIdeal h1 h1 h1).2.2.2.2.2.2.2
  obtain ⟨R', hR', c', ht⟩ := s2
  obtain rfl := u R' (hn ▸ hR') c'
  rw [pullback_self hI A ha.1.1 hRX] at ht
  have nn : 0 ≤ Desingularization.LogRegularModels.idealNorm A.space a w := (hPt.norm_ops A.F.var ha.1.1 ha.1.1 ⟨R', hRX, c⟩).2.2.2.2.1
  have hb := H.see A.K A.j A.F A.space R' (a R') (MI R') (H.sm A.K A.j A.F) hRX (subset_of_isCoherentIdeal A.F.inv ha.1.1 hRX) hMI
    w hwL.1 c (Desingularization.LogRegularModels.idealNorm A.space a w) nn ht
  rw [← na]
  exact csSup_le ⟨_, 0, subset_of_isTaylorCoeffIdeal hMI (zero_mem_of_isCoherentIdeal A.F.inv ha.1.1 hRX), rfl⟩
    (by rintro _ ⟨g, hg, rfl⟩; exact hb g hg)

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel
