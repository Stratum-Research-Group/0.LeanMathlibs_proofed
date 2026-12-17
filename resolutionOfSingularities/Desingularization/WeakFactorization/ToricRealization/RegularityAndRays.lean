import Desingularization.WeakFactorization.ToricRealization.LocalCones
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.ToricRealization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization Desingularization.WeakFactorization.ToroidalFans

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K} {R : Subalgebra k K}

theorem isMonomialIdeal_monomialIdeal_pullback [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (B : Finset (Fin m → ℤ)) :
    ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal (_root_.Desingularization.LogRegularModels.pullback X D) (monomialIdeal D ξ B) R := by
  intro R hR
  have h := isMonomialIdeal_monomialIdeal (D := D) (ξ := ξ) B R
  unfold _root_.Desingularization.LogRegularModels.IsMonomialIdeal at h ⊢
  rw [monomials_pullback_eq hS hR]
  exact h

theorem chart_of_toric [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (Δ : RegularFan m) {B : Finset (Fin m → ℤ)}
    (hB : ∀ b ∈ B, ∀ i, 0 ≤ b i)
    (hK2 : ∀ σ ∈ Δ.cones, rationalCone σ ⊆ coordOrthant (divisorSupport ξ R) →
      ∃ τ ∈ Δ.cones, σ ⊆ τ ∧ τ.card = (divisorSupport ξ R).card ∧ ∃ b ∈ B, normalCone B (divisorSupport ξ R) b = rationalCone τ)
    (C : MonomialChart X D ξ R) {σ : Finset (Fin m → ℤ)} (hσΔ : σ ∈ Δ.cones) (hσc : rationalCone σ ⊆ coordOrthant (divisorSupport ξ R))
    {R' : Subalgebra k K} (hspec : R' ∈ _root_.Desingularization.LogRegularModels.spec (toricAlgebra D ξ R σ)) (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R) :
    ∃ τ ∈ Δ.cones, σ ⊆ τ ∧ τ.card = (divisorSupport ξ R).card ∧ rationalCone τ ⊆ coordOrthant (divisorSupport ξ R) ∧
      ∃ M : AddSubmonoid (Fin C.r → ℤ), (M : Set (Fin C.r → ℤ)) = coneExponents C τ ∧
        Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (_root_.Desingularization.LogRegularModels.pullback X D) (chartAlgebra C τ) C.e M C.y C.W C.a₀ ∧ _root_.Desingularization.LogRegularModels.spec (chartAlgebra C τ) ⊆ _root_.Desingularization.LogRegularModels.normalizedBlowup X (monomialIdeal D ξ B) ∧
        R' ∈ _root_.Desingularization.LogRegularModels.spec (chartAlgebra C τ) ∧ R' ∈ _root_.Desingularization.LogRegularModels.spec (chartAlgebra C σ) := by
  have hσv := generator_vanish_off_support hσc
  obtain ⟨τ, hτΔ, hστ, hcard, b, hbB, hN⟩ := hK2 σ hσΔ hσc
  have hτc : rationalCone τ ⊆ coordOrthant (divisorSupport ξ R) := by
    rw [← hN]; exact fun v hv => hv.1
  have hτv := generator_vanish_off_support hτc
  have hgood := goodSet_self hS
  obtain ⟨M, hM, -, hsub, -, hlog⟩ := StarCharts.exists_isEtaleLogChart_normalizedBlowupChart
    (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.idealSheafAxioms k)
    (ChartProperties.normalizedBlowupChartDescription k)
    (normalizedBlowupChartEqAdjoinSaturation_of_saturated k (LogChartProperties.logChartSaturatedExtension k))
    (LogChartProperties.logChartSaturatedExtension k) hgood (J := monomialIdeal D ξ B) C.isLogChart C.spec_subset
    (C.generates hS B hB) (B.finite_toSet.image _) (lift_image_subset C hB) (j := C.lift b) ⟨b, hbB, rfl⟩
  rw [blowup_chart_eq C hB hbB hN] at hsub hlog
  have hR'σ := mem_spec_chartAlgebra_of_toric hS C hσv hspec hdom.1
  refine ⟨τ, hτΔ, hστ, hcard, hτc, M, ?_, hlog, hsub, mem_spec_chartAlgebra_of_face C Δ hτΔ hστ hτv hR'σ, hR'σ⟩
  rw [hM, saturation_eq_coneExponents C B hbB hN]

theorem exists_chart_dual (C : MonomialChart X D ξ R) (Δ : RegularFan m) {τ : Finset (Fin m → ℤ)} (hτΔ : τ ∈ Δ.cones)
    (hτS : ∀ g ∈ τ, ∀ i, ¬ R ≤ ξ i → g i = 0) (g : Fin m → ℤ) :
    ∃ d : Fin C.r → ℤ, ∀ h ∈ τ, ∑ i, h i * C.φ i d = if h = g then 1 else 0 := by
  classical
  by_cases hg : g ∈ τ
  · obtain ⟨b, hb⟩ := Δ.unimodular τ hτΔ
    obtain ⟨j, hj⟩ := hb hg
    let w : Fin m → ℤ := fun i => b.coord j (fun i' => if i = i' then 1 else 0)
    have key : ∀ x : Fin m → ℤ, ∑ i, x i * w i = b.coord j x := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ (b.coord j) x]
      simp [w]
    refine ⟨C.lift w, fun h hh => ?_⟩
    rw [sum_mul_eq_of_vanish C (hτS h hh) (C.lift w) w (fun i hi => C.lift_spec w i hi), key]
    obtain ⟨j', hj'⟩ := hb hh
    subst hj hj'
    simp [Module.Basis.coord_apply, Finsupp.single_apply, b.injective.eq_iff, eq_comm]
  · refine ⟨0, fun h hh => ?_⟩
    have hne : h ≠ g := fun e => hg (e ▸ hh)
    simp [hne]

theorem component_ray [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (Δ : RegularFan m) (C : MonomialChart X D ξ R) {τ : Finset (Fin m → ℤ)}
    (hτΔ : τ ∈ Δ.cones) (hcard : τ.card = (divisorSupport ξ R).card) (hτS : rationalCone τ ⊆ coordOrthant (divisorSupport ξ R))
    {V : _root_.Desingularization.LogRegularModels.Model k K} (hGS' : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X D V) {M : AddSubmonoid (Fin C.r → ℤ)}
    (hMs : (M : Set (Fin C.r → ℤ)) = coneExponents C τ) (hlog : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (_root_.Desingularization.LogRegularModels.pullback X D) (chartAlgebra C τ) C.e M C.y C.W C.a₀)
    (hsubV : _root_.Desingularization.LogRegularModels.spec (chartAlgebra C τ) ⊆ V) {R' : Subalgebra k K} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec (chartAlgebra C τ)) :
    ∀ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X D) R', ∃ g ∈ τ, (∀ a ∈ M, _root_.Desingularization.LogRegularModels.IsUnitIn R' (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) → ∑ i, g i * C.φ i a = 0) ∧
      ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) = ∑ i, g i * C.φ i a := by
  classical
  intro ζ hζ
  have hτv := generator_vanish_off_support hτS
  obtain ⟨ψ, ⟨hψnn, ⟨a0, ha0M, ha0⟩, hψker⟩, hψu, hψord⟩ :=
    ((chart_components k) K X D V (chartAlgebra C τ) C.r C.c C.d C.e M C.y C.W C.a₀ hGS' hlog hsubV R' hR').1 ζ hζ
  let Pm : (Fin m → ℤ) → ((Fin C.r → ℤ) →+ ℤ) := fun h => ∑ i, h i • C.φ i
  have Pm_apply : ∀ h a, Pm h a = ∑ i, h i * C.φ i a := by
    intro h a; simp [Pm]
  have memM : ∀ a, a ∈ M ↔ ∀ h ∈ τ, 0 ≤ Pm h a := by
    intro a
    rw [← SetLike.mem_coe, hMs]
    simp only [coneExponents, Set.mem_ofPred_eq, Pm_apply]
  have dual : ∀ g ∈ τ, ∃ d, ∀ h ∈ τ, Pm h d = if h = g then 1 else 0 := by
    intro g _
    obtain ⟨d, hd⟩ := exists_chart_dual C Δ hτΔ hτv g
    exact ⟨d, fun h hh => by rw [Pm_apply]; exact hd h hh⟩
  choose! d hd using dual
  have dM : ∀ g ∈ τ, d g ∈ M := by
    intro g hg; rw [memM]; intro h hh; rw [hd g hg h hh]; split_ifs <;> norm_num
  have hψM : ∀ a, (∀ h ∈ τ, Pm h a = 0) → ψ a = 0 := by
    intro a ha
    have h1 : a ∈ M := (memM a).2 fun h hh => (ha h hh).ge
    have h2 : -a ∈ M := (memM _).2 fun h hh => by rw [map_neg, ha h hh, neg_zero]
    have := hψnn a h1
    have := hψnn (-a) h2
    rw [map_neg] at this
    omega
  have L1 : ∀ a, ψ a = ∑ h ∈ τ, Pm h a * ψ (d h) := by
    intro a
    have hu : ψ (a - ∑ h ∈ τ, Pm h a • d h) = 0 := by
      apply hψM
      intro h' hh'
      rw [map_sub, map_sum]
      simp only [map_zsmul, smul_eq_mul]
      rw [Finset.sum_congr rfl (fun h hh => by rw [hd h hh h' hh'])]
      simp [mul_ite, hh']
    rw [map_sub, map_sum] at hu
    simp only [map_zsmul, smul_eq_mul] at hu
    linarith
  have cnn : ∀ h ∈ τ, 0 ≤ ψ (d h) := fun h hh => hψnn _ (dM h hh)
  have hsum0 : (∑ h ∈ τ, Pm h a0 * ψ (d h)) ≠ 0 := by rw [← L1, ha0]; norm_num
  obtain ⟨g, hg, hgne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum0
  have cg : ψ (d g) ≠ 0 := fun e => hgne (by rw [e, mul_zero])
  have Z : ∀ a ∈ M, ψ a = 0 → Pm g a = 0 := by
    intro a haM hψa
    rw [L1] at hψa
    have hnn : ∀ h ∈ τ, 0 ≤ Pm h a * ψ (d h) := fun h hh => mul_nonneg ((memM a).1 haM h hh) (cnn h hh)
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hψa g hg
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h cg
  have other : ∀ h ∈ τ, h ≠ g → ψ (d h) = 0 := by
    intro h hh hne
    have hb : ψ (ψ (d h) • d g - ψ (d g) • d h) = 0 := by
      rw [map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm]; ring
    obtain ⟨a₁, ha₁, a₂, ha₂, h₁, h₂, hb'⟩ := hψker _ hb
    have e := congrArg (Pm g) hb'
    rw [map_sub, map_sub, map_zsmul, map_zsmul, Z a₁ ha₁ h₁, Z a₂ ha₂ h₂, hd g hg g hg, hd h hh g hg] at e
    simpa [Ne.symm hne] using e
  have L2 : ∀ a, ψ a = Pm g a * ψ (d g) := by
    intro a
    rw [L1, Finset.sum_eq_single g (fun h hh hne => by rw [other h hh hne, mul_zero]) (fun h => absurd hg h)]
  have c1 : ψ (d g) = 1 := by
    have := L2 a0
    rw [ha0] at this
    exact Int.eq_one_of_mul_eq_one_left (cnn g hg) this.symm
  have L3 : ∀ a, ψ a = ∑ i, g i * C.φ i a := by
    intro a; rw [L2, c1, mul_one, Pm_apply]
  refine ⟨g, hg, fun a haM hu => ?_, fun a => ?_⟩
  · rw [← L3]; exact hψu a haM hu
  · rw [hψord, L3]

theorem regular_at [Desingularization.PerfectBaseField k] (hS : SncSimplicial X D ξ) (Δ : RegularFan m) {B : Finset (Fin m → ℤ)}
    (hB : ∀ b ∈ B, ∀ i, 0 ≤ b i) (hne : B.Nonempty)
    (hK2 : ∀ σ ∈ Δ.cones, rationalCone σ ⊆ coordOrthant (divisorSupport ξ R) →
      ∃ τ ∈ Δ.cones, σ ⊆ τ ∧ τ.card = (divisorSupport ξ R).card ∧ ∃ b ∈ B, normalCone B (divisorSupport ξ R) b = rationalCone τ)
    (C : MonomialChart X D ξ R) {σ : Finset (Fin m → ℤ)} (hσΔ : σ ∈ Δ.cones) (hσc : rationalCone σ ⊆ coordOrthant (divisorSupport ξ R))
    {R' : Subalgebra k K} (hspec : R' ∈ _root_.Desingularization.LogRegularModels.spec (toricAlgebra D ξ R σ)) (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R) :
    IsRegularLocalRing R' := by
  classical
  obtain ⟨τ, hτΔ, -, hcard, hτc, M, hMs, hlog, hsub, hR'τ, -⟩ := chart_of_toric hS Δ hB hK2 C hσΔ hσc hspec hdom
  have hGV : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X D
      (_root_.Desingularization.LogRegularModels.normalizedBlowup X (monomialIdeal D ξ B)) :=
    (local_toric_charts_of_field k).isGoodModelOver_normalizedBlowup K X D X (monomialIdeal D ξ B) (goodSet_self hS)
      (isIdeal_monomialIdeal hS B hB hne) (isMonomialIdeal_monomialIdeal_pullback hS B)
  set V := _root_.Desingularization.LogRegularModels.normalizedBlowup X (monomialIdeal D ξ B) with hV
  have hR'V : R' ∈ V := hsub hR'τ
  have hnv : _root_.Desingularization.LogRegularModels.IsNormalVariety V := hGV.2.2.1
  have : IsLocalRing R' := _root_.Desingularization.SemistableReduction.SchemeModels.RegularParameters.isLocalRing_of_mem hnv hR'V
  have hpt := MonomialIdeals.isPoint_of_mem hnv hR'V
  have hτv := generator_vanish_off_support hτc
  have hfin := (local_toric_charts_of_field k).fin K X D V hGV R' hR'V
  have hcomp := (chart_components k) K X D V (chartAlgebra C τ) C.r C.c C.d C.e M C.y C.W C.a₀ hGV hlog hsub R' hR'τ
  have ray := fun ζ (hζ : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X D) R') =>
    component_ray hS Δ C hτΔ hcard hτc hGV hMs hlog hsub hR'τ ζ hζ
  have single : ∀ ζ : ↥(Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X D) R'),
      (Pi.single ζ 1 : _ → ℤ) ∈ monomialLattice V (_root_.Desingularization.LogRegularModels.pullback X D) R' := by
    intro ζ
    obtain ⟨g, hg, -, hgord⟩ := ray ζ.1 ζ.2
    obtain ⟨d, hd⟩ := exists_chart_dual C Δ hτΔ hτv g
    have hdM : d ∈ M := by
      rw [← SetLike.mem_coe, hMs]; intro h hh; rw [hd h hh]; split_ifs <;> norm_num
    have hmono := MonomialIdeals.laurentMonomial_mem_monomials_of_isEtaleLogChart hlog hR'τ
      (MonomialIdeals.pullback_subset_of_isGoodModelOver hGV R') hdM
    apply AddSubgroup.subset_closure
    refine ⟨_, hmono, ?_⟩
    funext ζ'
    show Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord _ ζ'.1 _ = _
    by_cases hζ' : ζ' = ζ
    · subst hζ'
      rw [hgord d, hd g hg]; simp
    · obtain ⟨g', hg', -, hg'ord⟩ := ray ζ'.1 ζ'.2
      rw [hg'ord d, hd g' hg', Pi.single_apply, if_neg hζ']
      rw [if_neg]
      intro hgg
      apply hζ'
      apply Subtype.ext
      exact hcomp.2.2.1 ζ'.1 ζ'.2 ζ.1 ζ.2 (fun a => by rw [hg'ord a, hgord a, hgg])
  have hlat : monomialLattice V (_root_.Desingularization.LogRegularModels.pullback X D) R' = ⊤ := by
    have := hfin.fintype
    refine eq_top_iff.2 fun f _ => ?_
    rw [← Finset.univ_sum_single f]
    refine AddSubgroup.sum_mem _ fun ζ _ => ?_
    have e : (Pi.single ζ (f ζ) : _ → ℤ) = f ζ • (Pi.single ζ 1 : _ → ℤ) := by
      funext x; by_cases h : x = ζ
      · subst h; simp
      · simp [h]
    rw [e]
    exact AddSubgroup.zsmul_mem _ (single ζ) _
  have hsnc := BoundaryComponents.snc_of_monomialLattice_eq_top
    (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k)
    (ChartProperties.idealSheafAxioms k) (LogChartProperties.existsLogChartNearPoint k)
    (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k)
    (LogChartProperties.monomialDivisorUnitTimesMonomial k) (LogChartProperties.monoidMonomialsAreMonomial k)
    (LogChartProperties.noFreeParametersOnStratum k) (ChartProperties.krullProperty k)
    (LogChartProperties.unitMonomialExponentMemUnitFaceGroup k) (LogChartProperties.sncIffMonoidFree k)
    hGV hR'V hlat
  exact (SncRegularity.isRegularLocalRing_and_exists_params_of_snc (ChartProperties.subalgebraSpectrumProperties k)
    (LogChartProperties.dimensionFormulaAtPoint k) _ R' hpt hsnc).1

end Desingularization.WeakFactorization.ToricRealization
