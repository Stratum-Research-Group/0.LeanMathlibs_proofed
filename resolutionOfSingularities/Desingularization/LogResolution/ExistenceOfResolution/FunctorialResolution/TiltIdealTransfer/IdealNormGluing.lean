import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IntegralClosureIdealComparison
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.ValuationBounds
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.BoundaryMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosureSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralClosurePowIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormRootsPower
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.IdealNormGluing
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section
variable {R : Type u} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.integralClosurePow_specIdealSheaf (J : Ideal R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow (_root_.Desingularization.Blowup.specIdealSheaf J) 1 = _root_.Desingularization.Blowup.specIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal J) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow_ideal, _root_.Desingularization.Blowup.specIdealSheaf_ideal_top, _root_.Desingularization.Blowup.specIdealSheaf_ideal_top, pow_one]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.map_integralClosureIdeal_ringEquiv (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv J).symm

end

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.idealNormAt_tilt_eq_sup {S : Type u} [CommRing S] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (Kb : tb.Vb.X.IdealSheafData)
    (Ib : Ideal (S ⧸ Ideal.span {((p : ℕ) : S)})) (hIb : Kb.comap tb.e.inv = _root_.Desingularization.Blowup.specIdealSheaf Ib)
    (Gb : Finset (S ⧸ Ideal.span {((p : ℕ) : S)})) (hGb : Ideal.span (Gb : Set _) = Ib)
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (τb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt V (tb.point τb) Kb = ((Gb.sup fun x => V.v (τb x) : ℝ≥0) : ℝ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.point
  rw [Scheme.IdealSheafData.comap_comp, hIb, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf, ← hGb]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.sSup_valuation_map_span V Gb τb

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.untiltIdealNorm_self_eq_sup {Y : Scheme.{u}} (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) (T : Finset χ.S)
    (j : χ.S →+* WittVector p O) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (χ.C.equation p))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm V χ.asChartOfDomain j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow (_root_.Desingularization.Blowup.specIdealSheaf
      (Ideal.span ((Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) '' (T : Set χ.S)))) 1) =
      ((T.sup fun t => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (χ.C.equation p)) (j t) : ℝ≥0) : ℝ) := by
  classical
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V (j (χ.C.equation p)) hD
  obtain ⟨-, hmul, hadd, -, hzero, hle, -⟩ := hN
  set ξ := j (χ.C.equation p) with hξ
  set mk := Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) with hmk
  set J := Ideal.span (mk '' (T : Set χ.S)) with hJ
  set μ : χ.S → ℝ≥0 := fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j x) with hμ
  have hμmul : ∀ x y, μ (x * y) = μ x * μ y := fun x y => by simp only [hμ, map_mul, hmul]
  have hμadd : ∀ x y, μ (x + y) ≤ max (μ x) (μ y) := fun x y => by
    simp only [hμ, map_add]; exact hadd _ _
  have hμneg : ∀ x, μ (-x) = μ x := fun x => by
    simp only [hμ, map_neg]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.untiltNorm_neg V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hD _
  have hμ0 : μ 0 = 0 := by simp only [hμ, map_zero]; exact (hzero 0).2 (Submodule.zero_mem _)
  have hμle : ∀ x, μ x ≤ 1 := fun x => hle _
  set b := T.sup μ with hb
  have hI : ∀ a ∈ Ideal.span (T : Set χ.S), μ a ≤ b := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact Finset.le_sup (f := μ) hx
    | zero => rw [hμ0]; exact zero_le
    | add x y _ _ hx hy => exact (hμadd x y).trans (max_le hx hy)
    | smul c x _ hx =>
      rw [smul_eq_mul, hμmul]
      exact (mul_le_of_le_one_left zero_le (hμle c)).trans hx
  have hspec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow (_root_.Desingularization.Blowup.specIdealSheaf J) 1).comap (𝟙 _)) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal J : Set _) := by
    rw [Scheme.IdealSheafData.comap_id, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.integralClosurePow_specIdealSheaf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf]
  have hup : ∀ s : χ.S, mk s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal J → μ s ≤ b := by
    intro s hs
    obtain ⟨n, c, hc, he⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff J _).1 hs
    have hJm : J = (Ideal.span (T : Set χ.S)).map mk := by rw [hJ, Ideal.map_span]
    have hlift : ∀ i, ∃ c' ∈ Ideal.span (T : Set χ.S) ^ i, mk c' = c i := by
      intro i
      have := hc i
      rw [hJm, ← Ideal.map_pow] at this
      exact (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).1 this
    choose c' hc' hcc' using hlift
    have hker : s ^ n + ∑ i ∈ Finset.range n, c' (n - i) * s ^ i ∈ Ideal.span {χ.C.equation p} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [map_add, map_sum, map_mul, map_pow]
      rw [← he]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hcc' (n - i)]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hker
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.le_of_integral_equation μ hμmul hμadd hμneg hμ0 hμle _ b hI s n c' hc' ?_
    rw [← hz, hμmul]
    have : μ (χ.C.equation p) = 0 := (hzero _).2 (Ideal.mem_span_singleton_self _)
    rw [this, mul_zero]
  have hbdd : BddAbove {r : ℝ | ∃ s : χ.S, mk s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow (_root_.Desingularization.Blowup.specIdealSheaf J) 1).comap (𝟙 _)) ∧
      r = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j s) : ℝ)} := ⟨1, by rintro _ ⟨s, -, rfl⟩; exact_mod_cast hle _⟩
  show sSup {r : ℝ | ∃ s : χ.S, mk s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow (_root_.Desingularization.Blowup.specIdealSheaf J) 1).comap (𝟙 _)) ∧
      r = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j s) : ℝ)} = ((b : ℝ≥0) : ℝ)
  apply le_antisymm
  · refine csSup_le ⟨_, 0, by rw [hspec, map_zero]; exact Submodule.zero_mem _, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [hspec] at hs
    exact_mod_cast hup s hs
  · rcases T.eq_empty_or_nonempty with hT | hT
    · rw [hb, hT, Finset.sup_empty]
      refine le_csSup_of_le hbdd ⟨0, by rw [hspec, map_zero]; exact Submodule.zero_mem _, rfl⟩ ?_
      simp
    · obtain ⟨t, ht, hts⟩ := Finset.exists_mem_eq_sup T hT μ
      rw [hb, hts]
      refine le_csSup hbdd ⟨t, ?_, rfl⟩
      rw [hspec]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.le_integralClosureIdeal J (Ideal.subset_span ⟨t, ht, rfl⟩)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.IdealNormGluing
