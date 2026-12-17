import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AlgebraMapValue
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ImageSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ScalesByUnit
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.MonomialLocalUniformization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.ChartFromEmbeddedChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldToricCharts
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
universe u

namespace ToricScaling
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem essFiniteType_of_isPoint {R : Subalgebra vk.integer K} (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R) : Algebra.EssFiniteType k K := by
  obtain ⟨A, ⟨⟨s, hs⟩, hfr, -⟩, -⟩ := h
  refine IntermediateField.fg_top_iff.1 ⟨s, eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
  have hle : ∀ y ∈ A, y ∈ IntermediateField.adjoin k (s : Set K) := fun y hy => by
    rw [← hs] at hy
    exact (Algebra.adjoin_le (show (s : Set K) ⊆ ((IntermediateField.adjoin k (s : Set K)).toSubalgebra.restrictScalars
      vk.integer) from IntermediateField.subset_adjoin k _) : Algebra.adjoin vk.integer (s : Set K) ≤ _) hy
  exact div_mem (hle a ha) (hle b hb)

end ToricScaling

namespace ToricScaling
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem scalesByUnit_algebraMap (R : Subalgebra vk.integer K) (τ : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K σ) (c : k) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ScalesByUnit (R : Set K) τ (algebraMap k K c) := by
  classical
  exact ⟨1, fun d => by
    rw [MvPowerSeries.coeff_one]; split_ifs
    exacts [R.one_mem, R.zero_mem], map_one _, by rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, mul_one]⟩

open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters in
theorem mapsCoeffsInto_and_scalesByUnit_of_localization (τ : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesHom vk K σ) (hM : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsDeformationMap τ) (R R' : Subalgebra vk.integer K) {ι' : Type*} (x' : ι' → K)
    (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto τ (R : Set K)) (hSx : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ScalesByUnit (R : Set K) τ (x' i))
    (hle : R ⊔ Algebra.adjoin vk.integer (Set.range x') ≤ R')
    (hloc : ∀ f ∈ R', ∃ g ∈ R ⊔ Algebra.adjoin vk.integer (Set.range x'), ∃ h ∈ R ⊔ Algebra.adjoin vk.integer (Set.range x'),
      h ≠ 0 ∧ h⁻¹ ∈ R' ∧ f = g / h) :
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto τ (R' : Set K) ∧ ∀ i, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ScalesByUnit (R' : Set K) τ (x' i) := by
  set B := R ⊔ Algebra.adjoin vk.integer (Set.range x') with hBdef
  have hB : B ≤ Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricScaling.coeffPreimage B τ := by
    refine sup_le (fun f hf => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.hasCoeffsIn_mono le_sup_left (hK f hf)) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨u, hu, -, he⟩ := hSx i
    change Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (B : Set K) (τ (x' i))
    intro d; rw [he, coeff_C_mul]
    exact B.mul_mem (le_sup_right (a := R) (Algebra.subset_adjoin ⟨i, rfl⟩))
      (le_sup_left (b := Algebra.adjoin vk.integer (Set.range x')) (hu d))
  refine ⟨fun f hf => ?_, fun i => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricScaling.scalesByUnit_of_le (le_sup_left.trans hle) (hSx i)⟩
  obtain ⟨g, hg, h, hh, h0, hi, rfl⟩ := hloc f hf
  rw [div_eq_mul_inv, map_mul]
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.hasCoeffsIn_mul R' (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.hasCoeffsIn_mono hle (hB hg)) (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricScaling.hasCoeffsIn_inv_of_inv_mem R' τ hM h0 hi (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.hasCoeffsIn_mono hle (hB hh)))

end ToricScaling

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

theorem toricRefinement_of_embedsValuedFunctionFields {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (hEmb : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields vk Ω) (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω))) (h1 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PointWithTopRingIsValuation vk) (hTo : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsEmbeddedChartOfChart vk)
    (hFrom : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartOfEmbeddedChart vk) (hMon : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbeddedChartCorrespondence vk) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement vk := by
  classical
  intro K _ _ η C Ψ hv hC hΨ
  have hK : Algebra.EssFiniteType k K := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ToricScaling.essFiniteType_of_isPoint C.pt
  have hk := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing.toFun_algebraMap C
  obtain ⟨v, hvv, hvk⟩ := h1 η hv hk
  obtain ⟨P, hP⟩ := hEmb K (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.GaussTupleIndependence.trdeg_finite_of_essFiniteType hK) v hvk
  have hPi : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P := ⟨hv, fun f => by rw [← hvv f, ← hP f]; rfl, hk⟩
  have hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P P.fieldRange := fun z => AlgHom.mem_fieldRange
  have hinj : Function.Injective P := P.toRingHom.injective
  obtain ⟨C1, hR1⟩ := hTo η P _ hPi hL hK hG C hC
  obtain ⟨hMo1, hSe1, hDe1⟩ := hMon η P _ C C1 hPi hL hC.2.2.2.2 hR1
  obtain ⟨C2, hLE, hSe2, -, ⟨e, γ, γ₀, hγ, -⟩, -, -, hXY, -, hR2⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.existsToricRefinement hG _ C1 (Ψ.image P) (by
    intro ψ hψ; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hψ; exact (hMo1 f).1 (hΨ f hf)) 0 zero_lt_one
  obtain ⟨C3, hC3, hRefines⟩ := hFrom η P _ hPi hL hK hG C2
  obtain ⟨hMo3, hSe3, hDe3⟩ := hMon η P _ C3 C2 hPi hL hC3.2.2.2.2 hRefines
  have hMonomialEqUnitMulTerm := ((Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.monomialProperties hG _ C1).2 C2 hLE).2
  have mem3 : ∀ f, f ∈ C3.R ↔ P f ∈ C2.R := fun f => by
    rw [← SetLike.mem_coe (x := P f), hRefines.1]; exact hinj.mem_set_image.symm
  have mem1 : ∀ f, f ∈ C.R ↔ P f ∈ C1.R := fun f => by
    rw [← SetLike.mem_coe (x := P f), hR1.1]; exact hinj.mem_set_image.symm
  have hRle : C.R ≤ C3.R := fun f hf => (mem3 f).2 (hLE.ring_le ((mem1 f).1 hf))
  obtain ⟨hr1, hc1, -, hx1, -, -⟩ := hR1.2
  obtain ⟨hr3, hc3, -, hx3, -, -⟩ := hRefines.2
  obtain ⟨-, hc2, -, -⟩ := hXY
  refine ⟨C3, hC3, fun ψ hψ => (hSe3 ψ).2 (hSe2 _ (Finset.mem_image_of_mem P hψ)), by omega, hRle,
    fun f hf => (hMo3 f).2 (hLE.isMonomial ((hMo1 f).1 hf)), fun f hf => (hSe3 f).2 (hMonomialEqUnitMulTerm _ ((hSe1 f).1 hf)),
    fun A hA => (hDe3 A).2 (((hDe1 A).1 hA).trans_isRefinedBy hLE), ?_⟩
  intro σ τ hM hkp
  have hP3 : ∀ i, P (C3.x i) = C2.x (Fin.cast hr3.symm i) := fun i => by
    rw [hx3]; simp
  have hC2x : ∀ m, C2.x m = (algebraMap k Ω (γ (e.symm m)))⁻¹ * C1.x (e.symm m) := by
    intro m
    have h := (hγ (e.symm m)).2.2
    rw [Equiv.apply_symm_apply] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).2 (hγ _).1), one_mul]
  have hx3' : ∀ i, C3.x i = algebraMap k K (γ (e.symm (Fin.cast hr3.symm i)))⁻¹ *
      C.x (Fin.cast hr1 (e.symm (Fin.cast hr3.symm i))) := by
    intro i; apply hinj
    rw [hP3, hC2x, hx1]
    simp only [map_mul, map_inv₀, AlgHom.commutes]
  have hx30 : ∀ i, C3.x i ≠ 0 := fun i => C3.x_ne i
  have hprod3 : ∏ i, C3.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx30 i
  set z0 : K := algebraMap k K C2.π * (∏ i, C3.x i)⁻¹ with hz0
  have hPz0 : P z0 = C2.x0 := by
    have hpe := C2.prod_eq
    have hprodP : ∏ i, C2.x i = P (∏ i, C3.x i) := by
      rw [map_prod]; simp only [hP3]
      exact (Fintype.prod_equiv (finCongr hr3.symm) _ _ (fun i => rfl)).symm
    have hne : ∏ i, C2.x i ≠ 0 := by rw [hprodP]; exact (map_ne_zero P).2 hprod3
    rw [hz0, map_mul, map_inv₀, P.commutes, ← hprodP, ← hpe, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  let x'' : Option (Fin C3.r) → K := fun o => Option.elim o z0 C3.x
  have hScalesByUnit : ∀ j, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ScalesByUnit (C.R : Set K) τ (C.x j) := hkp.2.1
  have hS3 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ScalesByUnit (C.R : Set K) τ (C3.x i) := fun i => by
    rw [hx3' i]; exact Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricScaling.scalesByUnit_mul C.R τ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ToricScaling.scalesByUnit_algebraMap C.R τ _) (hScalesByUnit _)
  have hSx : ∀ o, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ScalesByUnit (C.R : Set K) τ (x'' o) := by
    rintro (_ | i)
    · exact Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricScaling.scalesByUnit_mul C.R τ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ToricScaling.scalesByUnit_algebraMap C.R τ _)
        (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricScaling.scalesByUnit_inv C.R τ hprod3 (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricScaling.scalesByUnit_prod C.R τ _ _ fun i _ => hS3 i))
    · exact hS3 i
  have hrange : P '' Set.range x'' = insert C2.x0 (Set.range C2.x) := by
    ext z; constructor
    · rintro ⟨_, ⟨(_ | i), rfl⟩, rfl⟩
      · exact Or.inl hPz0
      · exact Or.inr ⟨Fin.cast hr3.symm i, (hP3 i).symm⟩
    · rintro (rfl | ⟨m, rfl⟩)
      · exact ⟨z0, ⟨none, rfl⟩, hPz0⟩
      · exact ⟨C3.x (Fin.cast hr3 m), ⟨some (Fin.cast hr3 m), rfl⟩, by rw [hP3]; simp⟩
  have hmap : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.imageSubalgebra hPi (C.R ⊔ Algebra.adjoin vk.integer (Set.range x'')) =
      C1.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert C2.x0 (Set.range C2.x)) := by
    rw [← Algebra.adjoin_eq C.R, ← Algebra.adjoin_union, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.imageSubalgebra_adjoin, Set.image_union,
      Algebra.adjoin_union, hrange, ← hR1.1, Algebra.adjoin_eq]
  have hle3 : C.R ⊔ Algebra.adjoin vk.integer (Set.range x'') ≤ C3.R := by
    refine sup_le hRle (Algebra.adjoin_le ?_)
    rintro _ ⟨(_ | i), rfl⟩
    · exact (mem3 _).2 (by show P z0 ∈ C2.R; rw [hPz0]; exact C2.x0_mem.1)
    · exact (mem3 _).2 (by show P (C3.x i) ∈ C2.R; rw [hP3]; exact (C2.x_mem _).1)
  have hloc3 : ∀ f ∈ C3.R, ∃ g ∈ C.R ⊔ Algebra.adjoin vk.integer (Set.range x''),
      ∃ h ∈ C.R ⊔ Algebra.adjoin vk.integer (Set.range x''), h ≠ 0 ∧ h⁻¹ ∈ C3.R ∧ f = g / h := by
    intro f hf
    have hf2 := (mem3 f).1 hf
    rw [hR2] at hf2
    obtain ⟨G, hG', H, hH, hH1, he⟩ := hf2
    rw [← hmap] at hG' hH
    obtain ⟨g, hg, rfl⟩ := hG'
    obtain ⟨h, hh, rfl⟩ := hH
    have h0 : h ≠ 0 := fun h0 => by rw [h0, map_zero, map_zero] at hH1; exact zero_ne_one hH1
    refine ⟨g, hg, h, hh, h0, (mem3 _).2 ?_, hinj (by rw [he, map_div₀])⟩
    rw [map_inv₀]
    apply C2.inv_mem_of_valuation_eq_one _ hH1
    rw [hR2]
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _ (by rw [← hmap]; exact ⟨h, hh, rfl⟩)
  obtain ⟨hKp, hSp⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ToricScaling.mapsCoeffsInto_and_scalesByUnit_of_localization τ hM C.R C3.R x'' hkp.1 hSx hle3 hloc3
  exact ⟨hKp, fun i => hSp (some i), fun j => absurd (j.2.trans_eq hC3.2.2.2.2) (Nat.not_lt_zero _)⟩
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
