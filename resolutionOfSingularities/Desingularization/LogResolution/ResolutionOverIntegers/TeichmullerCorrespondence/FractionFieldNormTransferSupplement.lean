import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
section
open NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

private theorem inj : Function.Injective (algebraMap O (FractionRing O)) :=
  IsLocalization.injective _ le_rfl

private theorem nontrivial_of_perfectValuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Nontrivial O := by
  have _ := V
  exact CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'

private theorem valuation_sec_denom_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (z : FractionRing O) :
    V.v ((IsLocalization.sec (nonZeroDivisors O) z).2 : O) ≠ 0 := by
  have := nontrivial_of_perfectValuation V
  exact fun h0 => nonZeroDivisors.coe_ne_zero _ (V.eq_zero _ h0)

private theorem mul_sec_denom_eq (z : FractionRing O) :
    z * algebraMap O (FractionRing O) ((IsLocalization.sec (nonZeroDivisors O) z).2 : O) =
      algebraMap O (FractionRing O) (IsLocalization.sec (nonZeroDivisors O) z).1 :=
  IsLocalization.sec_spec (nonZeroDivisors O) z

private theorem sec_denom_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (z : FractionRing O) :
    ((IsLocalization.sec (nonZeroDivisors O) z).2 : O) ≠ 0 := fun h => valuation_sec_denom_ne_zero V z (by rw [h, map_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_mul (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (z₁ z₂ : FractionRing O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V (z₁ * z₂) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V z₁ * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V z₂ := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  set a₁ := (IsLocalization.sec (nonZeroDivisors O) z₁).1
  set b₁ : O := ((IsLocalization.sec (nonZeroDivisors O) z₁).2 : O)
  set a₂ := (IsLocalization.sec (nonZeroDivisors O) z₂).1
  set b₂ : O := ((IsLocalization.sec (nonZeroDivisors O) z₂).2 : O)
  have h₁ : z₁ * algebraMap O _ b₁ = algebraMap O _ a₁ := mul_sec_denom_eq z₁
  have h₂ : z₂ * algebraMap O _ b₂ = algebraMap O _ a₂ := mul_sec_denom_eq z₂
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_eq_div V _ (a₁ * a₂) (b₁ * b₂) (mul_ne_zero (sec_denom_ne_zero V z₁) (sec_denom_ne_zero V z₂))
    (by rw [map_mul, map_mul, ← h₁, ← h₂]; ring), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_eq_div V z₁ a₁ b₁ (sec_denom_ne_zero V z₁) h₁,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_eq_div V z₂ a₂ b₂ (sec_denom_ne_zero V z₂) h₂, map_mul, map_mul, mul_div_mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_add_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (z₁ z₂ : FractionRing O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V (z₁ + z₂) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V z₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V z₂) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  set a₁ := (IsLocalization.sec (nonZeroDivisors O) z₁).1
  set b₁ : O := ((IsLocalization.sec (nonZeroDivisors O) z₁).2 : O)
  set a₂ := (IsLocalization.sec (nonZeroDivisors O) z₂).1
  set b₂ : O := ((IsLocalization.sec (nonZeroDivisors O) z₂).2 : O)
  have h₁ : z₁ * algebraMap O _ b₁ = algebraMap O _ a₁ := mul_sec_denom_eq z₁
  have h₂ : z₂ * algebraMap O _ b₂ = algebraMap O _ a₂ := mul_sec_denom_eq z₂
  have hb₁ := sec_denom_ne_zero V z₁
  have hb₂ := sec_denom_ne_zero V z₂
  have hv₁ : V.v b₁ ≠ 0 := fun h0 => hb₁ (V.eq_zero _ h0)
  have hv₂ : V.v b₂ ≠ 0 := fun h0 => hb₂ (V.eq_zero _ h0)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_eq_div V _ (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (mul_ne_zero hb₁ hb₂)
    (by rw [map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]; ring), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_eq_div V z₁ a₁ b₁ hb₁ h₁,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_eq_div V z₂ a₂ b₂ hb₂ h₂]
  have e₁ : V.v a₁ / V.v b₁ = V.v (a₁ * b₂) / V.v (b₁ * b₂) := by
    rw [map_mul, map_mul, mul_div_mul_right _ _ hv₂]
  have e₂ : V.v a₂ / V.v b₂ = V.v (a₂ * b₁) / V.v (b₁ * b₂) := by
    rw [map_mul, map_mul, mul_comm (V.v b₁), mul_div_mul_right _ _ hv₁]
  rw [e₁, e₂]
  calc V.v (a₁ * b₂ + a₂ * b₁) / V.v (b₁ * b₂) ≤ max (V.v (a₁ * b₂)) (V.v (a₂ * b₁)) / V.v (b₁ * b₂) := by
        gcongr; exact V.v.map_add _ _
    _ = max (V.v (a₁ * b₂) / V.v (b₁ * b₂)) (V.v (a₂ * b₁) / V.v (b₁ * b₂)) := by
        rcases le_total (V.v (a₁ * b₂)) (V.v (a₂ * b₁)) with h | h
        · rw [max_eq_right h, max_eq_right (by gcongr)]
        · rw [max_eq_left h, max_eq_left (by gcongr)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_eq_zero_iff (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (z : FractionRing O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V z = 0 ↔ z = 0 := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  set a := (IsLocalization.sec (nonZeroDivisors O) z).1
  set b : O := ((IsLocalization.sec (nonZeroDivisors O) z).2 : O)
  have h : z * algebraMap O _ b = algebraMap O _ a := mul_sec_denom_eq z
  have hb := sec_denom_ne_zero V z
  have hvb : V.v b ≠ 0 := fun h0 => hb (V.eq_zero _ h0)
  have hub : algebraMap O (FractionRing O) b ≠ 0 := fun h0 => hb (inj (by rw [h0, map_zero]))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_eq_div V z a b hb h, div_eq_zero_iff]
  constructor
  · rintro (h0 | h0)
    · have ha := V.eq_zero _ h0
      rw [ha, map_zero] at h
      exact (mul_eq_zero.1 h).resolve_right hub
    · exact absurd h0 hvb
  · rintro rfl
    left
    rw [zero_mul] at h
    have : a = 0 := inj (by rw [← h, map_zero])
    rw [this, map_zero]
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable [Algebra Λ (WittVector p O)] [Algebra kb O]

private theorem tiltPoint_valuation_eq_fractionFieldNorm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (x : τP.R) : τP.seminorm (x : Kb) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V (τP.η x) : ℝ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm; rw [dif_pos x.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.exists_liesOver_of_isLinearOverBase (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (h : τP.IsLinearOverBase) : ∃ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb, τP.LiesOver w := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm.mk τP.R τP.seminorm ?_ ?_ ?_ ?_ ?_ ?_ ?_, rfl, fun _ => rfl⟩
  · intro x hx; unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm; rw [dif_neg hx]
  · intro x; unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm; split_ifs <;> simp
  · have := tiltPoint_valuation_eq_fractionFieldNorm V τP 1
    rw [OneMemClass.coe_one, map_one] at this
    rw [this, show (1 : FractionRing O) = algebraMap O _ 1 from (map_one _).symm, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap, map_one,
      NNReal.coe_one]
  · intro x hx y hy
    have e := tiltPoint_valuation_eq_fractionFieldNorm V τP (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_mul, NNReal.coe_mul, ← tiltPoint_valuation_eq_fractionFieldNorm V τP ⟨x, hx⟩, ← tiltPoint_valuation_eq_fractionFieldNorm V τP ⟨y, hy⟩] at e
    exact e
  · intro x hx y hy
    have e := tiltPoint_valuation_eq_fractionFieldNorm V τP (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add] at e
    push_cast at e
    rw [e, tiltPoint_valuation_eq_fractionFieldNorm V τP ⟨x, hx⟩, tiltPoint_valuation_eq_fractionFieldNorm V τP ⟨y, hy⟩, ← NNReal.coe_max]
    exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_add_le V _ _
  · intro c
    have hm : algebraMap kb Kb c ∈ τP.R := Subalgebra.algebraMap_mem _ c
    rw [show algebraMap kb Kb c = ((⟨algebraMap kb Kb c, hm⟩ : τP.R) : Kb) from rfl, tiltPoint_valuation_eq_fractionFieldNorm, h c hm, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap]
    exact_mod_cast V.le_one _
  · intro x hx
    rw [show x = ((⟨x, hx⟩ : τP.R) : Kb) from rfl, tiltPoint_valuation_eq_fractionFieldNorm, NNReal.coe_eq_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_eq_zero_iff]
    exact τP.ker ⟨x, hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.isLinearOverBase_of_isChartTiltOf (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O)
    (h : D.IsChartTiltOf V τP τ) : τP.IsLinearOverBase := by
  obtain ⟨h, hkb, _, hη⟩ := h
  intro a ha
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb (algebraMap kb D.Rb a))
  have h1 := hη (algebraMap kb D.Rb a) s hs
  rw [D.ιkb] at hs
  rw [← hkb a s hs, ← h1]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_eq_v_of_isChartTiltOf (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O)
    (h : D.IsChartTiltOf V τP τ) (x : D.Rb) (s : D.S) (hs : Ideal.Quotient.mk _ s = D.ιb x) :
    τP.seminorm (x : Kb) = (V.v (τ s) : ℝ) := by
  obtain ⟨h, _, _, hη⟩ := h
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm
  rw [dif_pos (h x), hη x s hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_tiltUniformizer_eq_v_tiltUniformizer (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O)
    (h : D.IsChartTiltOf V τP τ) : τP.seminorm ((D.πRb : D.Rb) : Kb) = (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) : ℝ) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_eq_v_of_isChartTiltOf V D τP τ h D.πRb _ D.hπb.symm]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  simp only [map_prod, map_pow]

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
