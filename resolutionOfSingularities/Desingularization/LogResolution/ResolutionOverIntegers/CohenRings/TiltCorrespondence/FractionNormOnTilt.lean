import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

private theorem inj : Function.Injective (algebraMap O (FractionRing O)) :=
  IsLocalization.injective _ le_rfl

private theorem nontrivial_of_perfectCompleteValuation (V : PerfectCompleteValuation p O) : Nontrivial O := by
  have _ := V
  exact CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'

private theorem valuation_sec_snd_ne_zero (V : PerfectCompleteValuation p O) (z : FractionRing O) :
    V.v ((IsLocalization.sec (nonZeroDivisors O) z).2 : O) ≠ 0 := by
  have := nontrivial_of_perfectCompleteValuation V
  exact fun h0 => nonZeroDivisors.coe_ne_zero _ (V.eq_zero _ h0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_eq_div (V : PerfectCompleteValuation p O) (z : FractionRing O) (a b : O) (hb : b ≠ 0)
    (h : z * algebraMap O (FractionRing O) b = algebraMap O (FractionRing O) a) : fractionNorm V z = V.v a / V.v b := by
  have hs := IsLocalization.sec_spec (nonZeroDivisors O) z
  set a0 := (IsLocalization.sec (nonZeroDivisors O) z).1
  set b0 : O := ((IsLocalization.sec (nonZeroDivisors O) z).2 : O)
  have hb0 : V.v b0 ≠ 0 := valuation_sec_snd_ne_zero V z
  have hvb : V.v b ≠ 0 := fun h0 => hb (V.eq_zero _ h0)
  have e : a0 * b = a * b0 := by
    apply inj
    rw [map_mul, map_mul, ← hs, ← h]; ring
  unfold fractionNorm
  rw [div_eq_div_iff hb0 hvb, ← map_mul, ← map_mul, e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_algebraMap (V : PerfectCompleteValuation p O) (c : O) : fractionNorm V (algebraMap O (FractionRing O) c) = V.v c := by
  have := nontrivial_of_perfectCompleteValuation V
  rw [fractionNorm_eq_div V _ c 1 one_ne_zero (by rw [map_one, mul_one]), map_one, div_one]

private theorem mul_algebraMap_sec_snd (z : FractionRing O) :
    z * algebraMap O (FractionRing O) ((IsLocalization.sec (nonZeroDivisors O) z).2 : O) =
      algebraMap O (FractionRing O) (IsLocalization.sec (nonZeroDivisors O) z).1 :=
  IsLocalization.sec_spec (nonZeroDivisors O) z

private theorem sec_snd_ne_zero (V : PerfectCompleteValuation p O) (z : FractionRing O) :
    ((IsLocalization.sec (nonZeroDivisors O) z).2 : O) ≠ 0 := fun h => valuation_sec_snd_ne_zero V z (by rw [h, map_zero])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_mul (V : PerfectCompleteValuation p O) (z₁ z₂ : FractionRing O) : fractionNorm V (z₁ * z₂) = fractionNorm V z₁ * fractionNorm V z₂ := by
  have := ExistsTiltPointOfChartTilt.isDomain V
  set a₁ := (IsLocalization.sec (nonZeroDivisors O) z₁).1
  set b₁ : O := ((IsLocalization.sec (nonZeroDivisors O) z₁).2 : O)
  set a₂ := (IsLocalization.sec (nonZeroDivisors O) z₂).1
  set b₂ : O := ((IsLocalization.sec (nonZeroDivisors O) z₂).2 : O)
  have h₁ : z₁ * algebraMap O _ b₁ = algebraMap O _ a₁ := mul_algebraMap_sec_snd z₁
  have h₂ : z₂ * algebraMap O _ b₂ = algebraMap O _ a₂ := mul_algebraMap_sec_snd z₂
  rw [fractionNorm_eq_div V _ (a₁ * a₂) (b₁ * b₂) (mul_ne_zero (sec_snd_ne_zero V z₁) (sec_snd_ne_zero V z₂))
    (by rw [map_mul, map_mul, ← h₁, ← h₂]; ring), fractionNorm_eq_div V z₁ a₁ b₁ (sec_snd_ne_zero V z₁) h₁,
    fractionNorm_eq_div V z₂ a₂ b₂ (sec_snd_ne_zero V z₂) h₂, map_mul, map_mul, mul_div_mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_add_le_max (V : PerfectCompleteValuation p O) (z₁ z₂ : FractionRing O) :
    fractionNorm V (z₁ + z₂) ≤ max (fractionNorm V z₁) (fractionNorm V z₂) := by
  have := ExistsTiltPointOfChartTilt.isDomain V
  set a₁ := (IsLocalization.sec (nonZeroDivisors O) z₁).1
  set b₁ : O := ((IsLocalization.sec (nonZeroDivisors O) z₁).2 : O)
  set a₂ := (IsLocalization.sec (nonZeroDivisors O) z₂).1
  set b₂ : O := ((IsLocalization.sec (nonZeroDivisors O) z₂).2 : O)
  have h₁ : z₁ * algebraMap O _ b₁ = algebraMap O _ a₁ := mul_algebraMap_sec_snd z₁
  have h₂ : z₂ * algebraMap O _ b₂ = algebraMap O _ a₂ := mul_algebraMap_sec_snd z₂
  have hb₁ := sec_snd_ne_zero V z₁
  have hb₂ := sec_snd_ne_zero V z₂
  have hv₁ : V.v b₁ ≠ 0 := fun h0 => hb₁ (V.eq_zero _ h0)
  have hv₂ : V.v b₂ ≠ 0 := fun h0 => hb₂ (V.eq_zero _ h0)
  rw [fractionNorm_eq_div V _ (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (mul_ne_zero hb₁ hb₂)
    (by rw [map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]; ring), fractionNorm_eq_div V z₁ a₁ b₁ hb₁ h₁,
    fractionNorm_eq_div V z₂ a₂ b₂ hb₂ h₂]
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_eq_zero_iff (V : PerfectCompleteValuation p O) (z : FractionRing O) : fractionNorm V z = 0 ↔ z = 0 := by
  have := ExistsTiltPointOfChartTilt.isDomain V
  set a := (IsLocalization.sec (nonZeroDivisors O) z).1
  set b : O := ((IsLocalization.sec (nonZeroDivisors O) z).2 : O)
  have h : z * algebraMap O _ b = algebraMap O _ a := mul_algebraMap_sec_snd z
  have hb := sec_snd_ne_zero V z
  have hvb : V.v b ≠ 0 := fun h0 => hb (V.eq_zero _ h0)
  have hub : algebraMap O (FractionRing O) b ≠ 0 := fun h0 => hb (inj (by rw [h0, map_zero]))
  rw [fractionNorm_eq_div V z a b hb h, div_eq_zero_iff]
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

private theorem tiltPoint_seminorm_eq_fractionNorm (V : PerfectCompleteValuation p O) (τP : TiltPoint V kb Kb) (x : τP.R) : τP.seminorm (x : Kb) = (fractionNorm V (τP.η x) : ℝ) := by
  unfold TiltPoint.seminorm; rw [dif_pos x.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_liesOver_of_seminorm_le_one (V : PerfectCompleteValuation p O) (τP : TiltPoint V kb Kb) (h : ∀ c : kb, τP.seminorm (algebraMap kb Kb c) ≤ 1) :
    ∃ w : LocalSeminorm kb Kb, τP.LiesOver w := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  refine ⟨LocalSeminorm.mk τP.R τP.seminorm ?_ ?_ ?_ ?_ ?_ ?_ ?_, rfl, fun _ => rfl⟩
  · intro x hx; unfold TiltPoint.seminorm; rw [dif_neg hx]
  · intro x; unfold TiltPoint.seminorm; split_ifs <;> simp
  · have := tiltPoint_seminorm_eq_fractionNorm V τP 1
    rw [OneMemClass.coe_one, map_one] at this
    rw [this, show (1 : FractionRing O) = algebraMap O _ 1 from (map_one _).symm, fractionNorm_algebraMap, map_one,
      NNReal.coe_one]
  · intro x hx y hy
    have e := tiltPoint_seminorm_eq_fractionNorm V τP (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, fractionNorm_mul, NNReal.coe_mul, ← tiltPoint_seminorm_eq_fractionNorm V τP ⟨x, hx⟩, ← tiltPoint_seminorm_eq_fractionNorm V τP ⟨y, hy⟩] at e
    exact e
  · intro x hx y hy
    have e := tiltPoint_seminorm_eq_fractionNorm V τP (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add] at e
    push_cast at e
    rw [e, tiltPoint_seminorm_eq_fractionNorm V τP ⟨x, hx⟩, tiltPoint_seminorm_eq_fractionNorm V τP ⟨y, hy⟩, ← NNReal.coe_max]
    exact_mod_cast fractionNorm_add_le_max V _ _
  · exact h
  · intro x hx
    rw [show x = ((⟨x, hx⟩ : τP.R) : Kb) from rfl, tiltPoint_seminorm_eq_fractionNorm, NNReal.coe_eq_zero, fractionNorm_eq_zero_iff]
    exact τP.ker ⟨x, hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (τP : TiltPoint V kb Kb) (τ : D.S →+* O)
    (h : D.IsChartForm V τP τ) (x : D.Rb) (s : D.S) (hs : Ideal.Quotient.mk _ s = D.ιb x) :
    τP.seminorm (x : Kb) = (V.v (τ s) : ℝ) := by
  obtain ⟨h, _, hη⟩ := h
  unfold TiltPoint.seminorm
  rw [dif_pos (h x), hη x s hs, fractionNorm_algebraMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_algebraMap_le_one_of_isChartForm (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (τP : TiltPoint V kb Kb) (τ : D.S →+* O)
    (h : D.IsChartForm V τP τ) (c : kb) : τP.seminorm (algebraMap kb Kb c) ≤ 1 := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb (algebraMap kb D.Rb c))
  have e := seminorm_tiltAffineRing_eq_of_isChartForm V D τP τ h (algebraMap kb D.Rb c) s hs
  rw [Subalgebra.coe_algebraMap] at e
  rw [e]
  exact_mod_cast V.le_one _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltUniformizer_of_isChartForm (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (τP : TiltPoint V kb Kb) (τ : D.S →+* O)
    (h : D.IsChartForm V τP τ) : τP.seminorm ((D.πRb : D.Rb) : Kb) = (V.v (boundaryMonomialAt D.C τ) : ℝ) := by
  rw [seminorm_tiltAffineRing_eq_of_isChartForm V D τP τ h D.πRb _ D.hπb.symm]
  unfold boundaryMonomialAt Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial
  simp only [map_prod, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartForm_support_mem_spec (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (τP : TiltPoint V kb Kb) (τ : D.S →+* O)
    (h : D.IsChartForm V τP τ) : ∃ τP' : TiltPoint V kb Kb, D.IsChartForm V τP' τ ∧ τP'.R ∈ spec D.Rb := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  obtain ⟨hsub, htilt, hη⟩ := h
  have hle : D.Rb ≤ τP.R := fun x hx => hsub ⟨x, hx⟩
  let g : D.Rb →+* FractionRing O := τP.η.comp (Subalgebra.inclusion hle).toRingHom
  let q : Ideal D.Rb := RingHom.ker g
  have hq : q.IsPrime := RingHom.ker_isPrime g
  have hunit : ∀ b : D.Rb, b ∉ q → IsUnitIn τP.R (b : Kb) := fun b hb => by
    by_contra hu
    exact hb ((τP.ker ⟨b, hle b.2⟩).2 hu)
  have hR0 : localizationAt D.Rb q ≤ τP.R := by
    unfold localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hle hx
    · exact (hunit b hb).2.2
  refine ⟨{ R := localizationAt D.Rb q, η := τP.η.comp (Subalgebra.inclusion hR0).toRingHom, ker := ?_ },
    ⟨fun x => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.le_localizationAt _ _ x.2, htilt, fun x s hs => hη x s hs⟩, ⟨q, hq, rfl⟩⟩
  intro x
  have hx := x.2
  simp only [RingHom.comp_apply]
  constructor
  · intro h0 hU
    have h1 := (τP.ker (Subalgebra.inclusion hR0 x)).1 h0
    exact h1 ⟨hR0 hU.1, hU.2.1, hR0 hU.2.2⟩
  · intro hnU
    by_contra h0
    apply hnU
    obtain ⟨a, b, hb, hab⟩ := (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.mem_localizationAt_iff hq).1 hx
    have hb0 : (b : Kb) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.coe_ne_zero_of_not_mem hb
    have hx0 : (x : Kb) ≠ 0 := by
      intro hx0
      apply h0
      have : Subalgebra.inclusion hR0 x = 0 := Subtype.ext (by simpa using hx0)
      show τP.η (Subalgebra.inclusion hR0 x) = 0
      rw [this, map_zero]
    have ha : (a : Kb) = x * b := by rw [hab, div_mul_cancel₀ _ hb0]
    have hga : g a ≠ 0 := by
      have e : (⟨(a : Kb), hle a.2⟩ : τP.R) = Subalgebra.inclusion hR0 x * ⟨(b : Kb), hle b.2⟩ :=
        Subtype.ext (by simp [ha])
      have hgb : g b ≠ 0 := hb
      show τP.η ⟨(a : Kb), hle a.2⟩ ≠ 0
      rw [e, map_mul]
      exact mul_ne_zero h0 hgb
    have ha0 : a ∉ q := hga
    refine ⟨hx, hx0, ?_⟩
    have : (x : Kb)⁻¹ = b * (a : Kb)⁻¹ := by
      rw [hab, inv_div, div_eq_mul_inv]
    rw [this]
    exact mul_mem (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.le_localizationAt _ _ b.2) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.inv_mem_localizationAt ha0)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer
