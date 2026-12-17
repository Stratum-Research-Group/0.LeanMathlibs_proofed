import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CompatiblePowerRoots
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CompletedAlgebraicClosure

universe u

section

variable {R0 : Type u} [CommRing R0] (w : R0 → ℝ≥0) (hw : IsMulUltrametricSeminorm w)

def valuationOfSeminorm : Valuation R0 ℝ≥0 where
  toFun := w
  map_zero' := hw.1
  map_one' := hw.2.1
  map_mul' := hw.2.2.1
  map_add_le_max' := hw.2.2.2

abbrev QuotientBySupport := R0 ⧸ (valuationOfSeminorm w hw).supp

noncomputable def quotientValuation : Valuation (QuotientBySupport w hw) ℝ≥0 := (valuationOfSeminorm w hw).onQuot le_rfl

instance instIsDomainQuotientBySupport : IsDomain (QuotientBySupport w hw) := Ideal.Quotient.isDomain _

theorem nonZeroDivisors_le_primeCompl_supp : nonZeroDivisors (QuotientBySupport w hw) ≤ (quotientValuation w hw).supp.primeCompl := by
  intro x hx hsupp
  have h0 := Valuation.supp_quot_supp (valuationOfSeminorm w hw)
  change x ∈ ((valuationOfSeminorm w hw).onQuot le_rfl).supp at hsupp
  rw [h0, Ideal.zero_eq_bot, Ideal.mem_bot] at hsupp
  exact nonZeroDivisors.ne_zero hx hsupp

abbrev FractionFieldOfQuotient := FractionRing (QuotientBySupport w hw)

noncomputable def fractionFieldValuation : Valuation (FractionFieldOfQuotient w hw) ℝ≥0 :=
  (quotientValuation w hw).extendToLocalization (nonZeroDivisors_le_primeCompl_supp w hw) (FractionFieldOfQuotient w hw)

noncomputable def absoluteValue : AbsoluteValue (FractionFieldOfQuotient w hw) ℝ where
  toFun x := (fractionFieldValuation w hw x : ℝ)
  map_mul' x y := by simp [map_mul]
  nonneg' x := (fractionFieldValuation w hw x).2
  eq_zero' x := by simp
  add_le' x y := by
    have h := ((fractionFieldValuation w hw).map_add x y).trans (max_le_add_of_nonneg (by positivity) (by positivity))
    have h' := NNReal.coe_le_coe.2 h
    rwa [NNReal.coe_add] at h'

noncomputable instance instNormedFieldFractionField : NormedField (FractionFieldOfQuotient w hw) := (absoluteValue w hw).toNormedField

theorem norm_eq_fractionFieldValuation (x : FractionFieldOfQuotient w hw) : ‖x‖ = (fractionFieldValuation w hw x : ℝ) := rfl

noncomputable def toFractionField : R0 →+* FractionFieldOfQuotient w hw :=
  (algebraMap (QuotientBySupport w hw) (FractionFieldOfQuotient w hw)).comp (Ideal.Quotient.mk (valuationOfSeminorm w hw).supp)

theorem norm_toFractionField (g : R0) : ‖toFractionField w hw g‖ = w g := by
  show ((fractionFieldValuation w hw) (algebraMap (QuotientBySupport w hw) (FractionFieldOfQuotient w hw) (Ideal.Quotient.mk (valuationOfSeminorm w hw).supp g)) : ℝ) = w g
  rw [fractionFieldValuation, Valuation.extendToLocalization_apply_map_apply]
  rfl

instance instIsUltrametricDistFractionField : IsUltrametricDist (FractionFieldOfQuotient w hw) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    simp only [norm_eq_fractionFieldValuation]
    exact_mod_cast (fractionFieldValuation w hw).map_add x y

abbrev CompletedFractionField := UniformSpace.Completion (FractionFieldOfQuotient w hw)

instance instIsUltrametricDistCompletedFractionField : IsUltrametricDist (CompletedFractionField w hw) := IsUltrametricDist.of_normedAlgebra (FractionFieldOfQuotient w hw)

noncomputable def toCompletedFractionField : R0 →+* CompletedFractionField w hw :=
  (UniformSpace.Completion.coeRingHom : FractionFieldOfQuotient w hw →+* CompletedFractionField w hw).comp (toFractionField w hw)

theorem norm_toCompletedFractionField (g : R0) : ‖toCompletedFractionField w hw g‖ = w g := by
  show ‖((toFractionField w hw g : FractionFieldOfQuotient w hw) : CompletedFractionField w hw)‖ = w g
  rw [UniformSpace.Completion.norm_coe, norm_toFractionField]

variable [hf : Fact (∃ g, 0 < w g ∧ w g < 1)]

noncomputable instance instNontriviallyNormedFieldCompletedFractionField : NontriviallyNormedField (CompletedFractionField w hw) where
  __ : NormedField (CompletedFractionField w hw) := inferInstance
  non_trivial := by
    obtain ⟨g, h0, h1⟩ := hf.out
    refine ⟨(toCompletedFractionField w hw g)⁻¹, ?_⟩
    rw [norm_inv, norm_toCompletedFractionField]
    exact (one_lt_inv₀ (by exact_mod_cast h0)).2 (by exact_mod_cast h1)

abbrev AlgClosureOfCompletion := AlgebraicClosure (CompletedFractionField w hw)

noncomputable instance instNormedFieldAlgClosure : NormedField (AlgClosureOfCompletion w hw) := spectralNorm.normedField (CompletedFractionField w hw) (AlgClosureOfCompletion w hw)

theorem norm_eq_spectralNorm (x : AlgClosureOfCompletion w hw) : ‖x‖ = spectralNorm (CompletedFractionField w hw) (AlgClosureOfCompletion w hw) x := rfl

theorem norm_algebraMap_algClosureOfCompletion (k : CompletedFractionField w hw) : ‖algebraMap (CompletedFractionField w hw) (AlgClosureOfCompletion w hw) k‖ = ‖k‖ := by
  rw [norm_eq_spectralNorm, spectralNorm_extends]

instance instIsUltrametricDistAlgClosure : IsUltrametricDist (AlgClosureOfCompletion w hw) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := CompletedFractionField w hw) (L := AlgClosureOfCompletion w hw))

abbrev CompletedAlgClosure := UniformSpace.Completion (AlgClosureOfCompletion w hw)

instance instIsUltrametricDistCompletedAlgClosure : IsUltrametricDist (CompletedAlgClosure w hw) := IsUltrametricDist.of_normedAlgebra (AlgClosureOfCompletion w hw)

noncomputable def toAlgClosure : R0 →+* AlgClosureOfCompletion w hw := (algebraMap (CompletedFractionField w hw) (AlgClosureOfCompletion w hw)).comp (toCompletedFractionField w hw)

theorem norm_toAlgClosure (g : R0) : ‖toAlgClosure w hw g‖ = w g := by
  show ‖algebraMap (CompletedFractionField w hw) (AlgClosureOfCompletion w hw) (toCompletedFractionField w hw g)‖ = w g
  rw [norm_algebraMap_algClosureOfCompletion, norm_toCompletedFractionField]

noncomputable def coeCompletion : AlgClosureOfCompletion w hw →+* CompletedAlgClosure w hw := UniformSpace.Completion.coeRingHom

theorem norm_coeCompletion (x : AlgClosureOfCompletion w hw) : ‖coeCompletion w hw x‖ = ‖x‖ := UniformSpace.Completion.norm_coe x

end

theorem exists_complete_valuationDomain_extension (p : ℕ) [Fact p.Prime] {R0 : Type u} [CommRing R0] (w : R0 → ℝ≥0) (hw : IsMulUltrametricSeminorm w)
    (hle : ∀ g, w g ≤ 1) (hnt : ∃ g, 0 < w g ∧ w g < 1) :
    ∃ (Ω : Type u) (_ : CommRing Ω) (_ : IsDomain Ω) (nΩ : Ω → ℝ≥0) (ι : R0 →+* Ω),
      IsMulUltrametricSeminorm nΩ ∧ (∀ a, nΩ a ≤ 1) ∧ (∀ g, nΩ (ι g) = w g) ∧
      (∀ a b : Ω, nΩ a ≤ nΩ b → b ≠ 0 → b ∣ a) ∧ (∀ a : Ω, nΩ a = 0 → a = 0) ∧
      (∀ ϖ : Ω, ϖ ≠ 0 → nΩ ϖ < 1 → IsAdicComplete (Ideal.span {ϖ}) Ω) ∧
      ∀ g, ∃ y : ℕ → Ω, y 0 = ι g ∧ ∀ k, y (k + 1) ^ p = y k := by
  haveI : Fact (∃ g, 0 < w g ∧ w g < 1) := ⟨hnt⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hι : ∀ g, coeCompletion w hw (toAlgClosure w hw g) ∈ closedUnitBall (CompletedAlgClosure w hw) := fun g => by
    rw [mem_closedUnitBall, norm_coeCompletion, norm_toAlgClosure]; exact_mod_cast hle g
  let ιB : R0 →+* closedUnitBall (CompletedAlgClosure w hw) := ((coeCompletion w hw).comp (toAlgClosure w hw)).codRestrict _ hι
  refine ⟨closedUnitBall (CompletedAlgClosure w hw), inferInstance, inferInstance, fun a => ‖(a : CompletedAlgClosure w hw)‖₊, ιB,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro x y; simp
  · intro x y
    show ‖((x : CompletedAlgClosure w hw) + (y : CompletedAlgClosure w hw))‖₊ ≤ max ‖(x : CompletedAlgClosure w hw)‖₊ ‖(y : CompletedAlgClosure w hw)‖₊
    exact IsUltrametricDist.nnnorm_add_le_max _ _
  · intro a
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    exact a.2
  · intro g
    refine NNReal.coe_injective ?_
    rw [coe_nnnorm]
    show ‖coeCompletion w hw (toAlgClosure w hw g)‖ = _
    rw [norm_coeCompletion, norm_toAlgClosure]
  · intro a b hab hb
    have hab' : ‖(a : CompletedAlgClosure w hw)‖₊ ≤ ‖(b : CompletedAlgClosure w hw)‖₊ := hab
    have hab'' : ‖(a : CompletedAlgClosure w hw)‖ ≤ ‖(b : CompletedAlgClosure w hw)‖ := by
      have := NNReal.coe_le_coe.2 hab'; rwa [coe_nnnorm, coe_nnnorm] at this
    have hb' : (b : CompletedAlgClosure w hw) ≠ 0 := fun e => hb (Subtype.ext e)
    have hc : (a : CompletedAlgClosure w hw) / (b : CompletedAlgClosure w hw) ∈ closedUnitBall (CompletedAlgClosure w hw) := by
      rw [mem_closedUnitBall, norm_div]
      exact div_le_one_of_le₀ hab'' (norm_nonneg _)
    refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul]
    field_simp
  · intro a ha
    have h2 : ‖(a : CompletedAlgClosure w hw)‖₊ = 0 := ha
    rw [nnnorm_eq_zero] at h2
    exact Subtype.ext h2
  · intro ϖ h0 h1
    have h1' : ‖(ϖ : CompletedAlgClosure w hw)‖₊ < 1 := h1
    exact isAdicComplete_closedUnitBall ϖ h0 (by
      have := NNReal.coe_lt_coe.2 h1'; rwa [coe_nnnorm, NNReal.coe_one] at this)
  · intro g
    obtain ⟨s, hs0, hsp, hs1⟩ := exists_compatible_pow_roots_norm_le_one p hp (toAlgClosure w hw g) (by rw [norm_toAlgClosure]; exact_mod_cast hle g)
    refine ⟨fun k => ⟨coeCompletion w hw (s k), by rw [mem_closedUnitBall, norm_coeCompletion]; exact hs1 k⟩, ?_, fun k => ?_⟩
    · apply Subtype.ext
      show coeCompletion w hw (s 0) = coeCompletion w hw (toAlgClosure w hw g)
      rw [hs0]
    · apply Subtype.ext
      rw [SubmonoidClass.coe_pow]
      show coeCompletion w hw (s (k + 1)) ^ p = coeCompletion w hw (s k)
      rw [← map_pow, hsp]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction
