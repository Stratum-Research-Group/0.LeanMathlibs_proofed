import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricChartEssFiniteType
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseDerivationChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionLimits
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.InitialPowerInvariant
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TwistedCaseAbsoluteCoordinates
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisMonomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricAmbientSubring

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

noncomputable def localizationEquivAmbientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) :
    S.S ≃+* S.ambientSubring :=
  RingEquiv.ofBijective
    ({ toFun := fun s => ⟨((s : l) : Ω), Subalgebra.mem_map.2 ⟨(s : l), s.2, rfl⟩⟩
       map_one' := rfl
       map_mul' := fun _ _ => rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : S.S →+* S.ambientSubring)
    ⟨fun a b h => by
      have h' := congrArg (fun z : S.ambientSubring => (z : Ω)) h
      exact Subtype.ext (Subtype.ext h'), fun f => by
      obtain ⟨y, hy, hyf⟩ := Subalgebra.mem_map.1 f.2
      exact ⟨⟨y, hy⟩, Subtype.ext hyf⟩⟩

theorem isRegularLocalRing_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) :
    IsRegularLocalRing S.ambientSubring := by
  obtain ⟨hreg, -, -, -, -, -, -⟩ := S.regm
  have := hreg
  exact IsRegularLocalRing.of_ringEquiv (localizationEquivAmbientSubring w S)

theorem valuation_le_one_and_mem_maximalIdeal_iff_lt_one {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) [IsLocalRing S.ambientSubring] :
    ∀ f : S.ambientSubring, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal S.ambientSubring ↔ w (f : Ω) < 1) := by
  obtain ⟨hreg, -, -, hle, hmax, -, -⟩ := S.regm
  have := hreg
  let e := localizationEquivAmbientSubring w S
  intro f
  obtain ⟨s, rfl⟩ := e.surjective f
  refine ⟨hle s, ?_⟩
  have h1 := hmax s
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1 ⊢
  rw [isUnit_map_iff e s]
  exact h1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricAmbientSubring

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricAmbientSubring

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricMonomialChange

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem valuation_coe_eq_one_of_ne_zero {κ₀ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d0 : RegularLocalChartData p w κ₀ τ) :
    ∀ c : κ₀, (c : Ω) ≠ 0 → w (c : Ω) = 1 := by
  have hle : ∀ c : κ₀, w (c : Ω) ≤ 1 := fun c => by
    obtain ⟨b, hb⟩ := d0.res.1 c
    have hb1 : w (b : Ω) ≤ 1 := by
      by_cases h0 : (b : Ω) = 0
      · rw [h0, map_zero]; exact zero_le_one
      · exact (d0.triv b h0).le
    have e : (c : Ω) = ((c : Ω) - b) + b := by ring
    rw [e]; exact le_trans (w.map_add _ _) (max_le hb.le hb1)
  intro c hc0
  have hm : w (c : Ω) * w ((c⁻¹ : κ₀) : Ω) = 1 := by
    rw [← map_mul, Subfield.coe_inv, mul_inv_cancel₀ hc0, map_one]
  exact Desingularization.LogResolution.LocalUniformizationCharts.CenterLocalization.eq_one_of_mul_eq_one_of_le_one (hle c) (hle c⁻¹) hm

theorem isRankOneFunctionFieldValuation_chartField {κ₀ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d0 : RegularLocalChartData p w κ₀ τ) :
    Desingularization.IsRankOneFunctionFieldValuation d0.κ'' (Desingularization.restrict w (chartField d0)) := by
  classical
  have : IsLocalRing d0.R := d0.reg.toIsLocalRing
  have : Algebra.EssFiniteType d0.κ'' d0.R := d0.eft
  obtain ⟨G₀, hG₀R, hG₀⟩ := ToricCenterSubalgebra.exists_finset_adjoin_center_eq_of_essFiniteType w d0.R d0.dom
  refine ⟨IntermediateField.essFiniteType_iff.2 ⟨G₀, ?_⟩, ?_, ?_⟩
  · apply le_antisymm
    · exact IntermediateField.adjoin_le_iff.2 fun g hg => IntermediateField.subset_adjoin _ _ (hG₀R g hg)
    · refine IntermediateField.adjoin_le_iff.2 fun r hr => ?_
      have hr' := hr
      rw [← hG₀] at hr'
      obtain ⟨g, hg, h, hh, -, rfl⟩ := hr'
      exact div_mem (IntermediateField.algebra_adjoin_le_adjoin _ _ hg)
        (IntermediateField.algebra_adjoin_le_adjoin _ _ hh)
  · intro c hc
    show w (c : Ω) = 1
    exact d0.triv c (fun h => hc (Subtype.ext h))
  · set i0 : Fin d0.r := ⟨0, d0.rpos⟩
    have hmem : (d0.x i0 : d0.R) ∈ IsLocalRing.maximalIdeal d0.R := by
      rw [← d0.rsp.1]
      exact Ideal.subset_span ⟨Fin.castAdd _ i0, Fin.append_left _ _ _⟩
    have hlt := ((d0.dom (d0.x i0)).2).1 hmem
    refine ⟨⟨((d0.x i0 : d0.R) : Ω), IntermediateField.subset_adjoin _ _ (d0.x i0).2⟩, ?_, ?_⟩
    · show w ((d0.x i0 : d0.R) : Ω) ≠ 0
      exact (Valuation.ne_zero_iff w).2 (d0.val.1 i0)
    · show w ((d0.x i0 : d0.R) : Ω) ≠ 1
      exact ne_of_lt hlt

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricAmbientSubring

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.BoundaryLocalization Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricPPowerSpan Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricMonomialChange Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricAmbientSubring

variable (p : ℕ) [Fact p.Prime]

def ToricChartCompletionFinitelyPSpannedOfFFinite : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω), ThickLocalUniformization.IsFFinite κ₀ p →
    ∀ (K : IntermediateField κ₀ Ω) (N : ℕ) (τ : Fin N → Ω) (d0 : RegularLocalChartData p w κ₀ τ),
      CoordsIsPBasisOfClosure p w K d0 → HasRankAndResidueCoords p w K d0 → (∀ f : d0.R, (f : Ω) ∈ closureSubfield w (K : Set Ω)) →
      ∀ (r' : ℕ) (x' : Fin r' → Ω) (A : Fin d0.r → Fin r' → ℕ) (B : Fin r' → Fin d0.r → ℤ),
        Desingularization.MultiplicativelyIndependentValues w x' → (∀ j, w (x' j) < 1) →
        (∀ i, ((d0.x i : d0.R) : Ω) = ∏ j, x' j ^ A i j) →
        (∀ j, x' j = ∏ i, ((d0.x i : d0.R) : Ω) ^ B j i) →
        ∀ (C : CoordinateChart p w d0.κ'' (chartField d0)) (e : Desingularization.rationalRank (Desingularization.restrict w (chartField d0)) = r'),
          (∀ j, C.boundary p w j = x' (Fin.cast e j)) → (∀ f : d0.R, (f : Ω) ∈ C.ambientSubring) →
          (∀ f ∈ C.ambientSubring, ∃ g ∈ Subring.closure ((d0.R : Set Ω) ∪ Set.range x'),
            ∃ h ∈ Subring.closure ((d0.R : Set Ω) ∪ Set.range x'), h ∈ C.ambientSubring ∧ h ≠ 0 ∧ h⁻¹ ∈ C.ambientSubring ∧ f = g / h) →
          ∃ (n : ℕ) (t : Fin n → Ω), (∀ i, t i ∈ C.ambientSubring) ∧ PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w C.ambientSubring) t

theorem pSpansWithin_adicCompletion_absoluteCoords {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (hcw : ThickLocalUniformization.IsCompleteValuation w)
    {κ₀ : Subfield Ω} (hFF : ThickLocalUniformization.IsFFinite κ₀ p) {N : ℕ} {τ : Fin N → Ω} (d0 : RegularLocalChartData p w κ₀ τ)
    (C : CoordinateChart p w d0.κ'' (chartField d0)) :
    PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w C.ambientSubring) (C.absoluteCoords p w) := by
  obtain ⟨eq⟩ := nonempty_ringEquiv_ground d0 (valuation_coe_eq_one_of_ne_zero w d0)
  have hκ'' : ThickLocalUniformization.IsFFinite d0.κ'' p := GroundFieldChange.isFFinite_of_ringEquiv eq hFF
  have hC := chartCoordsArePBasis p Ω w d0.κ'' (chartField d0) hκ'' (isRankOneFunctionFieldValuation_chartField w d0) C
  have : IsRegularLocalRing C.ambientSubring := isRegularLocalRing_ambientSubring w C
  exact pSpansWithin_adicCompletion_of_pSpansWithin w hcw C.ambientSubring (valuation_le_one_and_mem_maximalIdeal_iff_lt_one w C) _ (C.absoluteCoords p w) (fun j => AbsoluteCoordinates.absoluteCoords_mem_ambientSubring w C j)
    hC.1 hC.2

theorem toricChartCompletionFinitelyPSpannedOfFFinite : ToricChartCompletionFinitelyPSpannedOfFFinite.{u} p := by
  intro Ω _ _ _ w hcw κ₀ hFF K N τ d0 hSp hRk hF r' x' A B hVI hlt hA hB C e hbd hR hQ
  exact ⟨_, C.absoluteCoords p w, fun j => AbsoluteCoordinates.absoluteCoords_mem_ambientSubring w C j, pSpansWithin_adicCompletion_absoluteCoords p w hcw hFF d0 C⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.BoundaryLocalization Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricPPowerSpan Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricMonomialChange Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricAmbientSubring

variable (p : ℕ) [Fact p.Prime]

def BoundaryPowMulMemPSpanOfToricChartOfFFinite : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω), ThickLocalUniformization.IsFFinite κ₀ p →
    ∀ (K : IntermediateField κ₀ Ω) (N : ℕ) (τ : Fin N → Ω) (d0 : RegularLocalChartData p w κ₀ τ),
      CoordsIsPBasisOfClosure p w K d0 → HasRankAndResidueCoords p w K d0 → (∀ f : d0.R, (f : Ω) ∈ closureSubfield w (K : Set Ω)) →
      ∀ (r' : ℕ) (x' : Fin r' → Ω) (A : Fin d0.r → Fin r' → ℕ) (B : Fin r' → Fin d0.r → ℤ),
        Desingularization.MultiplicativelyIndependentValues w x' → (∀ j, w (x' j) < 1) →
        (∀ i, ((d0.x i : d0.R) : Ω) = ∏ j, x' j ^ A i j) →
        (∀ j, x' j = ∏ i, ((d0.x i : d0.R) : Ω) ^ B j i) →
        ∀ (C : CoordinateChart p w d0.κ'' (chartField d0)) (e : Desingularization.rationalRank (Desingularization.restrict w (chartField d0)) = r'),
          (∀ j, C.boundary p w j = x' (Fin.cast e j)) → (∀ f : d0.R, (f : Ω) ∈ C.ambientSubring) →
          (∀ f ∈ C.ambientSubring, ∃ g ∈ Subring.closure ((d0.R : Set Ω) ∪ Set.range x'),
            ∃ h ∈ Subring.closure ((d0.R : Set Ω) ∪ Set.range x'), h ∈ C.ambientSubring ∧ h ≠ 0 ∧ h⁻¹ ∈ C.ambientSubring ∧ f = g / h) →
          ∀ f ∈ adicCompletion w C.ambientSubring, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w C.ambientSubring) ∧
            (∏ i, C.boundary p w i) ^ K * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p

variable {p}

theorem boundaryPowMulMemPSpanOfFFinite_of_completionPSpanned (hY : ToricChartCompletionFinitelyPSpannedOfFFinite.{u} p) : BoundaryPowMulMemPSpanOfToricChartOfFFinite.{u} p := by
  intro Ω _ _ _ w hcw κ₀ hFF K N τ d0 hSp hRk hF r' x' A B hVI hlt hA hB C e hbd hR hQ
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨n, t, htS, hspan⟩ := hY Ω w hcw κ₀ hFF K N τ d0 hSp hRk hF r' x' A B hVI hlt hA hB C e hbd hR hQ
  have hwS : ∀ y : C.ambientSubring, w (y : Ω) ≤ 1 := fun y => valuation_le_one_of_mem_ambientSubring C y.2
  have hw0 : ∀ y : d0.R.toSubring, w (y : Ω) ≤ 1 := fun y => (d0.dom ⟨y, y.2⟩).1
  have hR0S : d0.R.toSubring ≤ C.ambientSubring := fun f hf => hR ⟨f, hf⟩
  set X : Fin d0.r → Ω := fun i => ((d0.x i : d0.R) : Ω) with hXdef
  have hXR : ∀ i, X i ∈ d0.R.toSubring := fun i => (d0.x i).2
  have hX0 : ∀ i, X i ≠ 0 := AdicCompletionMembership.regularLocalChartData_boundaryCoord_ne_zero d0
  set μ : Ω := ∏ i, X i with hμdef
  have hμR : μ ∈ d0.R.toSubring := d0.R.toSubring.prod_mem fun i _ => hXR i
  have hP := exists_pow_mul_mem_pPowerSpan w d0.R.toSubring hw0 τ μ (mem_adicCompletion_of_mem w _ hμR) d0.inv
  set s : Fin r' → ℕ := fun j => ∑ i, A i j with hsdef
  set a : ℕ := ∑ j, s j with hadef
  have hμx : μ = ∏ j, x' j ^ s j := by
    calc μ = ∏ i, ∏ j, x' j ^ A i j := Finset.prod_congr rfl fun i _ => hA i
      _ = ∏ j, ∏ i, x' j ^ A i j := Finset.prod_comm
      _ = ∏ j, x' j ^ s j := Finset.prod_congr rfl fun j _ => Finset.prod_pow_eq_pow_sum _ _ _
  have hbdS : ∀ i, C.boundary p w i ∈ C.ambientSubring := fun i => Subalgebra.mem_map.2 ⟨_, (C.x i).2, rfl⟩
  have hx'S : ∀ j, x' j ∈ C.ambientSubring := by
    intro j
    have := hbd (Fin.cast e.symm j)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at this
    rw [← this]; exact hbdS _
  have hμ' : ∏ i, C.boundary p w i = ∏ j, x' j :=
    Fintype.prod_equiv (finCongr e) _ _ (fun i => hbd i)
  set c : Ω := ∏ j, x' j ^ (a - s j) with hcdef
  have hc : c * μ = (∏ j, x' j) ^ a := by
    rw [hμx, hcdef, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, Nat.sub_add_cancel]
    exact Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hcS : c ∈ C.ambientSubring := C.ambientSubring.prod_mem fun j _ => C.ambientSubring.pow_mem (hx'S j) _
  have hSmem : ∀ f ∈ C.ambientSubring, ∃ m : ℕ, (∏ j, x' j) ^ (p * m) * f ∈ pPowerSpan p w C.ambientSubring τ := by
    intro f hf
    obtain ⟨g, hg, h, hh, hhS, hh0, hhi, rfl⟩ := hQ f hf
    have hu : g * h ^ (p - 1) ∈ Subring.closure ((d0.R.toSubring : Set Ω) ∪ Set.range x') :=
      Subring.mul_mem _ hg (Subring.pow_mem _ hh _)
    obtain ⟨Nn, hNn⟩ := exists_prod_pow_mul_mem_of_mem_closure d0.R.toSubring X hXR hX0 x' B hB _ hu
    have hv : (μ ^ Nn) ^ p * (g * h ^ (p - 1)) ∈ d0.R.toSubring := by
      have e1 : (μ ^ Nn) ^ p * (g * h ^ (p - 1)) = (μ ^ Nn) ^ (p - 1) * (μ ^ Nn * (g * h ^ (p - 1))) := by
        rw [← mul_assoc ((μ ^ Nn) ^ (p - 1)), ← pow_succ, Nat.sub_add_cancel hp.one_le]
      rw [e1]; exact d0.R.toSubring.mul_mem (d0.R.toSubring.pow_mem (d0.R.toSubring.pow_mem hμR _) _) hNn
    obtain ⟨m, hm⟩ := hP _ (mem_adicCompletion_of_mem w _ hv)
    have hmS := pPowerSpan_mono (JacobianPBasis.adicCompletion_mono hR0S) τ hm
    refine ⟨a * (m + Nn), ?_⟩
    have hh' : h⁻¹ ^ p * h ^ (p - 1) = h⁻¹ := by
      calc h⁻¹ ^ p * h ^ (p - 1) = (h⁻¹ ^ (p - 1) * h⁻¹) * h ^ (p - 1) := by
            rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
        _ = (h⁻¹ * h) ^ (p - 1) * h⁻¹ := by rw [mul_pow]; ring
        _ = h⁻¹ := by rw [inv_mul_cancel₀ hh0, one_pow, one_mul]
    have key : (∏ j, x' j) ^ (p * (a * (m + Nn))) * (g / h) =
        (c ^ (m + Nn) * h⁻¹) ^ p * (μ ^ (p * m) * ((μ ^ Nn) ^ p * (g * h ^ (p - 1)))) := by
      have hgh : g / h = g * (h⁻¹ ^ p * h ^ (p - 1)) := by rw [hh', div_eq_mul_inv]
      rw [hgh, show p * (a * (m + Nn)) = a * (p * (m + Nn)) by ring, pow_mul, ← hc]
      ring
    rw [key]
    exact frobenius_mul_mem_pPowerSpan C.ambientSubring hwS τ hmS
      (mem_adicCompletion_of_mem w _ (C.ambientSubring.mul_mem (C.ambientSubring.pow_mem hcS _) hhi))
  have hinvR := isPBasisAfterInvertingBoundary_of_pSpansWithin C.ambientSubring hwS (C.boundary p w) (fun i => mem_adicCompletion_of_mem w _ (hbdS i)) τ t hspan (by
    intro I
    rw [hμ']
    exact hSmem _ (by unfold PBasisAndFrobeniusFiniteness.pMonomial; exact C.ambientSubring.prod_mem fun i _ => C.ambientSubring.pow_mem (htS i) _))
  exact hinvR

theorem boundaryPowMulMemPSpanOfToricChartOfFFinite : BoundaryPowMulMemPSpanOfToricChartOfFFinite.{u} p := boundaryPowMulMemPSpanOfFFinite_of_completionPSpanned (toricChartCompletionFinitelyPSpannedOfFFinite p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartData Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricMonomialChange Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricCenterSubalgebra Desingularization.LogResolution.LocalMonomialization

variable (p : ℕ) [Fact p.Prime]

def ExistsToricChartSameCoordsOfEssFiniteFFinite : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K : IntermediateField κ₀ Ω), Algebra.EssFiniteType κ₀ K → ThickLocalUniformization.IsFFinite κ₀ p → ∀ (N : ℕ) (τ : Fin N → Ω) (d0 : RegularLocalChartData p w κ₀ τ),
      CoordsIsPBasisOfClosure p w K d0 → HasRankAndResidueCoords p w K d0 → (∀ f : d0.R, (f : Ω) ∈ closureSubfield w (K : Set Ω)) →
      ∀ (r' : ℕ) (x' : Fin r' → Ω) (A : Fin d0.r → Fin r' → ℕ) (B : Fin r' → Fin d0.r → ℤ),
        Desingularization.MultiplicativelyIndependentValues w x' → (∀ j, w (x' j) < 1) →
        (∀ i, ((d0.x i : d0.R) : Ω) = ∏ j, x' j ^ A i j) →
        (∀ j, x' j = ∏ i, ((d0.x i : d0.R) : Ω) ^ B j i) →
        ∃ (C : CoordinateChart p w d0.κ'' (chartField d0)) (e : Desingularization.rationalRank (Desingularization.restrict w (chartField d0)) = r')
          (_ : ∀ f ∈ adicCompletion w C.ambientSubring, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w C.ambientSubring) ∧
            (∏ i, C.boundary p w i) ^ K * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p)
          (hc : C.c = d0.c) (hs : C.s = d0.s),
          (∀ j, C.boundary p w j = x' (Fin.cast e j)) ∧
          (∀ k, (((C.y k : C.S) : chartField d0) : Ω) = ((d0.y (Fin.cast hc k) : d0.R) : Ω)) ∧
          (∀ k, (((C.W k : C.S) : chartField d0) : Ω) = ((d0.W (Fin.cast hs k) : d0.R) : Ω)) ∧
          (∀ f : d0.R, (f : Ω) ∈ C.ambientSubring) ∧
          ∀ f ∈ C.ambientSubring, ∃ g ∈ Subring.closure ((d0.R : Set Ω) ∪ Set.range x'),
            ∃ h ∈ Subring.closure ((d0.R : Set Ω) ∪ Set.range x'), h ∈ C.ambientSubring ∧ h ≠ 0 ∧ h⁻¹ ∈ C.ambientSubring ∧ f = g / h

def ExistsToricChartWithBoundaryOfEssFiniteFFinite : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K : IntermediateField κ₀ Ω), Algebra.EssFiniteType κ₀ K → ThickLocalUniformization.IsFFinite κ₀ p → ∀ (N : ℕ) (τ : Fin N → Ω) (d0 : RegularLocalChartData p w κ₀ τ),
      CoordsIsPBasisOfClosure p w K d0 → HasRankAndResidueCoords p w K d0 → (∀ f : d0.R, (f : Ω) ∈ closureSubfield w (K : Set Ω)) →
      ∀ (r' : ℕ) (x' : Fin r' → Ω) (A : Fin d0.r → Fin r' → ℕ) (B : Fin r' → Fin d0.r → ℤ),
        Desingularization.MultiplicativelyIndependentValues w x' → (∀ j, w (x' j) < 1) →
        (∀ i, ((d0.x i : d0.R) : Ω) = ∏ j, x' j ^ A i j) →
        (∀ j, x' j = ∏ i, ((d0.x i : d0.R) : Ω) ^ B j i) →
        ∃ (C : CoordinateChart p w d0.κ'' (chartField d0)) (e : Desingularization.rationalRank (Desingularization.restrict w (chartField d0)) = r')
          (_ : ∀ f ∈ adicCompletion w C.ambientSubring, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w C.ambientSubring) ∧
            (∏ i, C.boundary p w i) ^ K * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p),
          (∀ j, C.boundary p w j = x' (Fin.cast e j)) ∧
          (∀ f : d0.R, (f : Ω) ∈ C.ambientSubring) ∧
          PBasisAndFrobeniusFiniteness.PSpansWithin p (closureSubfield w (K : Set Ω) : Set Ω) (C.absoluteCoords p w) ∧
          PIndependentWithin p (closureSubfield w (K : Set Ω) : Set Ω) (C.absoluteCoords p w) ∧
          ∀ f ∈ C.ambientSubring, ∃ g ∈ Subring.closure ((d0.R : Set Ω) ∪ Set.range x'),
            ∃ h ∈ Subring.closure ((d0.R : Set Ω) ∪ Set.range x'), h ∈ C.ambientSubring ∧ h ≠ 0 ∧ h⁻¹ ∈ C.ambientSubring ∧ f = g / h

def ExistsToricChartOfEssFiniteTypeOfFFinite : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K : IntermediateField κ₀ Ω), Algebra.EssFiniteType κ₀ K → ThickLocalUniformization.IsFFinite κ₀ p → ∀ (N : ℕ) (τ : Fin N → Ω) (d0 : RegularLocalChartData p w κ₀ τ)
      (S : Finset (Fin d0.r → ℤ)), (∀ a ∈ S, w (∏ i, ((d0.x i : d0.R) : Ω) ^ a i) < 1) →
      CoordsIsPBasisOfClosure p w K d0 → HasRankAndResidueCoords p w K d0 → (∀ f : d0.R, (f : Ω) ∈ closureSubfield w (K : Set Ω)) →
      ∃ (C : CoordinateChart p w d0.κ'' (chartField d0))
        (_hinv : ∀ f ∈ adicCompletion w C.ambientSubring, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w C.ambientSubring) ∧
          (∏ i, C.boundary p w i) ^ K * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p),
        (∀ f : d0.R, (f : Ω) ∈ C.ambientSubring) ∧
        (∀ i, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) ((d0.x i : d0.R) : Ω)) ∧
        (∀ a ∈ S, ∃ u ∈ adicCompletion w C.ambientSubring, ∃ b : Fin (Desingularization.rationalRank (Desingularization.restrict w (chartField d0))) → ℕ, (∀ j, 1 ≤ b j) ∧
          ∏ i, ((d0.x i : d0.R) : Ω) ^ a i = u * ∏ j, C.boundary p w j ^ b j) ∧
        PBasisAndFrobeniusFiniteness.PSpansWithin p (closureSubfield w (K : Set Ω) : Set Ω) (C.absoluteCoords p w) ∧
        PIndependentWithin p (closureSubfield w (K : Set Ω) : Set Ω) (C.absoluteCoords p w) ∧
        ∀ f ∈ C.ambientSubring, ∃ a ∈ d0.R, ∃ m ∈ d0.R, IsMonomialInCompletion w C.ambientSubring (C.boundary p w) m ∧ f = a / m

variable {p}

theorem existsToricChartSameCoordsOfEssFiniteFFinite_of_residueTrdegLe (hRs : ResidueTrdegFractionFieldLeOfEssFiniteType.{u} p) (hI : BoundaryPowMulMemPSpanOfToricChartOfFFinite.{u} p) :
    ExistsToricChartSameCoordsOfEssFiniteFFinite.{u} p := by
  intro Ω _ _ _ w hcw κ₀ K hE hFF N τ d0 hSp hRk hF r' x' A B hVI hlt hA hB
  classical
  haveI : IsLocalRing d0.R := d0.reg.toIsLocalRing
  haveI : Algebra.EssFiniteType d0.κ'' d0.R := d0.eft
  obtain ⟨G₀, hG₀R, hG₀⟩ := exists_finset_adjoin_center_eq_of_essFiniteType w d0.R d0.dom
  set X : Fin d0.r → Ω := fun i => ((d0.x i : d0.R) : Ω) with hXdef
  have hXlt : ∀ i, w (X i) < 1 := fun i => valuation_boundaryCoord_lt_one d0 i
  have hrr : r' = d0.r := eq_of_matrix_mul_eq_one A B (sum_exponent_mul_eq_ite_of_multiplicativelyIndependentValues X x' A B w d0.val hA hB) (exponent_inverse_of_multiplicativelyIndependentValues X x' A B w hVI hA hB)
  have hrk : Desingularization.rationalRank (Desingularization.restrict w (chartField d0)) = d0.r := rationalRank_restrict_chartField w K d0 hRk hF
  have hI' := hI Ω w hcw κ₀ hFF K N τ d0 hSp hRk hF r' x' A B hVI hlt hA hB
  have he : Desingularization.rationalRank (Desingularization.restrict w (chartField d0)) = r' := hrk.trans hrr.symm
  subst he
  set Bx : Subalgebra d0.κ'' Ω := Algebra.adjoin d0.κ'' ((G₀ : Set Ω) ∪ Set.range x') with hBx
  set R2 := centerSubalgebra w Bx with hR2
  have h1B : ∀ f ∈ Bx, w f ≤ 1 := valuation_le_one_of_mem_adjoin w d0.κ'' d0.triv _ (by
    rintro s (hs | ⟨j, rfl⟩)
    · exact (d0.dom ⟨s, hG₀R s hs⟩).1
    · exact (hlt j).le)
  have h1 : ∀ f ∈ R2, w f ≤ 1 := by
    rintro _ ⟨g, hg, h, hh, hw, rfl⟩; rw [map_div₀, hw, div_one]; exact h1B g hg
  have h2 : ∀ f ∈ R2, w f = 1 → f⁻¹ ∈ R2 := fun f hf hw => inv_mem_centerSubalgebra (w := w) hf hw
  have hsubG : Algebra.adjoin d0.κ'' (G₀ : Set Ω) ≤ Bx := Algebra.adjoin_mono Set.subset_union_left
  have hR0 : ∀ f ∈ d0.R, f ∈ R2 := by
    intro f hf; rw [← hG₀] at hf
    obtain ⟨g, hg, h, hh, hw, rfl⟩ := hf; exact ⟨g, hsubG hg, h, hsubG hh, hw, rfl⟩
  have hx'R : ∀ j, x' j ∈ R2 := fun j => le_centerSubalgebra (w := w) _ (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))
  have hXl : ∀ f ∈ d0.R, f ∈ (chartField d0) := fun f hf => IntermediateField.subset_adjoin _ _ hf
  have hBl : Bx ≤ (chartField d0).toSubalgebra := by
    rw [hBx, Algebra.adjoin_le_iff]
    rintro f (hf | ⟨j, rfl⟩)
    · exact hXl f (hG₀R f hf)
    · show x' j ∈ (chartField d0)
      rw [hB j]; exact prod_mem fun i _ => zpow_mem (hXl _ (d0.x i).2) _
  have hR2l : ∀ f ∈ R2, f ∈ (chartField d0) := fun f hf => centerSubalgebra_le_toSubalgebra (w := w) hBl hf
  set Gz : Finset Ω := G₀ ∪ Finset.univ.image x' with hGz
  have hGzc : ((Gz : Set Ω)) = (G₀ : Set Ω) ∪ Set.range x' := by
    rw [hGz, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hBfg : Bx.FG := ⟨Gz, by rw [hGzc]⟩
  set R' : Subalgebra d0.κ'' (chartField d0) := R2.comap (chartField d0).val with hR'
  let e1 : R' ≃+* R2 :=
    { toFun := fun x => ⟨((x : (chartField d0)) : Ω), x.2⟩
      invFun := fun f => ⟨⟨f, hR2l _ f.2⟩, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let e2 : R' ≃ₐ[d0.κ''] R2 :=
    { toFun := fun x => ⟨((x : (chartField d0)) : Ω), x.2⟩
      invFun := fun f => ⟨⟨f, hR2l _ f.2⟩, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hEss2 : Algebra.EssFiniteType d0.κ'' R2 := Desingularization.LogResolution.LocalUniformizationCharts.CenterSubalgebraMonomials.essFiniteType_centerSubalgebra hBfg
  have hEss : Algebra.EssFiniteType d0.κ'' R' := (Algebra.EssFiniteType.iff_of_algEquiv e2).2 hEss2
  have hle' : ∀ f : R', Desingularization.restrict w (chartField d0) (f : (chartField d0)) ≤ 1 := fun f => h1 _ f.2
  have h2' : ∀ f ∈ R', Desingularization.restrict w (chartField d0) f = 1 → f⁻¹ ∈ R' := fun f hf hw => by
    show ((f⁻¹ : (chartField d0)) : Ω) ∈ R2
    rw [IntermediateField.coe_inv]; exact h2 _ hf hw
  haveI : IsLocalRing R' := Desingularization.LogResolution.LocalUniformizationCharts.LocalRingOfValuation.isLocalRing_of_valuation_le_one (w := Desingularization.restrict w (chartField d0)) R' (fun f hf => h1 _ hf) h2'
  have hmax' : ∀ f : R', f ∈ IsLocalRing.maximalIdeal R' ↔ Desingularization.restrict w (chartField d0) (f : (chartField d0)) < 1 :=
    Desingularization.LogResolution.LocalUniformizationCharts.LocalRingOfValuation.mem_maximalIdeal_iff_valuation_lt_one (w := Desingularization.restrict w (chartField d0)) R' (fun f hf => h1 _ hf) h2'
  haveI : Algebra.EssFiniteType d0.κ'' R' := hEss
  haveI : IsNoetherianRing R' := Algebra.EssFiniteType.isNoetherianRing d0.κ'' R'
  set B' : Subalgebra d0.κ'' (chartField d0) := Bx.comap (chartField d0).val with hB'
  have hB'fg : B'.FG := by
    refine ⟨Gz.subtype (· ∈ chartField d0), ?_⟩
    apply Subalgebra.map_injective (f := (chartField d0).val) Subtype.val_injective
    rw [AlgHom.map_adjoin]
    have h9 : ((chartField d0).val '' ((Gz.subtype (· ∈ chartField d0) : Finset (chartField d0)) : Set (chartField d0))) =
        (Gz : Set Ω) := by
      ext f; constructor
      · rintro ⟨g, hg, rfl⟩; exact (Finset.mem_subtype.1 hg)
      · intro hf
        refine ⟨⟨f, hBl (Algebra.subset_adjoin (by rw [← hGzc]; exact hf))⟩, Finset.mem_subtype.2 hf, rfl⟩
    rw [h9, hGzc]
    ext f; constructor
    · intro hf; exact ⟨⟨f, hBl hf⟩, hf, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact hg
  have hloc : ∀ f : chartField d0, f ∈ R' ↔ ∃ g ∈ B', ∃ h ∈ B', Desingularization.restrict w (chartField d0) h = 1 ∧ f = g / h := by
    intro f
    constructor
    · rintro ⟨g, hg, h, hh, h1, hf⟩
      refine ⟨⟨g, hBl hg⟩, hg, ⟨h, hBl hh⟩, hh, h1, Subtype.ext ?_⟩
      rw [IntermediateField.coe_div]; exact hf
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      exact ⟨g, hg, h, hh, h1, by show ((g / h : chartField d0) : Ω) = (g : Ω) / h; rw [IntermediateField.coe_div]⟩
  set genAlgebra : Subalgebra d0.κ'' (chartField d0) := (Algebra.adjoin d0.κ'' (G₀ : Set Ω)).comap (chartField d0).val with hA0
  have hA0fg : genAlgebra.FG := by
    refine ⟨G₀.subtype (· ∈ chartField d0), ?_⟩
    apply Subalgebra.map_injective (f := (chartField d0).val) Subtype.val_injective
    rw [AlgHom.map_adjoin]
    have h9 : ((chartField d0).val '' ((G₀.subtype (· ∈ chartField d0) : Finset (chartField d0)) : Set (chartField d0))) =
        (G₀ : Set Ω) := by
      ext f; constructor
      · rintro ⟨g, hg, rfl⟩; exact (Finset.mem_subtype.1 hg)
      · intro hf
        exact ⟨⟨f, hBl (hsubG (Algebra.subset_adjoin hf))⟩, Finset.mem_subtype.2 hf, rfl⟩
    rw [h9]
    ext f; constructor
    · intro hf; exact ⟨⟨f, hBl (hsubG hf)⟩, hf, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact hg
  have hA0iff : ∀ f : chartField d0, f ∈ centerSubalgebra (Desingularization.restrict w (chartField d0)) genAlgebra ↔ (f : Ω) ∈ centerSubalgebra w (Algebra.adjoin d0.κ'' (G₀ : Set Ω)) := by
    intro f; constructor
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      exact ⟨g, hg, h, hh, h1, by rw [IntermediateField.coe_div]⟩
    · rintro ⟨g, hg, h, hh, h1, hf⟩
      refine ⟨⟨g, hBl (hsubG hg)⟩, hg, ⟨h, hBl (hsubG hh)⟩, hh, h1, Subtype.ext ?_⟩
      rw [IntermediateField.coe_div]; exact hf
  let eA : centerSubalgebra (Desingularization.restrict w (chartField d0)) genAlgebra ≃+* centerSubalgebra w (Algebra.adjoin d0.κ'' (G₀ : Set Ω)) :=
    { toFun := fun x => ⟨((x : chartField d0) : Ω), (hA0iff _).1 x.2⟩
      invFun := fun y => ⟨⟨y, hXl _ (by rw [← hG₀]; exact y.2)⟩, (hA0iff _).2 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hRB : centerSubalgebra (Desingularization.restrict w (chartField d0)) B' = R' := by
    ext f; exact (hloc f).symm
  have hfracA : ∀ f : chartField d0, ∃ g ∈ genAlgebra, ∃ h ∈ genAlgebra, h ≠ 0 ∧ f = g / h := by
    intro f
    have hf0 : ((f : chartField d0) : Ω) ∈ (chartField d0).toSubfield := f.2
    have hcl0 : ∀ g : Ω, g ∈ (chartField d0).toSubfield →
        g ∈ Subfield.closure (Set.range (algebraMap d0.κ'' Ω) ∪ (d0.R : Set Ω)) := fun g hg => by
      rw [chartField, IntermediateField.adjoin_toSubfield] at hg; exact hg
    have hcl : Subfield.closure (Set.range (algebraMap d0.κ'' Ω) ∪ (d0.R : Set Ω)) ≤
        Subfield.closure (d0.R : Set Ω) := by
      apply Subfield.closure_mono
      rintro g (⟨a, rfl⟩ | hg)
      · exact d0.R.algebraMap_mem a
      · exact hg
    obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.1 (hcl (hcl0 _ hf0))
    have hcR : Subring.closure (d0.R : Set Ω) = d0.R.toSubring := Subring.closure_eq d0.R.toSubring
    rw [hcR] at ha hb
    by_cases hb0 : b = 0
    · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
      apply Subtype.ext
      rw [← hab, hb0]; simp
    · have ha' : a ∈ centerSubalgebra w (Algebra.adjoin d0.κ'' (G₀ : Set Ω)) := by rw [hG₀]; exact ha
      have hb' : b ∈ centerSubalgebra w (Algebra.adjoin d0.κ'' (G₀ : Set Ω)) := by rw [hG₀]; exact hb
      obtain ⟨g, hg, h, hh, hw, rfl⟩ := ha'
      obtain ⟨g', hg', h', hh', hw', rfl⟩ := hb'
      have hh0 : h ≠ 0 := by rintro rfl; simp at hw
      have hh0' : h' ≠ 0 := by rintro rfl; simp at hw'
      have hg0' : g' ≠ 0 := by rintro rfl; simp at hb0
      refine ⟨⟨g * h', hBl (hsubG (mul_mem hg hh'))⟩, mul_mem hg hh', ⟨h * g', hBl (hsubG (mul_mem hh hg'))⟩,
        mul_mem hh hg', fun e0 => mul_ne_zero hh0 hg0' (congrArg Subtype.val e0), Subtype.ext ?_⟩
      rw [IntermediateField.coe_div, ← hab]
      show (g / h) / (g' / h') = (g * h') / (h * g')
      field_simp
  have hsurjA : ∀ g ∈ B', ∃ g₀ ∈ genAlgebra, Desingularization.restrict w (chartField d0) (g - g₀) < 1 := by
    intro g hg
    obtain ⟨g₀, hg₀, c, hc, hgc⟩ := exists_add_sum_mul_of_mem_adjoin_union d0.κ'' (G₀ : Set Ω) x' hg
    refine ⟨⟨g₀, hBl (hsubG hg₀)⟩, hg₀, ?_⟩
    show w ((g : Ω) - g₀) < 1
    have hgc' : ((g : chartField d0) : Ω) = g₀ + ∑ j, x' j * c j := hgc
    rw [hgc', add_sub_cancel_left]
    exact valuation_sum_mul_lt_one w x' c hlt fun j => h1B _ (hc j)
  have hdimAB := ringKrullDim_centerSubalgebra_eq_of_valuation_sub_lt_one (Desingularization.restrict w (chartField d0)) genAlgebra B' (fun f hf => hsubG hf) (fun f hf => h1B _ hf)
    hA0fg hB'fg hfracA hsurjA
  have hdim' : ringKrullDim R' = ((Desingularization.rationalRank (Desingularization.restrict w (chartField d0)) + d0.c : ℕ) : WithBot ℕ∞) := by
    rw [← hRB, hdimAB, ringKrullDim_eq_of_ringEquiv eA, hG₀, d0.rsp.2, hrk]
    push_cast; rfl
  have hfr : IsFractionRing R' (chartField d0) := Desingularization.LogResolution.LocalUniformizationCharts.CenterSubalgebraMonomials.isFractionRing_of_forall_eq_div fun f => by
    have hf0 : ((f : (chartField d0)) : Ω) ∈ (chartField d0).toSubfield := f.2
    have hcl0 : ∀ g : Ω, g ∈ (chartField d0).toSubfield →
        g ∈ Subfield.closure (Set.range (algebraMap d0.κ'' Ω) ∪ (d0.R : Set Ω)) := fun g hg => by
      rw [chartField, IntermediateField.adjoin_toSubfield] at hg; exact hg
    have hf := hcl0 _ hf0
    have hcl : Subfield.closure (Set.range (algebraMap d0.κ'' Ω) ∪ (d0.R : Set Ω)) ≤ Subfield.closure (R2 : Set Ω) := by
      apply Subfield.closure_mono
      rintro g (⟨a, rfl⟩ | hg)
      · exact R2.algebraMap_mem a
      · exact hR0 g hg
    obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.1 (hcl hf)
    have hcR : Subring.closure (R2 : Set Ω) = R2.toSubring := Subring.closure_eq R2.toSubring
    rw [hcR] at ha hb
    by_cases hb0 : b = 0
    · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
      apply Subtype.ext
      rw [← hab, hb0]; simp
    · refine ⟨⟨a, hR2l a ha⟩, ha, ⟨b, hR2l b hb⟩, hb, fun h => hb0 (congrArg Subtype.val h), ?_⟩
      apply Subtype.ext
      rw [IntermediateField.coe_div]; exact hab.symm
  let toR' : ∀ f : Ω, f ∈ R2 → R' := fun f hf => ⟨⟨f, hR2l f hf⟩, hf⟩
  let xR : Fin (Desingularization.rationalRank (Desingularization.restrict w (chartField d0))) → R' := fun j => toR' (x' j) (hx'R j)
  let yS : Fin d0.c → R' := fun k => toR' _ (hR0 _ (d0.y k).2)
  have hyc : ∀ k, ((d0.y k : d0.R) : Ω) ∈ centerSubalgebra w (Algebra.adjoin d0.κ'' (G₀ : Set Ω)) := fun k => by
    rw [hG₀]; exact (d0.y k).2
  have hm0 : ∀ g ∈ centerSubalgebra w (Algebra.adjoin d0.κ'' (G₀ : Set Ω)), w g < 1 → ∃ a : Fin d0.r → Ω, ∃ b : Fin d0.c → Ω,
      (∀ i, a i ∈ centerSubalgebra w (Algebra.adjoin d0.κ'' (G₀ : Set Ω))) ∧
      (∀ k, b k ∈ centerSubalgebra w (Algebra.adjoin d0.κ'' (G₀ : Set Ω))) ∧
      g = ∑ i, X i * a i + ∑ k, ((d0.y k : d0.R) : Ω) * b k := by
    rw [hG₀]
    intro g hg hgw
    have hm : (⟨g, hg⟩ : d0.R) ∈ IsLocalRing.maximalIdeal d0.R := (d0.dom _).2.2 hgw
    rw [← d0.rsp.1] at hm
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
    refine ⟨fun i => ((c (Fin.castAdd d0.c i) : d0.R) : Ω), fun k => ((c (Fin.natAdd d0.r k) : d0.R) : Ω),
      fun i => (c _).2, fun k => (c _).2, ?_⟩
    have hc' := congrArg (fun z : d0.R => (z : Ω)) hc
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, smul_eq_mul] at hc'
    push_cast at hc'
    rw [← hc']
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  choose jX hjX using exists_pos_exponent_of_valuation_lt_one X x' A hA w hXlt
  let qX : Fin d0.r → Ω := fun i => x' (jX i) ^ (A i (jX i) - 1) * ∏ k ∈ Finset.univ.erase (jX i), x' k ^ A i k
  have hqX : ∀ i, qX i ∈ R2 := fun i => mul_mem (pow_mem (hx'R _) _) (prod_mem fun k _ => pow_mem (hx'R k) _)
  have hXq : ∀ i, X i = x' (jX i) * qX i := fun i => (hA i).trans (prod_pow_eq_mul_prod_pow_of_pos x' (A i) (jX i) (hjX i))
  have hspan' : Ideal.span (Set.range (Fin.append xR yS)) = IsLocalRing.maximalIdeal R' := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      refine (hmax' _).2 ?_
      refine Fin.addCases (fun i => ?_) (fun k => ?_) j
      · rw [Fin.append_left]; exact hlt i
      · rw [Fin.append_right]
        show w ((d0.y k : d0.R) : Ω) < 1
        exact (d0.dom (d0.y k)).2.1 (by
          rw [← d0.rsp.1]; exact Ideal.subset_span ⟨Fin.natAdd d0.r k, Fin.append_right _ _ _⟩)
    · intro f hf
      have hfw : w ((f : chartField d0) : Ω) < 1 := (hmax' f).1 hf
      obtain ⟨a, b, ha, hb, hab⟩ := exists_eq_sum_mul_coords_of_valuation_lt_one w d0.κ'' (G₀ : Set Ω) x' hlt h1B X (fun k => ((d0.y k : d0.R) : Ω))
        hyc hm0 jX qX hqX hXq f.2 hfw
      refine (Submodule.mem_span_range_iff_exists_fun _).2
        ⟨Fin.append (fun j => toR' (a j) (ha j)) (fun k => toR' (b k) (hb k)), ?_⟩
      apply Subtype.ext; apply Subtype.ext
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, smul_eq_mul]
      push_cast
      refine Eq.trans ?_ (hab.symm : _ = ((f : chartField d0) : Ω))
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hreg' : IsRegularLocalRing R' := by
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R' ?_
    rw [← hspan', hdim']
    have h3 : (Ideal.span (Set.range (Fin.append xR yS))).spanFinrank ≤ Desingularization.rationalRank (Desingularization.restrict w (chartField d0)) + d0.c := by
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
      rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact_mod_cast h3
  let φ : d0.R →+* R' :=
    { toFun := fun f => toR' (f : Ω) (hR0 _ f.2)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  haveI : IsLocalHom φ := ⟨fun a ha => by
    have hw : w ((a : d0.R) : Ω) = 1 :=
      (Desingularization.LogResolution.LocalUniformizationCharts.LocalRingOfValuation.isUnit_iff_valuation_eq_one (w := Desingularization.restrict w (chartField d0)) R' (fun f hf => h1 _ hf) h2' (φ a)).1 ha
    by_contra hn
    have h5 : a ∈ IsLocalRing.maximalIdeal d0.R := hn
    have h6 := (d0.dom a).2.1 h5
    rw [hw] at h6; exact lt_irrefl _ h6⟩
  have hs : ∀ f : R', ∃ g : d0.R, f - φ g ∈ IsLocalRing.maximalIdeal R' := by
    intro f
    have h7 := exists_mem_centerSubalgebra_valuation_sub_lt_one w d0.κ'' (G₀ : Set Ω) x' hlt h1B f.2
    rw [hG₀] at h7
    obtain ⟨g, hg, hgw⟩ := h7
    exact ⟨⟨g, hg⟩, (hmax' _).2 hgw⟩
  have hWr := isPBasis_residue_map_of_isLocalHom p φ hs d0.W d0.resP
  obtain ⟨W', hW'⟩ := hRk.2
  have hle := hRs Ω w hcw κ₀ K hE N τ d0 hSp hRk hF
  let Wc : Fin (Desingularization.residueTrdeg d0.κ'' (Desingularization.restrict w (chartField d0))) → R' := fun k => φ (W' (Fin.castLE hle k))
  have hWI : Desingularization.AlgebraicIndependentResidues d0.κ'' (Desingularization.restrict w (chartField d0)) (fun k => ((Wc k : R') : chartField d0)) := by
    refine (algebraicIndependentResidues_restrict_iff _).2 fun P hP => ?_
    have hP' : MvPolynomial.rename (Fin.castLE hle) P ≠ 0 := fun h0 =>
      hP ((MvPolynomial.rename_injective _ (Fin.castLE_injective hle)) (by rw [h0, map_zero]))
    have h8 := hW' _ hP'
    rw [MvPolynomial.aeval_rename] at h8
    exact h8
  have regm : Desingularization.IsRegularLocalModel (Desingularization.restrict w (chartField d0)) R' (Fin.append xR yS) :=
    ⟨hreg', hEss, hfr, hle', hmax', hspan', hdim'⟩
  have hchart : Desingularization.IsValuationChart (Desingularization.restrict w (chartField d0)) R' xR := ⟨⟨d0.c, yS, regm⟩, (multiplicativelyIndependentValues_restrict_iff _).2 hVI, Wc, hWI⟩
  let vR : R' → ℝ≥0 := fun f => Desingularization.restrict w (chartField d0) (f : chartField d0)
  have hcoe : ∀ (a : (Fin d0.s → Fin p) → R'),
      ((∑ I, (∏ k, (φ ∘ d0.W) k ^ (I k : ℕ)) * a I ^ p : R') : chartField d0) =
        ∑ I, (∏ k, (((φ ∘ d0.W) k : R') : chartField d0) ^ (I k : ℕ)) * ((a I : R') : chartField d0) ^ p := by
    intro a; push_cast; rfl
  let C : CoordinateChart p w d0.κ'' (chartField d0) :=
    { B := B', S := R', x := xR, c := d0.c, y := yS, s := d0.s, W := φ ∘ d0.W
      fg := hB'fg
      loc := hloc
      chart := hchart
      regm := regm
      resInd := fun a ha => by
        rw [← hcoe]; exact ResidueCoordPBasis.apply_sum_prod_mul_pow_eq_one_of_isPBasis p vR hle' hmax' (φ ∘ d0.W) hWr a ha
      resSpan := fun f => by
        obtain ⟨a, ha⟩ := ResidueCoordPBasis.exists_apply_sub_sum_prod_mul_pow_lt_one p vR hmax' (φ ∘ d0.W) hWr f
        exact ⟨a, by rw [← hcoe]; exact ha⟩ }
  have hCring : ∀ f : Ω, f ∈ C.ambientSubring ↔ f ∈ R2 := fun f => by
    show f ∈ R'.map (chartField d0).val ↔ _
    constructor
    · rintro ⟨g, hg, rfl⟩; exact hg
    · intro hf; exact ⟨⟨f, hR2l _ hf⟩, hf, rfl⟩
  have hbd : ∀ j, C.boundary p w j = x' (Fin.cast rfl j) := fun j => rfl
  have hRin : ∀ f : d0.R, (f : Ω) ∈ C.ambientSubring := fun f => (hCring _).2 (hR0 _ f.2)
  have hQ : ∀ f ∈ C.ambientSubring, ∃ g ∈ Subring.closure ((d0.R : Set Ω) ∪ Set.range x'),
      ∃ h ∈ Subring.closure ((d0.R : Set Ω) ∪ Set.range x'), h ∈ C.ambientSubring ∧ h ≠ 0 ∧ h⁻¹ ∈ C.ambientSubring ∧ f = g / h := by
    intro f hf
    obtain ⟨g, hg, h, hh, hw, rfl⟩ := (hCring f).1 hf
    have hBsub : ∀ z ∈ Bx, z ∈ Subring.closure ((d0.R : Set Ω) ∪ Set.range x') := fun z hz => by
      have h10 : Bx ≤ Algebra.adjoin d0.κ'' ((d0.R : Set Ω) ∪ Set.range x') :=
        Algebra.adjoin_mono (Set.union_subset_union_left _ (fun g hg => hG₀R g hg))
      have hz' : z ∈ (Algebra.adjoin d0.κ'' ((d0.R : Set Ω) ∪ Set.range x')).toSubring := h10 hz
      rw [Algebra.adjoin_eq_ring_closure] at hz'
      refine Subring.closure_mono ?_ hz'
      rintro _ (⟨c, rfl⟩ | hz)
      · exact Or.inl (d0.R.algebraMap_mem c)
      · exact hz
    have hh0 : h ≠ 0 := by rintro rfl; simp at hw
    exact ⟨g, hBsub g hg, h, hBsub h hh, (hCring h).2 (le_centerSubalgebra (w := w) _ hh), hh0,
      (hCring _).2 (inv_mem_centerSubalgebra (w := w) (le_centerSubalgebra (w := w) _ hh) hw), rfl⟩
  exact ⟨C, rfl, hI' C rfl hbd hRin hQ, rfl, rfl, hbd, fun k => rfl, fun k => rfl, hRin, hQ⟩

theorem existsToricChartWithBoundaryOfEssFiniteFFinite_of_sameCoords (hT : ExistsToricChartSameCoordsOfEssFiniteFFinite.{u} p) : ExistsToricChartWithBoundaryOfEssFiniteFFinite.{u} p := by
  intro Ω _ _ _ w hcw κ₀ K hE hFF N τ d0 hSp hRk hF r' x' A B hVI hlt hA hB
  obtain ⟨C, e, hinv, hc, hs, hbd, hy, hW, hR, hQ⟩ := hT Ω w hcw κ₀ K hE hFF N τ d0 hSp hRk hF r' x' A B hVI hlt hA hB
  have hr' : r' = d0.r := e.symm.trans (rationalRank_restrict_chartField w K d0 hRk hF)
  subst hr'
  have hBA := exponent_inverse_of_multiplicativelyIndependentValues _ x' A B w hVI hA hB
  have hXF : ∀ i, ((d0.x i : d0.R) : Ω) ∈ closureSubfield w (K : Set Ω) := fun i => hF (d0.x i)
  obtain ⟨hsp0, hpi0⟩ := hSp
  have hpb := pBasis_blockCoords_of_monomialChange_of_cast (closureSubfield w (K : Set Ω)) (fun i => ((d0.x i : d0.R) : Ω)) x'
    (fun i => ((d0.y i : d0.R) : Ω)) (fun i => ((d0.W i : d0.R) : Ω)) (C.boundary p w)
    (fun k => (((C.y k : C.S) : chartField d0) : Ω)) (fun k => (((C.W k : C.S) : chartField d0) : Ω)) e hc hs hbd hy hW
    A B hA hB hBA (AdicCompletionMembership.regularLocalChartData_boundaryCoord_ne_zero d0) hXF hsp0 hpi0
  exact ⟨C, e, hinv, hbd, hR, hpb.1, hpb.2, hQ⟩

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricMonomialChange in
theorem existsToricChartOfEssFiniteTypeOfFFinite_of_withBoundary (hT : ExistsToricChartWithBoundaryOfEssFiniteFFinite.{u} p) : ExistsToricChartOfEssFiniteTypeOfFFinite.{u} p := by
  intro Ω _ _ _ w hc κ₀ K hE hFF N τ d0 S hS hSp hRk hF
  classical
  set X : Fin d0.r → Ω := fun i => ((d0.x i : d0.R) : Ω) with hXdef
  have hX0 : ∀ i, X i ≠ 0 := AdicCompletionMembership.regularLocalChartData_boundaryCoord_ne_zero d0
  let S1 : Finset (Fin d0.r → ℤ) := S ∪ Finset.univ.image (fun i => Pi.single i 1)
  have hS1 : ∀ a ∈ S1, w (Desingularization.LogResolution.LocalMonomialization.laurentMonomial X a) < 1 := by
    intro a ha
    rcases Finset.mem_union.1 ha with h | h
    · exact hS a h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      rw [Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricMonomialChange.laurentMonomial_single X i]; exact valuation_boundaryCoord_lt_one d0 i
  obtain ⟨r', c, b, -, hVI, hlt, hz, hpos, -, hmon⟩ :=
    Desingularization.LogResolution.LocalUniformizationCharts.existsMonomialBasis_of_existsPositiveLatticeBasis (w := w) (Desingularization.LogResolution.LocalUniformizationCharts.existsPositiveLatticeBasis_of_perronPositiveBasis Desingularization.LogResolution.LocalUniformizationCharts.perronPositiveBasis) (Fin d0.r) X hX0 S1 hS1
  have hcE : IsEmpty (Fin c) := ⟨fun l => b.ne_zero (.inr l) (d0.val.2 _ (by
    have := hz l
    rw [Desingularization.LogResolution.LocalMonomialization.laurentMonomial, map_prod] at this
    simpa [map_zpow₀] using this))⟩
  set x' : Fin r' → Ω := fun j => Desingularization.LogResolution.LocalMonomialization.laurentMonomial X (b (.inl j)) with hx'def
  have hrel : ∀ a, Desingularization.LogResolution.LocalMonomialization.laurentMonomial X a = ∏ j, x' j ^ (b.repr a (.inl j)) := by
    intro a
    rw [hmon a]
    conv_lhs => unfold Desingularization.LogResolution.LocalMonomialization.laurentMonomial
    rw [Fintype.prod_sum_type, Finset.univ_eq_empty (α := Fin c), Finset.prod_empty, mul_one]
    rfl
  let A : Fin d0.r → Fin r' → ℕ := fun i j => (b.repr (Pi.single i 1) (.inl j)).toNat
  let B : Fin r' → Fin d0.r → ℤ := fun j i => b (.inl j) i
  have hA : ∀ i, X i = ∏ j, x' j ^ A i j := by
    intro i
    have hmem : (Pi.single i 1 : Fin d0.r → ℤ) ∈ S1 :=
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    rw [← Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricMonomialChange.laurentMonomial_single X i, hrel]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (le_of_lt (hpos _ hmem j))]
  have hB : ∀ j, x' j = ∏ i, X i ^ B j i := fun j => rfl
  have hlt' : ∀ j, w (x' j) < 1 := hlt
  obtain ⟨C, e, hinv, hbd, hR, hsp, hpi, hQ0⟩ :=
    hT Ω w hc κ₀ K hE hFF N τ d0 hSp hRk hF r' x' A B hVI hlt' hA hB
  have hbdprod : ∀ n : Fin r' → ℕ, ∏ j, x' j ^ n j = ∏ j', C.boundary p w j' ^ n (Fin.cast e j') := by
    intro n
    rw [show C.boundary p w = fun j' => x' (Fin.cast e j') from funext hbd]
    exact (Fin.prod_congr' (fun j => x' j ^ n j) e).symm
  have hat1 : (1 : Ω) ∈ adicCompletion w C.ambientSubring := AdicCompletionMembership.mem_adicCompletion_of_mem w C.ambientSubring C.ambientSubring.one_mem
  refine ⟨C, hinv, hR, fun i => ?_, fun a ha => ?_, hsp, hpi, fun f hf => ?_⟩
  · refine ⟨1, hat1, one_ne_zero, by rw [inv_one]; exact hat1, fun j' => (A i (Fin.cast e j') : ℤ), ?_⟩
    rw [one_mul]
    simp_rw [zpow_natCast]
    rw [← hbdprod (A i)]
    exact hA i
  · have hmem : a ∈ S1 := Finset.mem_union_left _ ha
    refine ⟨1, hat1, fun j' => (b.repr a (.inl (Fin.cast e j'))).toNat, fun j' => ?_, ?_⟩
    · have := hpos a hmem (Fin.cast e j'); dsimp only; omega
    · rw [one_mul, ← hbdprod (fun j => (b.repr a (.inl j)).toNat)]
      show Desingularization.LogResolution.LocalMonomialization.laurentMonomial X a = _
      rw [hrel]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (le_of_lt (hpos a hmem j))]
  · obtain ⟨g, hg, h, hh, hhC, hh0, hhi, rfl⟩ := hQ0 f hf
    have hXR : ∀ i, X i ∈ d0.R := fun i => (d0.x i).2
    obtain ⟨a1, ha1, M1, rfl⟩ := exists_eq_div_prod_pow_of_mem_closure d0.R X hXR hX0 x' B hB hg
    obtain ⟨a2, ha2, M2, hh2⟩ := exists_eq_div_prod_pow_of_mem_closure d0.R X hXR hX0 x' B hB hh
    have hP0 : ∀ M : Fin d0.r → ℕ, ∏ i, X i ^ M i ≠ 0 := fun M =>
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hX0 i)
    have hPR : ∀ M : Fin d0.r → ℕ, ∏ i, X i ^ M i ∈ d0.R := fun M => prod_mem fun i _ => pow_mem (hXR i) _
    have ha2' : a2 = h * ∏ i, X i ^ M2 i := by rw [hh2, div_mul_cancel₀ _ (hP0 M2)]
    refine ⟨a1 * ∏ i, X i ^ M2 i, mul_mem ha1 (hPR _), a2 * ∏ i, X i ^ M1 i, mul_mem ha2 (hPR _), ?_, ?_⟩
    · refine ⟨h, AdicCompletionMembership.mem_adicCompletion_of_mem w C.ambientSubring hhC, hh0, AdicCompletionMembership.mem_adicCompletion_of_mem w C.ambientSubring hhi,
        fun j' => ((∑ i, (M2 + M1) i * A i (Fin.cast e j') : ℕ) : ℤ), ?_⟩
      simp_rw [zpow_natCast]
      rw [← hbdprod (fun j => ∑ i, (M2 + M1) i * A i j), ← prod_pow_eq_prod_pow_sum_mul X x' A hA (M2 + M1), ha2', mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]
    · have h0 : a2 ≠ 0 := by rw [ha2']; exact mul_ne_zero hh0 (hP0 M2)
      rw [hh2]
      field_simp

theorem existsToricChartOfEssFiniteTypeOfFFinite : ExistsToricChartOfEssFiniteTypeOfFFinite.{u} p :=
  existsToricChartOfEssFiniteTypeOfFFinite_of_withBoundary (existsToricChartWithBoundaryOfEssFiniteFFinite_of_sameCoords (existsToricChartSameCoordsOfEssFiniteFFinite_of_residueTrdegLe (residueTrdegFractionFieldLe_of_residueIndepCardBddAbove residueIndepCardBddAboveOfEssFiniteType) boundaryPowMulMemPSpanOfToricChartOfFFinite))

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
