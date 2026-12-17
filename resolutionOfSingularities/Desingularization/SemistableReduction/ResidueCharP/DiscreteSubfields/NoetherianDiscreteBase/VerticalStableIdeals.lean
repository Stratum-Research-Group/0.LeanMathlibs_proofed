import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.LogCoordTaylorData

open scoped BigOperators NNReal
open MvPowerSeries IsLocalRing

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

namespace LogCoordTaylorData
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (Q : LogCoordTaylorData k K vk)

theorem coe_monomial (hM : MonomialsInSubalgebra.{u}) {p : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) : ((Q.monomial p : Q.R) : K) = Q.fieldMonomial p := by
  have h : Q.IsExponent p ∧ Q.fieldMonomial p ∈ Q.R := ⟨hp, (hM k K vk Q).1 p hp⟩
  simp only [monomial, dif_pos h]

theorem fieldMonomial_ne_zero (p : ℤ × (Q.TaylorIndex → ℤ)) : Q.fieldMonomial p ≠ 0 := by
  refine mul_ne_zero ?_ (Units.ne_zero _)
  rw [map_ne_zero]
  exact zpow_ne_zero _ (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk))

theorem isExponent_yExponentPair (N : Q.TaylorIndex →₀ ℕ) : Q.IsExponent (yExponentPair Q.isYDirection N) := by
  refine ⟨?_, fun j => ?_, fun j => ?_⟩
  · have : (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ (yExponentPair Q.isYDirection N).1, fun i => (yExponentPair Q.isYDirection N).2 (Sum.inl i)) = ((1 : k), (0 : Fin Q.L.r → ℤ)) := by
      refine Prod.ext ?_ ?_
      · simp [yExponentPair]
      · funext i; simp [yExponentPair, yExponent, isYDirection]
    rw [this]
    intro s
    simp
  · simp [yExponentPair, yExponent, isYDirection]
  · simp [yExponentPair, yExponent, isYDirection]

theorem fieldMonomial_eq_monomialTerm_of_y_eq_zero {p : ℤ × (Q.TaylorIndex → ℤ)} (hp : Q.IsExponent p) (hy : ∀ i, Q.isYDirection i = true → p.2 i = 0) :
    Q.fieldMonomial p = monomialTerm Q.L.e (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ p.1, fun i => p.2 (Sum.inl i)) := by
  rw [fieldMonomial, monomialTerm, laurentMonomial, Fintype.prod_sum_type, Fintype.prod_sum_type]
  have h1 : ∀ j, p.2 (Sum.inr (Sum.inl j)) = 0 := fun j => hy _ rfl
  have h2 : ∀ j, p.2 (Sum.inr (Sum.inr j)) = 0 := hp.2.2
  simp only [coordUnit, Sum.elim_inl, Sum.elim_inr, h1, h2, zpow_zero, Finset.prod_const_one, mul_one]

end LogCoordTaylorData

noncomputable def LogCoordTaylorData.toMonomialHasseSystem {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [Field K] [Algebra k K]
    (Q : LogCoordTaylorData k K vk) [IsLocalRing Q.R] (hM : MonomialsInSubalgebra.{u}) (hDl : LogHasseMonomialFormula.{u}) (hSp : MaximalIdealSpanByMonomials.{u}) (hG : ExponentMonoidFG.{u})
    (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hD : IsDiscreteBase vk) (hm : Q.L.m ≠ 0) : MonomialHasseSystem Q.R Q.TaylorIndex where
  D := Q.hasse
  D_zero := Q.hasse_zero
  leib := Q.hasse_mul
  isY := Q.isYDirection
  isW := Q.isWDirection
  Valid := Q.IsExponent
  mon := Q.monomial
  valid_add p q hp hq := (hM k K vk Q).2.2.2.1 p q hp hq
  mon_add p q hp hq := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, Q.coe_monomial hM ((hM k K vk Q).2.2.2.1 p q hp hq), Q.coe_monomial hM hp, Q.coe_monomial hM hq]
    exact (hM k K vk Q).2.1 p q
  valid_zero := (hM k K vk Q).2.2.2.2.1
  mon_zero := by
    apply Subtype.ext
    rw [Q.coe_monomial hM (hM k K vk Q).2.2.2.2.1, (hM k K vk Q).2.2.1]
    rfl
  valid_single i hi := (hM k K vk Q).2.2.2.2.2.1 i hi
  valid_w := (hM k K vk Q).2.2.2.2.2.2 hm
  delta p N hp := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, Q.coe_monomial hM (Q.isExponent_yExponentPair N), Q.coe_monomial hM hp]
    rw [LogCoordTaylorData.hasse_coe, Q.coe_monomial hM hp]
    exact (hDl k K vk Q).1 p hp N
  coeff_eq_zero_of_exists_isW p N hp hN := (hDl k K vk Q).2.1 p hp N hN
  ylead := Q.yPart
  ylead_spec p hp := by
    obtain ⟨hB1, hv, hy, hsum⟩ := (hDl k K vk Q).2.2 p hp
    refine ⟨hv, hy, ?_, hsum⟩
    have hd := (hDl k K vk Q).1 p hp (Q.yPart p)
    rw [hB1, OneMemClass.coe_one, one_mul] at hd
    apply Subtype.ext
    rw [Q.coe_monomial hM hv]
    apply mul_left_cancel₀ (Q.fieldMonomial_ne_zero (yExponentPair Q.isYDirection (Q.yPart p)))
    rw [show ((Q.hasse (Q.yPart p) (Q.monomial p) : Q.R) : K) = coeff (Q.yPart p) (Q.τ (Q.fieldMonomial p)) by
      rw [hasse_coe, Q.coe_monomial hM hp], hd]
    conv_lhs => rw [hsum]
    exact (hM k K vk Q).2.1 _ _
  m_span := hSp k K vk Q hB hD hm
  gens := hG k K vk Q hD hm

theorem stableIdealIsMonomialVertical_of_stableIdealSpannedByMonomials (hM : MonomialsInSubalgebra.{u}) (hDl : LogHasseMonomialFormula.{u}) (hSp : MaximalIdealSpanByMonomials.{u}) (hG : ExponentMonoidFG.{u}) (hAx : ExistsApproxConstantLift.{u})
    (hMain : StableIdealSpannedByMonomials.{u}) {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hD : IsDiscreteBase vk) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) : StableIdealIsMonomialVertical vk := by
  intro K _ _ R πR hR C hm τ I ⟨h0, hTay, hIdealSubset, hspan, hIst⟩
  have hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.logChartNearGoodPoint_of_chartEtaleOverLogCoordinates k hB (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.dimensionFormulaFiniteType_of_perfectBaseField (vk := vk) k)
    (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.chartEtaleOverLogCoordinates_of_isIntegrallyClosed k hB (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.etaleOfFormallyUnramifiedInjective vk) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebraIsIntegrallyClosed_of_perfectBaseField k) Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated)
    Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated
  have hCT : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartTaylorExistsUnique vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.logChartTaylorExistsUnique_of_specLocalizationProperties k hB
  obtain ⟨hex, huniq⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.taylorMapExistsUnique_of_logChartTaylorExistsUnique k hB hGC hCT K (fun _ => πR) R hR C
  obtain ⟨τ1, h01, hT1, hkeep⟩ := hex 1
  have hτ : τ = τ1 := huniq τ τ1 h0 h01 (fun i => by rw [hTay.1, hT1.1]) (fun i => by rw [hTay.2.1, hT1.2.1])
    (fun i => by rw [hTay.2.2, hT1.2.2])
  have hK : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by rw [hτ]; exact hkeep R.one_mem
  have hy : ∀ j, C.y j ≠ 0 := fun j => by
    have := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.logCoordIsSeparatingTranscendenceBasis_of_perfect k hB hGC K (fun _ => πR) R hR C).1.ne_zero (Sum.inr (Sum.inl j))
    simpa using this
  let Q : LogCoordTaylorData k K vk := ⟨R, πR, C, τ, h0, hTay, hK, hy, fun x => hB.isU_iff x⟩
  have hpt := hB.pt hR
  haveI hloc : IsLocalRing R := hB.loc_iff.1 hpt.1
  haveI hnoe : IsNoetherianRing R := hD.isNoetherianRing_of_isPoint R hR
  haveI : IsLocalRing Q.R := hloc
  haveI : IsNoetherianRing Q.R := hnoe
  let S := Q.toMonomialHasseSystem hM hDl hSp hG hB hD hm
  have hA : S.HasApproxConstantLifts := hAx k K vk Q (fun n N x hx => S.hasse_mem_maximalIdeal_pow_sub_yDegree n N x hx)
  let J : Ideal R := (Submodule.span R I).comap (Algebra.linearMap R K)
  have hJ : ∀ x : R, x ∈ J ↔ (x : K) ∈ I := by
    intro x
    show (x : K) ∈ (Submodule.span R I : Set K) ↔ _
    rw [show ((Submodule.span R I : Submodule R K) : Set K) = I from hspan]
  have hstab : ∀ N, ∀ f ∈ J, S.D N f ∈ J := by
    intro N f hf
    rw [hJ] at hf ⊢
    exact hIst f hf N
  have hmain := hMain R Q.TaylorIndex S hA J hstab
  apply Set.Subset.antisymm
  · intro f hf
    have hfJ : (⟨f, hIdealSubset hf⟩ : R) ∈ J := (hJ _).2 hf
    rw [hmain] at hfJ
    have key : ∀ x ∈ Ideal.span {x | ∃ p, S.Valid p ∧ (∀ i, S.isY i = true → p.2 i = 0) ∧ S.mon p ∈ J ∧ x = S.mon p},
        (x : K) ∈ Submodule.span R (I ∩ {m | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ m = monomialTerm C.e q}) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p, hp, hpy, hpJ, rfl⟩ := hx
        refine Submodule.subset_span ⟨(hJ _).1 hpJ, (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ p.1, fun i => p.2 (Sum.inl i)), hp.1,
          zpow_ne_zero _ (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)), ?_⟩
        show ((Q.monomial p : R) : K) = _
        rw [Q.coe_monomial hM hp, Q.fieldMonomial_eq_monomialTerm_of_y_eq_zero hp hpy]
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r x _ hx => exact Submodule.smul_mem _ r hx
    exact key _ hfJ
  · intro f hf
    have : f ∈ (Submodule.span R I : Set K) :=
      Submodule.span_mono Set.inter_subset_left hf
    rwa [show ((Submodule.span R I : Submodule R K) : Set K) = I from hspan] at this

end Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
