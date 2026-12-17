import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartMembership
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogCoordSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeBoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization.chartElement_mem_toricChart {c : ZariskiChart p F₀.π F₀.X} (E : Set K') (a : c.A) : chartElement (K' := K') c a ∈ toricChart c.A E :=
  algebraMap_mem_toricChart a.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization.chartBoundaryGenerator_eq_prod_chartElement_pow (c : ZariskiChart p F₀.π F₀.X) : chartBoundaryGenerator (K' := K') c = ∏ i, chartElement (K' := K') c (c.xA i) ^ c.C.α i := by
  simp [chartBoundaryGenerator, chartElement, map_prod, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization.var_mem_and_le_one_of_mem_tube (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {P : UntiltPoint V k K' t} (hP : P ∈ untiltTube (V := V) X'.F X'.F.X) (i : Fin l) :
    X'.v i ∈ P.R ∧ P.seminorm (X'.v i) ≤ 1 := by
  obtain ⟨R, hR, hc⟩ := hP.2.2.1
  obtain ⟨I, -, -, -, hopen⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hdom⟩ := hopen.1 hR
  obtain ⟨A, -, -, hR₁A⟩ := hR₁
  have h1 : X'.v i ∈ R₁ := (hB.spec_iff.1 hR₁A).2.1 (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  exact ⟨hc.1 (hdom.1 h1), (hc.2 _ (hdom.1 h1)).1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization.isUnitIn_var_of_mem_tube (hM : ModelProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {P : UntiltPoint V k K' t} {wP : LocalSeminorm k K'} (hwP : P.LiesOver wP)
    (hP : P ∈ untiltTube (V := V) X'.F X'.F.X) : ∀ j, IsUnitIn wP.R (X'.v j) := by
  have hzP : wP ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F X'.F.X := GaussPoint.mem_boundaryTube_of_mem_untiltTube hwP hP
  obtain ⟨-, w, -, hw0, hcond⟩ := (X'.tube wP).1 hzP.1
  have hinpos := hM.pos (hM.self F₀).1 (UntiltPointLift.isOpenSubspace_self F₀) F₀.idl (UntiltPointLift.isCosupportedIn_pullback_boundaryIdeal F₀) hw0
  intro j
  have hmem : X'.v j ∈ wP.R := by rw [hwP.1]; exact (var_mem_and_le_one_of_mem_tube hB hP j).1
  exact isUnitIn_of_toFun_ne_zero wP hmem (ne_of_gt (X'.vpos _ _ hinpos hcond j))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization.exists_toFun_laurentMonomial_eq_prod_pow (c : ZariskiChart p F₀.π F₀.X) (w : LocalSeminorm k K')
    (hx : ∀ i ∈ c.C.xs, IsUnitIn w.R (chartElement (K' := K') c (c.xA i))) (hv : ∀ j, IsUnitIn w.R (X'.v j)) {χ : K'}
    (hχ : IsLaurentMonomial c X'.v χ) :
    ∃ (a : Fin c.n → ℤ) (b : Fin l → ℤ), (∀ i, i ∉ c.C.xs → a i = 0) ∧ IsUnitIn w.R χ ∧
      w.v χ = (∏ i, w.v (chartElement (K' := K') c (c.xA i)) ^ a i) * ∏ j, w.v (X'.v j) ^ b j := by
  obtain ⟨a, b, ha0, rfl⟩ := hχ
  have h1 := toFun_prod_zpow_of_isUnitIn_of_ne_zero w Finset.univ (fun i => chartElement (K' := K') c (c.xA i)) a
    (fun i _ hai => hx i (by by_contra hi; exact hai (ha0 i hi)))
  have h2 := toFun_prod_zpow_of_isUnitIn w Finset.univ (fun i => X'.v i) b (fun i _ => hv i)
  refine ⟨a, b, ha0, ⟨mul_mem h1.1.1 h2.1.1, mul_ne_zero h1.1.2.1 h2.1.2.1, ?_⟩, ?_⟩
  · rw [mul_inv]; exact mul_mem h1.1.2.2 h2.1.2.2
  · change w.v ((∏ i, chartElement (K' := K') c (c.xA i) ^ a i) * ∏ j, X'.v j ^ b j) = _
    rw [w.mul _ h1.1.1 _ h2.1.1, h1.2, h2.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization.isUnitIn_and_toFun_prod_pow_eq (c : ZariskiChart p F₀.π F₀.X) (w : LocalSeminorm k K')
    (hx : ∀ i ∈ c.C.xs, IsUnitIn w.R (chartElement (K' := K') c (c.xA i))) (hv : ∀ j, IsUnitIn w.R (X'.v j))
    (a : Fin c.n → ℤ) (b : Fin l → ℤ) (ha0 : ∀ i, i ∉ c.C.xs → a i = 0) :
    IsUnitIn w.R ((∏ i, chartElement (K' := K') c (c.xA i) ^ a i) * ∏ j, X'.v j ^ b j) ∧
      w.v ((∏ i, chartElement (K' := K') c (c.xA i) ^ a i) * ∏ j, X'.v j ^ b j) =
        (∏ i, w.v (chartElement (K' := K') c (c.xA i)) ^ a i) * ∏ j, w.v (X'.v j) ^ b j := by
  have h1 := toFun_prod_zpow_of_isUnitIn_of_ne_zero w Finset.univ (fun i => chartElement (K' := K') c (c.xA i)) a
    (fun i _ hai => hx i (by by_contra hi; exact hai (ha0 i hi)))
  have h2 := toFun_prod_zpow_of_isUnitIn w Finset.univ (fun i => X'.v i) b (fun i _ => hv i)
  refine ⟨⟨mul_mem h1.1.1 h2.1.1, mul_ne_zero h1.1.2.1 h2.1.2.1, ?_⟩, ?_⟩
  · rw [mul_inv]; exact mul_mem h1.1.2.2 h2.1.2.2
  · rw [w.mul _ h1.1.1 _ h2.1.1, h1.2, h2.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization.toFun_eq_of_isMove_of_dist_lt_one (hCy : UntiltFieldIsValued V) {N : ℕ} {c : ZariskiChart p F₀.π F₀.X} {P Q : UntiltPoint V k K' t} {wP wQ : LocalSeminorm k K'}
    (hwP : P.LiesOver wP) (hwQ : Q.LiesOver wQ) {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O}
    (hlP : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) (hlQ : IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ')
    (hd : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < 1) (hQ : IsMove (some N) X' P Q false)
    (hxP : ∀ i ∈ c.C.xs, IsUnitIn wP.R (chartElement (K' := K') c (c.xA i))) (hvP : ∀ j, IsUnitIn wP.R (X'.v j)) :
    (∀ i ∈ c.C.xs, IsUnitIn wQ.R (chartElement (K' := K') c (c.xA i))) ∧ (∀ j, IsUnitIn wQ.R (X'.v j)) ∧
      ∀ χ, IsLaurentMonomial c X'.v χ → IsUnitIn wQ.R χ ∧ wQ.v χ = wP.v χ := by
  obtain ⟨-, -, -, htilt⟩ := hQ
  have hxQv : ∀ i ∈ c.C.xs, wQ.v (chartElement (K' := K') c (c.xA i)) = wP.v (chartElement (K' := K') c (c.xA i)) := by
    intro i hi
    rw [hwQ.2, hwP.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm.seminorm_logCoord_eq_of_chartDistance_lt_one hCy hlP hlQ hd hi
  have hxQ : ∀ i ∈ c.C.xs, IsUnitIn wQ.R (chartElement (K' := K') c (c.xA i)) := by
    intro i hi
    have hmem : chartElement (K' := K') c (c.xA i) ∈ wQ.R := by
      rw [hwQ.1]; exact (hlQ.1 _ (c.xA i).2).1
    refine isUnitIn_of_toFun_ne_zero wQ hmem ?_
    rw [hxQv i hi]; exact fun h => (wP.supp _ (hxP i hi).1).1 h (hxP i hi)
  have hvQv : ∀ i, wQ.v (X'.v i) = wP.v (X'.v i) := by
    intro i
    obtain ⟨vb, cc, htP, htQ, hcc⟩ := htilt i
    rw [if_neg Bool.false_ne_true] at hcc
    rw [hwQ.2, hwP.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm.seminorm_eq_v_of_isTiltAt hCy htP, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm.seminorm_eq_v_of_isTiltAt hCy htQ, map_mul, hcc, mul_one]
  have hvQ : ∀ i, IsUnitIn wQ.R (X'.v i) := by
    intro i
    obtain ⟨vb, cc, -, htQ, -⟩ := htilt i
    have hmem : X'.v i ∈ wQ.R := by rw [hwQ.1]; exact htQ.1
    refine isUnitIn_of_toFun_ne_zero wQ hmem ?_
    rw [hvQv i]; exact fun h => (wP.supp _ (hvP i).1).1 h (hvP i)
  refine ⟨hxQ, hvQ, ?_⟩
  rintro χ ⟨a, b, ha0, rfl⟩
  obtain ⟨hQU, hQv⟩ := isUnitIn_and_toFun_prod_pow_eq c wQ hxQ hvQ a b ha0
  obtain ⟨-, hPv⟩ := isUnitIn_and_toFun_prod_pow_eq c wP hxP hvP a b ha0
  refine ⟨hQU, ?_⟩
  change wQ.v ((∏ i, chartElement (K' := K') c (c.xA i) ^ a i) * ∏ j, X'.v j ^ b j) = wP.v ((∏ i, chartElement (K' := K') c (c.xA i) ^ a i) * ∏ j, X'.v j ^ b j)
  rw [hQv, hPv]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ c.C.xs
    · rw [hxQv i hi]
    · rw [ha0 i hi, zpow_zero, zpow_zero]
  · exact Finset.prod_congr rfl fun i _ => by rw [hvQv i]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization.exists_center_mem_spec_toricChart_of_isMove (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) {c : ZariskiChart p F₀.π F₀.X} {E : Finset K'}
    (hE : ∀ χ ∈ E, IsLaurentMonomial c X'.v χ) {Q : UntiltPoint V k K' t} {wP wQ : LocalSeminorm k K'} (hwQ : Q.LiesOver wQ)
    {R' : Subalgebra k K'} (hR'A : R' ∈ spec (toricChart c.A (E : Set K'))) (hcP : wP.IsCentredAt R')
    (hQX : Q.R ∈ X'.F.X) {j' : c.S →+* WittVector p O} {τ' : Fin c.n → O}
    (hlQ : IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ')
    (hconst : ∀ χ, IsLaurentMonomial c X'.v χ → IsUnitIn wQ.R χ ∧ wQ.v χ = wP.v χ) :
    ∃ R ∈ spec (toricChart c.A (E : Set K')), wQ.IsCentredAt R := by
  have hAR' : toricChart c.A (E : Set K') ≤ R' := (hB.spec_iff.1 hR'A).2.1
  have hE1 : ∀ χ ∈ E, χ ∈ wQ.R ∧ wQ.v χ ≤ 1 := by
    intro χ hχE
    obtain ⟨hU, hv⟩ := hconst χ (hE χ hχE)
    refine ⟨hU.1, ?_⟩
    rw [hv]; exact (hcP.2 χ (hAR' (mem_toricChart_of_mem (Finset.mem_coe.2 hχE)))).1
  have hD : Algebra.adjoin k (((mapToExtensionField (K' := K') c.A : Subalgebra k K') : Set K') ∪ (E : Set K')) ≤
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties.integers wQ := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨a, ha, rfl⟩ | hx)
    · have h := hlQ.1 a ha
      refine ⟨by rw [hwQ.1]; exact h.1, ?_⟩
      rw [hwQ.2]; exact h.2
    · exact hE1 x (Finset.mem_coe.1 hx)
  have hN : ∀ x : K', IsIntegral wQ.R x → x ∈ wQ.R := by
    rw [hwQ.1]; exact mem_of_isIntegral_of_isNormalVariety hB X'.F.var hQX
  have hle : toricChart c.A (E : Set K') ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties.integers wQ := ToricExtensionTube.normalization_le_integers hB wQ hN hD
  exact hPt.cen_ex (A := toricChart c.A (E : Set K')) (fun x hx => (hle hx).1) (fun x hx => (hle hx).2)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
