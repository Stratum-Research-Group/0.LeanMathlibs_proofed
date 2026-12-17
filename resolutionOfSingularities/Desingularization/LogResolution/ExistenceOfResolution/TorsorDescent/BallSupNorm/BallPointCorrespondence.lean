import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallPointCorrespondenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.OpenMoveValuation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BallSupNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BallSupNormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LocalizationAwayNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltNormChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.BallPointCorrespondence
open scoped BigOperators NNReal
section

universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.seminorm_eq_untiltNorm_of_eval_eq (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {x : K'} (hx : x ∈ Q.R) {y : WittVector p O}
    (hη : Q.η ⟨x, hx⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk _ y)) {ξ' : WittVector p O}
    (hs : Ideal.span {ξ'} = Ideal.span {Q.ξ}) : Q.seminorm x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' y := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos hx, hη, (hCy Q.ξ Q.dist).2.2.2.2.2.1, (hCy Q.ξ Q.dist).1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq V hs.symm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.isCenterOf_of_correspondsToBallPoint (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {n : ℕ} {π₀ : O} (hπ : V.v π₀ < 1)
    {h : MvPowerSeries (Fin n) (WittVector p O)} {R₁ : Subalgebra k K'}
    {ι : R₁ →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h})} {P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}
    {ε : Fin n → O} {ψ₀ ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V 0 ψ₀) (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint R₁ ι P ψ₀) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint R₁ ι Q ψ)
    (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R₁) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q R₁ := by
  refine ⟨hQ.2.1, fun f hf => ?_⟩
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (ι ⟨f, hf⟩)
  have eQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.seminorm_eq_untiltNorm_of_eval_eq hCy (hQ.2.1 hf) (hQ.2.2 ⟨f, hf⟩ g hg (hQ.2.1 hf)) hQ.1
  have eP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.seminorm_eq_untiltNorm_of_eval_eq hCy (hP.2.1 hf) (hP.2.2 ⟨f, hf⟩ g hg (hP.2.1 hf)) hP.1
  have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OpenUnitBallEvaluation.isDistinguished_map_distinguishedPowerSeries V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) ψ π₀ h hπ
  refine ⟨?_, ?_⟩
  · rw [eQ]; exact_mod_cast (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd).2.2.2.2.2.1 _
  · rw [← (hc.2 f hf).2, eQ, eP]
    exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.untiltNorm_apply_lt_one_iff V hπ hψ hψ₀ g
end

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.SubalgebraCorrespondsToBallPoint {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (A : Subalgebra k K')
    (G : K' → MvPowerSeries (Fin n) (WittVector p O)) (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K')
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) : Prop :=
  Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)} = Ideal.span {Q.ξ} ∧ A ≤ Q.R ∧
  ∀ x, x ∈ A → ∀ (hQ : x ∈ Q.R), Q.η ⟨x, hQ⟩ =
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk _ (ψ (G x)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.algebraMap_untiltRing_mk_eq_zero_of_mem_span {Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {ξ' : WittVector p O} (hs : Ideal.span {ξ'} = Ideal.span {Q.ξ})
    {y : WittVector p O} (hy : y ∈ Ideal.span {ξ'}) :
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V Q.ξ) (Ideal.Quotient.mk _ y) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (hs ▸ hy), map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.subalgebraCorrespondsToBallPoint_of_mul_pow_mem (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {n : ℕ} {π₀ : O} {h : MvPowerSeries (Fin n) (WittVector p O)} {R₁ A : Subalgebra k K'}
    {ι : R₁ →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h})}
    {G : K' → MvPowerSeries (Fin n) (WittVector p O)} {j : K'} (hj : j ∈ R₁)
    (hA : ∀ x ∈ A, ∃ m : ℕ, x * j ^ m ∈ R₁)
    (hG : ∀ x ∈ A, ∀ (m : ℕ) (r : R₁), x * j ^ m = r →
      Ideal.Quotient.mk _ (G x) * ι ⟨j, hj⟩ ^ m = ι r)
    {Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint R₁ ι Q ψ) (hjQ : Q.η ⟨j, hQ.2.1 hj⟩ ≠ 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.SubalgebraCorrespondsToBallPoint π₀ h A G Q ψ := by
  have hjU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Q.R j := by
    by_contra hn; exact hjQ ((Q.ker ⟨j, hQ.2.1 hj⟩).2 hn)
  have hmemQ : ∀ x ∈ A, x ∈ Q.R := by
    intro x hx
    obtain ⟨m, hm⟩ := hA x hx
    have e : x = (x * j ^ m) * (j⁻¹) ^ m := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hjU.2.1, one_pow, mul_one]
    rw [e]; exact mul_mem (hQ.2.1 hm) (pow_mem hjU.2.2 _)
  refine ⟨hQ.1, fun x hx => hmemQ x hx, fun x hx _ => ?_⟩
  rename_i hxQ
  obtain ⟨m, hm⟩ := hA x hx
  obtain ⟨gj, hgj⟩ := Ideal.Quotient.mk_surjective (ι ⟨j, hj⟩)
  obtain ⟨gr, hgr⟩ := Ideal.Quotient.mk_surjective (ι ⟨x * j ^ m, hm⟩)
  have h1 := hG x hx m ⟨x * j ^ m, hm⟩ rfl
  rw [← hgj, ← hgr, ← map_pow, ← map_mul, Ideal.Quotient.eq] at h1
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 h1
  have h2 : ψ (G x) * ψ gj ^ m - ψ gr ∈ Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)} :=
    Ideal.mem_span_singleton.2 ⟨ψ t, by rw [← map_pow, ← map_mul, ← map_sub, ht, map_mul]⟩
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.algebraMap_untiltRing_mk_eq_zero_of_mem_span (V := V) (Q := Q) hQ.1 h2
  rw [map_sub, map_mul, map_pow, map_sub, map_mul, map_pow, ← hQ.2.2 ⟨j, hj⟩ gj hgj (hQ.2.1 hj),
    ← hQ.2.2 ⟨x * j ^ m, hm⟩ gr hgr (hQ.2.1 hm), sub_eq_zero] at h3
  have h4 : Q.η ⟨x, hxQ⟩ * Q.η ⟨j, hQ.2.1 hj⟩ ^ m = Q.η ⟨x * j ^ m, hQ.2.1 hm⟩ := by
    rw [← map_pow, ← map_mul]; rfl
  rw [← h4] at h3
  haveI : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V Q.ξ) := (hCy Q.ξ Q.dist).2.1
  exact (mul_right_cancel₀ (pow_ne_zero m hjQ) h3).symm
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.eval_ne_zero_of_seminorm_pos (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {x : K'} (hx : x ∈ Q.R) (hv : 0 < Q.seminorm x) :
    Q.η ⟨x, hx⟩ ≠ 0 := by
  intro h0
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm at hv
  rw [dif_pos hx, h0, ((hCy Q.ξ Q.dist).2.2.2.2.1 0).2 rfl] at hv
  exact lt_irrefl _ hv

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.exists_chart_subalgebraCorrespondsToBallPoints (hMB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMovesEqUnitBallPoints k) (hNP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsPosNormOfCenter k) (hloc : ∃ M : Submonoid ℤ, IsLocalization M k)
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N? : Option ℕ} {l : ℕ} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K')
    (hp : F₀.p = p) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀ N?) {J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K'} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {R : Subalgebra k K'}
    (hJ : X'.F.IsAdmissibleIdeal X'.F.X J) (hPt : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F X'.F.X) (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup X'.F.X J) (hcR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R)
    (hconst : ∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J Q = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J P) :
    ∃ (A : Subalgebra k K') (𝔭 : Ideal A), 𝔭.IsPrime ∧ R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A 𝔭 ∧
    ∃ (n : ℕ) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
      (G : K' → MvPowerSeries (Fin n) (WittVector p O)), V.v π₀ < 1 ∧
      (∀ x ∈ A, ∀ y ∈ A, G (x * y) - G x * G y ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h}) ∧
      (∃ ψ₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V 0 ψ₀ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.SubalgebraCorrespondsToBallPoint π₀ h A G P ψ₀) ∧
      (∀ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsMove N? X' P Q true → ∃ ε ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.SubalgebraCorrespondsToBallPoint π₀ h A G Q ψ) ∧
      (∀ ε ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ → ∃ Q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.pointAndOpenMoves N? X' P, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.SubalgebraCorrespondsToBallPoint π₀ h A G Q ψ) := by
  classical
  obtain ⟨R₁, hR₁X, j, hjJ, hj0, A, hA, ⟨𝔭, h𝔭, rfl⟩, hdom⟩ := hR
  refine ⟨A, 𝔭, h𝔭, rfl, ?_⟩
  have hcP1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R₁ := ⟨le_trans hdom.1 hcR.1, fun f hf => ⟨(hcR.2 f (hdom.1 hf)).1,
    fun hlt hu => (hcR.2 f (hdom.1 hf)).2.mp hlt ⟨hdom.1 hu.1, hu.2.1, hdom.1 hu.2.2⟩,
    fun hnu => (hcR.2 f (hdom.1 hf)).2.mpr (hdom.2 ⟨hf, hnu⟩).2⟩⟩
  obtain ⟨A₁, hA₁, hR₁A₁, hA₁X⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.exists_isNormalAffineChart_mem_spec_subset X'.F.var hR₁X
  obtain ⟨S, hSfin, hSA, -, hJS⟩ := hJ.1 A₁ hA₁ hA₁X
  have hJR₁ : J R₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R₁ S := hJS R₁ hR₁A₁
  obtain ⟨q, hq, hR₁eq⟩ := hR₁A₁
  have hA₁R₁ : A₁ ≤ R₁ := fun x hx => by rw [hR₁eq]; exact Algebra.subset_adjoin (Or.inl hx)
  have hN : ∀ x : K', IsIntegral R₁ x → x ∈ R₁ := by
    rw [hR₁eq]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_localizationAt_of_isIntegral hq hA₁.2.2
  have hIsub : J R₁ ⊆ R₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.apply_subset_of_isCoherentIdeal X'.F.var hJ.1 hR₁X
  have hjR₁ : j ∈ R₁ := hIsub hjJ
  haveI : IsFractionRing R₁ K' := IsFractionRing.of_field _ _ (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hA₁.2.1 z
    exact ⟨⟨a, hA₁R₁ ha⟩, ⟨b, hA₁R₁ hb⟩, rfl⟩)
  haveI : IsIntegrallyClosed R₁ := (isIntegrallyClosed_iff K').2 (fun {x} hx => ⟨⟨x, hN x hx⟩, rfl⟩)
  obtain ⟨sF, hsF⟩ := hSfin.exists_finset_coe
  set m := sF.card
  let e0 : Fin m → R₁ := fun i => ⟨(sF.equivFin.symm i : K'),
    hA₁R₁ (hSA (by rw [← hsF]; exact (sF.equivFin.symm i).2))⟩
  let f : Fin (m + 1) → R₁ := Fin.cons ⟨j, hjR₁⟩ e0
  have hf0 : f 0 = ⟨j, hjR₁⟩ := rfl
  have hfS : ∀ s ∈ S, ∃ i, (f i : K') = s := fun s hs => by
    refine ⟨(sF.equivFin ⟨s, by rw [← hsF] at hs; exact hs⟩).succ, ?_⟩
    simp [f, e0]
  have hfJ : ∀ i, (f i : K') ∈ J R₁ := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hjJ
    · rw [hJR₁]
      exact Submodule.subset_span (by rw [← hsF]; exact (sF.equivFin.symm i).2)
  obtain ⟨w, hwR, hwv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsSeminormPointUnder k K' p O V hCy P
  have hwc : ∀ R', _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R' → w.IsCentredAt R' := fun R' hc =>
    ⟨by rw [hwR]; exact hc.1, fun f hf => by rw [hwv]; exact hc.2 f hf⟩
  have hwt : w ∈ X'.F.tube X'.F.X := ⟨by rw [hwR]; exact hPt.1, by rw [hwR]; exact hPt.2.1, R₁, hR₁X, hwc R₁ hcP1⟩
  obtain ⟨f₁, hf₁J, hf₁pos⟩ := hNP K' l X'.F J hJ w hwt R₁ hR₁X (hwc R₁ hcP1)
  have hdivA : ∀ g ∈ J R₁, g / j ∈ A := fun g hg => by
    rw [hA]
    exact Algebra.subset_adjoin (isIntegral_algebraMap (R := Algebra.adjoin k ((R₁ : Set K') ∪ (fun f => f / j) '' J R₁))
      (x := ⟨g / j, Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)⟩))
  have hAR : A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A 𝔭 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hPvj : ∀ g ∈ J R₁, P.seminorm g ≤ P.seminorm j := fun g hg => by
    have h1 := hcR.2 (g / j) (hAR (hdivA g hg))
    have e : g = g / j * j := (div_mul_cancel₀ g hj0).symm
    rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_mul hCy P (hcR.1 (hAR (hdivA g hg))) (hcP1.1 hjR₁)]
    exact mul_le_of_le_one_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_nonneg P j) h1.1
  have hjpos : 0 < P.seminorm j := by
    by_contra hn; push Not at hn
    have := le_trans (hPvj f₁ hf₁J) hn
    rw [← hwv] at this; linarith
  have hPj1 : P.seminorm j ≤ 1 := (hcP1.2 j hjR₁).1
  obtain ⟨a, ha⟩ := V.exists_val ⟨P.seminorm j, hjpos.le⟩ hjpos (by exact_mod_cast hPj1)
  have ha' : (V.v a : ℝ) = P.seminorm j := by rw [ha]; rfl
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, map_zero] at ha'; simp at ha'; linarith
  obtain ⟨n, π₀, h, ι, hπ, ⟨ψ₀, hψ₀, hcP⟩, hmv, hball⟩ :=
    hMB hloc K K' p O V hAC hCy F₀ N? l X' hp hb P R₁ hPt hR₁X hcP1
  have hinP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J P ≤ P.seminorm j := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm
    refine csSup_le ⟨P.seminorm j, R₁, hR₁X, hcP1, j, hjJ, rfl⟩ ?_
    rintro t ⟨R', hR', hc', g, hg, rfl⟩
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties.eq_of_isCentredAt X'.F.var hR' hR₁X (hwc R' hc') (hwc R₁ hcP1)
    subst this; exact hPvj g hg
  have hbdQ : ∀ Q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.pointAndOpenMoves N? X' P, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q R₁ → ∀ g ∈ J R₁, Q.seminorm g ≤ P.seminorm j := by
    intro Q hQ hcQ g hg
    have hle : Q.seminorm g ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J Q := by
     unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm
     exact le_csSup ⟨1, by
      rintro t ⟨R', hR', hc', g', hg', rfl⟩
      exact (hc'.2 g' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.apply_subset_of_isCoherentIdeal X'.F.var hJ.1 hR' hg')).1⟩ ⟨R₁, hR₁X, hcQ, g, hg, rfl⟩
    have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J Q = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J P := by
      rcases hQ with rfl | hmove
      · rfl
      · exact hconst Q hmove
    linarith
  have hbd : ∀ ε ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ → ∀ r : R₁, (r : K') ∈ J R₁ → ∀ g, Ideal.Quotient.mk _ g = ι r →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ g) ≤ V.v a := by
    intro ε ψ hψ r hr g hg
    obtain ⟨Q, hQB, hQc⟩ := hball ε ψ hψ
    have hcQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.isCenterOf_of_correspondsToBallPoint hCy hπ hψ₀ hψ hcP hQc hcP1
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.seminorm_eq_untiltNorm_of_eval_eq hCy (hQc.2.1 r.2) (hQc.2.2 r g hg (hQc.2.1 r.2)) hQc.1
    have := hbdQ Q hQB hcQ r hr
    rw [e, ← ha'] at this
    exact_mod_cast this
  have hjval : ∀ ε ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ → ∀ g, Ideal.Quotient.mk _ g = ι ⟨j, hjR₁⟩ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ g) = V.v a := by
    intro ε ψ hψ g hg
    have hw := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.windowLemmaUnitBall V n π₀ h g a hπ ha0 (fun ε' ψ' h' => hbd ε' ψ' h' ⟨j, hjR₁⟩ hjJ g hg)
    obtain ⟨h₁, k₁, hk⟩ := Ideal.mem_span_pair.1 hw
    have hd0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.apply_eq_constantCoeff_of_isOpenUnitBallPoint_zero V hψ₀]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OpenUnitBallEvaluation.isDistinguished_map_distinguishedPowerSeries V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) ψ₀ π₀ h hπ
    have UN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd0
    have hPj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (MvPowerSeries.constantCoeff g) = V.v a := by
      have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.seminorm_eq_untiltNorm_of_eval_eq hCy (hcP.2.1 hjR₁) (hcP.2.2 ⟨j, hjR₁⟩ g hg (hcP.2.1 hjR₁)) hcP.1
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.apply_eq_constantCoeff_of_isOpenUnitBallPoint_zero V hψ₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.apply_eq_constantCoeff_of_isOpenUnitBallPoint_zero V hψ₀, ← ha'] at e
      exact_mod_cast e.symm
    have hcc : MvPowerSeries.constantCoeff g = MvPowerSeries.constantCoeff h₁ * WittVector.teichmuller p a +
        MvPowerSeries.constantCoeff k₁ * MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) := by
      rw [← hk]; simp [MvPowerSeries.algebraMap_apply]
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (MvPowerSeries.constantCoeff h₁) = 1 := by
      have e1 := UN.2.2.2.2.2.2.1 (MvPowerSeries.constantCoeff g)
        (MvPowerSeries.constantCoeff h₁ * WittVector.teichmuller p a)
        (by rw [hcc, add_sub_cancel_left]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      rw [hPj, UN.2.1, UN.1] at e1
      have hva : V.v a ≠ 0 := fun h0 => ha0 (V.eq_zero a h0)
      have := mul_right_cancel₀ hva (e1.symm.trans (one_mul _).symm)
      exact this
    obtain ⟨w₁, k₂, hw₁, hk₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.powerSeriesQuotientDistinguishedIsLocal V n π₀ h h₁ hπ h1
    have hmem : g * 1 - algebraMap _ _ (WittVector.teichmuller p a) * w₁ ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h} :=
      Ideal.mem_span_singleton.2 ⟨k₂ * algebraMap _ _ (WittVector.teichmuller p a) + k₁, by rw [← hk, hk₂]; ring⟩
    have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.divisorOfTeichmullerMulUnitNormConst V n π₀ a h g 1 w₁ hπ ha0 hw₁ hmem ε ψ hψ).1
    rw [this, hPj]
  have hf0ne : f 0 ≠ 0 := fun h0 => hj0 (by rw [hf0] at h0; exact congrArg Subtype.val h0)
  obtain ⟨κ, hκ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.integralClosureLiftsToQuotient V n R₁ π₀ h ι m f a hπ ha0 hf0ne (fun ε ψ gg hψ hgg =>
    ⟨hjval ε ψ hψ (gg 0) (by rw [hgg 0, hf0]), fun i => hbd ε ψ hψ (f i) (hfJ i) (gg i) (hgg i)⟩)
  obtain ⟨eiso, -⟩ : ∃ e : FractionRing R₁ ≃ₐ[R₁] K', e = IsLocalization.algEquiv (nonZeroDivisors R₁) (FractionRing R₁) K' := ⟨_, rfl⟩
  have hxn : ∀ x ∈ A, x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (Algebra.adjoin k ((R₁ : Set K') ∪
      (fun g => g / (f 0 : K')) '' (Submodule.span R₁ S : Set K'))) := fun x hx => by
    have hf0c : ((f 0 : R₁) : K') = j := by rw [hf0]
    rw [hf0c]; rw [hA, hJR₁] at hx; exact hx
  have hint : ∀ x ∈ A, eiso.symm x ∈ integralClosure (Algebra.adjoin R₁ (Set.range fun i => algebraMap R₁ (FractionRing R₁) (f i) / algebraMap R₁ (FractionRing R₁) (f 0))) (FractionRing R₁) := fun x hx =>
    (mem_integralClosure_iff _ _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.isIntegral_symm_of_mem_normalization_adjoin_div eiso f hfS (hxn x hx))
  have hrmem : ∀ r : R₁, algebraMap R₁ (FractionRing R₁) r ∈ integralClosure (Algebra.adjoin R₁ (Set.range fun i => algebraMap R₁ (FractionRing R₁) (f i) / algebraMap R₁ (FractionRing R₁) (f 0))) (FractionRing R₁) := fun r => by
    exact Subalgebra.algebraMap_mem (integralClosure (Algebra.adjoin R₁ (Set.range fun i => algebraMap R₁ (FractionRing R₁) (f i) / algebraMap R₁ (FractionRing R₁) (f 0))) (FractionRing R₁)) (algebraMap R₁ (Algebra.adjoin R₁ (Set.range fun i => algebraMap R₁ (FractionRing R₁) (f i) / algebraMap R₁ (FractionRing R₁) (f 0))) r)
  have hcomm : ∀ r : R₁, eiso.symm (r : K') = algebraMap R₁ (FractionRing R₁) r := fun r => eiso.symm.commutes r
  obtain ⟨G, hGdef⟩ : ∃ G : K' → MvPowerSeries (Fin n) (WittVector p O), G = fun x =>
    if hx : x ∈ A then Function.surjInv Ideal.Quotient.mk_surjective (κ ⟨eiso.symm x, hint x hx⟩) else 0 :=
    ⟨_, rfl⟩
  have hGx : ∀ x (hx : x ∈ A), Ideal.Quotient.mk _ (G x) = κ ⟨eiso.symm x, hint x hx⟩ := fun x hx => by
    rw [hGdef]; simp only [dif_pos hx]; exact Function.surjInv_eq _ _
  have hG : ∀ x ∈ A, ∀ (m' : ℕ) (r : R₁), x * j ^ m' = r →
      Ideal.Quotient.mk _ (G x) * ι ⟨j, hjR₁⟩ ^ m' = ι r := by
    intro x hx m' r hr
    rw [hGx x hx, ← hκ ⟨j, hjR₁⟩ (hrmem _), ← hκ r (hrmem r), ← map_pow, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    rw [show algebraMap R₁ (FractionRing R₁) ⟨j, hjR₁⟩ = eiso.symm j from (hcomm ⟨j, hjR₁⟩).symm,
      ← hcomm r, ← map_pow, ← map_mul, hr]
  have hApow : ∀ x ∈ A, ∃ m' : ℕ, x * j ^ m' ∈ R₁ := fun x hx =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.exists_mul_pow_mem_of_mem_normalization_adjoin_div hN hjR₁ hj0 hIsub (by rw [hA] at hx; exact hx)
  have hjQ : ∀ (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (ε : Fin n → O) ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ → (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint R₁ ι Q ψ) →
      Q.η ⟨j, hQ.2.1 hjR₁⟩ ≠ 0 := by
    intro Q ε ψ hψ hQ
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (ι ⟨j, hjR₁⟩)
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.seminorm_eq_untiltNorm_of_eval_eq hCy (hQ.2.1 hjR₁) (hQ.2.2 ⟨j, hjR₁⟩ g hg (hQ.2.1 hjR₁)) hQ.1
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.eval_ne_zero_of_seminorm_pos hCy _ ?_
    rw [e, hjval ε ψ hψ g hg, ha']; exact hjpos
  refine ⟨n, π₀, h, G, hπ, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    have hxy : κ ⟨eiso.symm (x * y), hint _ (mul_mem hx hy)⟩ =
        κ ⟨eiso.symm x, hint x hx⟩ * κ ⟨eiso.symm y, hint y hy⟩ := by
      rw [← map_mul]; congr 1; exact Subtype.ext (map_mul eiso.symm x y)
    apply Ideal.Quotient.eq.1
    rw [map_mul, hGx x hx, hGx y hy, hGx _ (mul_mem hx hy)]
    exact hxy
  · refine ⟨ψ₀, hψ₀, ?_⟩
    have h0 := hjQ P 0 ψ₀ hψ₀ hcP
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.subalgebraCorrespondsToBallPoint_of_mul_pow_mem hCy hjR₁ hApow hG hcP h0
  · intro Q hQ
    obtain ⟨ε, ψ, hψ, hQc⟩ := hmv Q hQ
    exact ⟨ε, ψ, hψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.subalgebraCorrespondsToBallPoint_of_mul_pow_mem hCy hjR₁ hApow hG hQc (hjQ Q ε ψ hψ hQc)⟩
  · intro ε ψ hψ
    obtain ⟨Q, hQB, hQc⟩ := hball ε ψ hψ
    exact ⟨Q, hQB, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.subalgebraCorrespondsToBallPoint_of_mul_pow_mem hCy hjR₁ hApow hG hQc (hjQ Q ε ψ hψ hQc)⟩
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.BallPointCorrespondence
