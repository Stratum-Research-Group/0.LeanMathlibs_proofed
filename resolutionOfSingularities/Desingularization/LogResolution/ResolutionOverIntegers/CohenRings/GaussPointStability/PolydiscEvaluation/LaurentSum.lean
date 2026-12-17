import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.UnitTwist
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentSumAtUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.MovesFormBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.LaurentRepresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousSummandBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CompletionGaussNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.OpenBallLeadingTerms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MoveReflexivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.ZariskiChartLift
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.UnitTwist
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.TwistedEvaluation (exists_homogeneous_decomposition sum_eq_add_sum_erase)
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def laurentSum {l : ℕ} (F : (Fin l →₀ ℤ) →₀ WittVector p O) (γ : Fin l → Oˣ) : WittVector p O :=
  F.sum fun J z => z * ((∏ i, (Units.map (WittVector.teichmuller p) (γ i)) ^ (J i) :
    (WittVector p O)ˣ) : WittVector p O)

theorem untiltNorm_coeff_le_of_untiltNorm_laurentSum_le (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {l : ℕ}
    (F : (Fin l →₀ ℤ) →₀ WittVector p O) (J₀ : Fin l →₀ ℤ) (B : NNReal)
    (hB : ∀ γ : Fin l → Oˣ, (∀ i, V.v ((γ i : O) - 1) < 1) → untiltNorm V ξ (laurentSum F γ) ≤ B) :
    untiltNorm V ξ (F J₀) ≤ B := by
  obtain ⟨a, w, ha, hw, hξe⟩ := hξ
  have hξ' : IsDistinguished V ξ := ⟨a, w, ha, hw, hξe⟩
  let W := WittVector p O
  let M := MvPowerSeries (Fin 0) W
  let h : M := algebraMap W M (-(hw.unit⁻¹ : Wˣ) : W)
  obtain ⟨ρ, hρ⟩ := V.exists_val (1 / 2) (by norm_num) (by norm_num)
  have hρ0 : ρ ≠ 0 := by rintro rfl; rw [map_zero] at hρ; norm_num at hρ
  have hρ1 : V.v ρ < 1 := by rw [hρ]; norm_num
  have hspan : ∀ ψ : M →ₐ[W] W, Ideal.span {ψ (distinguishedPowerSeries a h)} = Ideal.span {ξ} := by
    intro ψ
    have e : ψ (distinguishedPowerSeries a h) = ((hw.unit⁻¹ : Wˣ) : W) * ξ := by
      have e1 : ψ (distinguishedPowerSeries a h) = (p : W) - WittVector.teichmuller p a * (-(hw.unit⁻¹ : Wˣ) : W) := by
        simp only [distinguishedPowerSeries, h, map_sub, map_mul]
        rw [ψ.commutes, ψ.commutes, ψ.commutes]; rfl
      rw [e1, hξe]
      have := hw.unit.inv_mul; simp only [IsUnit.unit_spec] at this
      linear_combination (-(p : W)) * this
    rw [e, Ideal.span_singleton_mul_left_unit (Units.isUnit _)]
  let ψ₀ : M →ₐ[W] W := AlgHom.mk (MvPowerSeries.constantCoeff (σ := Fin 0) (R := W)) (fun r => by
    change MvPowerSeries.constantCoeff (algebraMap (WittVector p O) (MvPowerSeries (Fin 0) (WittVector p O)) r) = r
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C]; rfl)
  let q₀ : (Fin 0 → O) × (M →ₐ[W] W) × (Fin l → Oˣ) := (fun i => i.elim0, ψ₀, fun _ => 1)
  have hq₀ : IsOpenUnitBallPoint V q₀.1 q₀.2.1 ∧ ballRadius V q₀.1 < V.v ρ ∧ ∀ i, V.v ((q₀.2.2 i : O) - 1) < 1 :=
    ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, by simp [q₀, UntiltLogChart.ballRadius, hρ], fun i => by simp [q₀]⟩
  have hsum : ∀ (G : (Fin l →₀ ℤ) →₀ W) (ψ : M →ₐ[W] W) (γ : Fin l → Oˣ),
      ((G.mapRange (algebraMap W M) (map_zero _)).sum fun J g => ψ g * ((∏ i, (Units.map
        (WittVector.teichmuller p) (γ i)) ^ (J i) : Wˣ) : W)) = laurentSum G γ := by
    intro G ψ γ
    rw [laurentSum, Finsupp.sum_mapRange_index (fun J => by simp)]
    simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    rfl
  have hGLO := fun G : (Fin l →₀ ℤ) →₀ W =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.gaussNormLaurentOpenPolydisc V 0 a ρ h l (G.mapRange (algebraMap W M) (map_zero _)) ha hρ0 hρ1
  set F' := F.mapRange (algebraMap W M) (map_zero _) with hF'
  have hle := (hGLO F).2 (by
    rintro _ ⟨q, hq, rfl⟩
    dsimp only
    rw [ChartEquationNorm.untiltNorm_eq_of_span_eq V (hspan q.2.1), hsum]
    exact hB q.2.2 hq.2.2)
  by_cases hJ : J₀ ∈ F'.support
  swap
  · have h0 : F J₀ = 0 := by
      have e : F' J₀ = 0 := Finsupp.notMem_support_iff.1 hJ
      rw [hF', Finsupp.mapRange_apply] at e
      have := congrArg ψ₀ e
      rwa [ψ₀.commutes, map_zero] at this
    rw [h0, OpenMoveReflexivity.untiltNorm_zero]; exact zero_le
  refine le_trans ?_ ((Finset.le_sup hJ).trans hle)
  have hG₀ := hGLO (Finsupp.single J₀ (F J₀))
  refine le_trans (le_of_eq ?_) (le_trans (hG₀.1 ⟨q₀, hq₀, rfl⟩) (Finset.sup_le fun J hJ' => ?_))
  · dsimp only
    rw [ChartEquationNorm.untiltNorm_eq_of_span_eq V (hspan q₀.2.1), hsum, laurentSum, Finsupp.sum_single_index (zero_mul _)]
    simp [q₀]
  · have hJJ : J = J₀ := Finset.mem_singleton.1
      (Finsupp.support_mapRange.trans Finsupp.support_single_subset hJ')
    subst hJJ
    simp only [Finsupp.mapRange_apply, Finsupp.single_eq_same, le_refl]
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def maximalIdeal (V : PerfectCompleteValuation p O) : Ideal O where
  carrier := {x | V.v x < 1}
  add_mem' {a b} ha hb := lt_of_le_of_lt (V.v.map_add a b) (max_lt ha hb)
  zero_mem' := by show V.v 0 < 1; rw [map_zero]; exact one_pos
  smul_mem' c x hx := by
    show V.v (c * x) < 1
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one c)) hx

noncomputable def constantCoeffComapMaximalIdeal (V : PerfectCompleteValuation p O) : Ideal (WittVector p O) := (maximalIdeal V).comap (WittVector.constantCoeff)

theorem ballPoint_sub_constantCoeff_mem (V : PerfectCompleteValuation p O) {n : ℕ} {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hψ : IsOpenUnitBallPoint V ε ψ)
    (g : MvPowerSeries (Fin n) (WittVector p O)) : ψ g - MvPowerSeries.constantCoeff g ∈ constantCoeffComapMaximalIdeal V := by
  have hC : ψ (VariableTruncation.truncVarsBelow g n) = MvPowerSeries.constantCoeff g := by
    rw [VariableTruncation.truncVarsBelow_eq_C_constantCoeff]
    simpa [MvPowerSeries.algebraMap_apply] using ψ.commutes (MvPowerSeries.constantCoeff g)
  have e : ψ g - MvPowerSeries.constantCoeff g = ∑ i ∈ Finset.range n,
      (ψ (VariableTruncation.truncVarsBelow g i) - ψ (VariableTruncation.truncVarsBelow g (i + 1))) := by
    rw [Finset.sum_range_sub' (fun i => ψ (VariableTruncation.truncVarsBelow g i)) n, VariableTruncation.truncVarsBelow_zero, hC]
  rw [e]
  refine Ideal.sum_mem _ fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  obtain ⟨r, hr⟩ := VariableTruncation.X_dvd_truncVarsBelow_sub_succ g i hi'
  rw [← map_sub, hr, map_mul, hψ.2]
  refine Ideal.mul_mem_right _ _ ?_
  show V.v ((WittVector.teichmuller p (ε ⟨i, hi'⟩)).coeff 0) < 1
  rw [WittVector.teichmuller_coeff_zero]; exact hψ.1 _

def principalUnits (V : PerfectCompleteValuation p O) : Subgroup Oˣ where
  carrier := {x | V.v ((x : O) - 1) < 1}
  mul_mem' {a b} ha hb := by
    show V.v (((a * b : Oˣ) : O) - 1) < 1
    have e : ((a * b : Oˣ) : O) - 1 = (a : O) * ((b : O) - 1) + ((a : O) - 1) := by push_cast; ring
    rw [e]
    refine lt_of_le_of_lt (V.v.map_add _ _) (max_lt ?_ ha)
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) hb
  one_mem' := by show V.v (((1 : Oˣ) : O) - 1) < 1; simp
  inv_mem' {a} ha := by
    show V.v (((a⁻¹ : Oˣ) : O) - 1) < 1
    have e : ((a⁻¹ : Oˣ) : O) - 1 = -(((a⁻¹ : Oˣ) : O) * ((a : O) - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one]; ring
    rw [e, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) ha

theorem laurentEval_sub_sum_constantCoeff_mem (V : PerfectCompleteValuation p O) {n l : ℕ} (F : LaurentPowerSeries p O n l) (q : PolydiscPoint p O n l) (hq : IsOpenUnitBallPoint V q.1 q.2.1)
    (hγ : ∀ i, V.v ((q.2.2 i : O) - 1) < 1) :
    evalLaurent F q - F.sum (fun _ g => MvPowerSeries.constantCoeff g) ∈ constantCoeffComapMaximalIdeal V := by
  unfold evalLaurent
  rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun J _ => ?_
  set u : (WittVector p O)ˣ := ∏ i, (Units.map (WittVector.teichmuller p) (q.2.2 i)) ^ (J i)
  have hu : (u : WittVector p O) - 1 ∈ constantCoeffComapMaximalIdeal V := by
    have hm : (Units.map (WittVector.constantCoeff : WittVector p O →+* O).toMonoidHom u) ∈ principalUnits V := by
      simp only [u, map_prod, map_zpow]
      refine Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ ?_ _
      show V.v (((Units.map _ (Units.map _ (q.2.2 i)) : Oˣ) : O) - 1) < 1
      simp only [Units.coe_map]
      change V.v ((WittVector.teichmuller p ((q.2.2 i : O))).coeff 0 - 1) < 1
      rw [WittVector.teichmuller_coeff_zero]
      exact hγ i
    show V.v (WittVector.constantCoeff ((u : WittVector p O) - 1)) < 1
    rw [map_sub, map_one]; exact hm
  have e : q.2.1 (F J) * (u : WittVector p O) - MvPowerSeries.constantCoeff (F J) =
      (q.2.1 (F J) - MvPowerSeries.constantCoeff (F J)) * u +
        MvPowerSeries.constantCoeff (F J) * ((u : WittVector p O) - 1) := by ring
  rw [e]
  exact add_mem (Ideal.mul_mem_right _ _ (ballPoint_sub_constantCoeff_mem V hq _)) (Ideal.mul_mem_left _ _ hu)
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}

theorem exists_laurentSubalgebra_le_support_isEvalAt (S : PolydiscData V F₀ N X' P) {Z : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t} {q : PolydiscPoint p O S.c.n l} (hq : IsOpenUnitBallPoint V q.1 q.2.1)
    (hZ : IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Z q) :
    ∃ hle : laurentSubalgebra (k := k) S.c X'.v ≤ Z.R,
      IsEvalAt V S.c S.J S.vb X'.v q Z.ξ (Z.η.comp (Subalgebra.inclusion hle).toRingHom) := by
  have hπη : ∀ h : toExtensionField (K' := K') S.c (boundaryMonomial S.c) ∈ Z.R, Z.η ⟨_, h⟩ ≠ 0 := by
    intro h
    obtain ⟨h', e⟩ := hZ.2.1 (boundaryMonomial S.c) S.c.C.monomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial S.c).symm
    rw [show (⟨_, h⟩ : Z.R) = ⟨_, h'⟩ from rfl, e]
    exact LaurentSubalgebra.algebraMap_mk_ne_zero_of_untiltNorm_ne_zero V Z.dist (LaurentSubalgebra.untiltNorm_eval_monomial_ne_zero V S.c.C S.j S.τ S.J S.lift.2.1 S.isFormalExpansionMap q.1 q.2.1 hq Z.dist)
  have hvη : ∀ i, ∀ h : X'.v i ∈ Z.R, Z.η ⟨_, h⟩ ≠ 0 := by
    intro i h
    obtain ⟨h', e⟩ := hZ.2.2 i
    rw [show (⟨_, h⟩ : Z.R) = ⟨_, h'⟩ from rfl, e]
    have hb : S.vb i ≠ 0 := by
      intro h0; apply S.vne i; rw [seminorm_eq_of_isTiltAt P (S.tilt i), h0, map_zero, NNReal.coe_zero]
    exact LaurentSubalgebra.algebraMap_mk_ne_zero_of_untiltNorm_ne_zero V Z.dist (LaurentSubalgebra.untiltNorm_teichmuller_mul_unit_ne_zero V Z.dist hb (q.2.2 i))
  have hle : laurentSubalgebra (k := k) S.c X'.v ≤ Z.R := by
    unfold laurentSubalgebra; rw [Algebra.adjoin_le_iff]
    rintro y (((⟨a, rfl⟩ | hy) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact (hZ.2.1 a (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.liftFromChartRing S.c a) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.mk_liftFromChartRing S.c a)).1
    · rw [Set.mem_singleton_iff] at hy; subst hy
      exact (isUnitIn_of_eval_ne_zero Z _ (hπη (hZ.2.1 (boundaryMonomial S.c) S.c.C.monomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial S.c).symm).1)).2.2
    · exact (hZ.2.2 i).1
    · exact (isUnitIn_of_eval_ne_zero Z _ (hvη i (hZ.2.2 i).1)).2.2
  exact ⟨hle, fun a s hs _ => (hZ.2.1 a s hs).2, fun i _ => (hZ.2.2 i).2⟩

theorem exists_eval_chartRing_eq_laurentEval (S : PolydiscData V F₀ N X' P) {E : K' → LaurentPowerSeries p O S.c.n l} (hE : IsLaurentRepresentation S E)
    (hRL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v) {Z : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t} {q : PolydiscPoint p O S.c.n l} (hq : IsOpenUnitBallPoint V q.1 q.2.1)
    (hZ : IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Z q) {b : K'} (hb : b ∈ S.chartRing) :
    ∃ h : b ∈ Z.R, Z.η ⟨b, h⟩ = algebraMap (UntiltRing V Z.ξ) (UntiltField V Z.ξ) (Ideal.Quotient.mk _ (evalLaurent (E b) q)) ∧
      Z.seminorm b = untiltNorm V Z.ξ (evalLaurent (E b) q) := by
  obtain ⟨hle, he⟩ := exists_laurentSubalgebra_le_support_isEvalAt S hq hZ
  have hmem : q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {Z.ξ} := by
    rw [← hZ.1]; exact Ideal.subset_span (Set.mem_singleton _)
  have e : Z.η ⟨b, hle (hRL hb)⟩ = _ := hE b hb (hRL hb) q hq Z.ξ Z.dist hmem _ he
  refine ⟨hle (hRL hb), e, ?_⟩
  rw [ChartLiftSeminorm.seminorm_def Z (hle (hRL hb))]
  change ((untiltFieldNorm V Z.ξ (Z.η ⟨b, hle (hRL hb)⟩) : NNReal) : ℝ) = _
  rw [e, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V Z.ξ Z.dist).2.2.2.2.2.1, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued V Z.ξ Z.dist).1]
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}

theorem seminorm_le_one_of_mem_chartRing (S : PolydiscData V F₀ N X' P) {E : K' → LaurentPowerSeries p O S.c.n l} (hE : IsLaurentRepresentation S E)
    (hRL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v) {Z : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t} {q : PolydiscPoint p O S.c.n l} (hq : IsOpenUnitBallPoint V q.1 q.2.1)
    (hZ : IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Z q) {b : K'} (hb : b ∈ S.chartRing) : Z.seminorm b ≤ 1 := by
  obtain ⟨-, -, e⟩ := exists_eval_chartRing_eq_laurentEval S hE hRL hq hZ hb
  rw [e]; exact_mod_cast (ChartDistanceProperties.untiltNormIsValuation V Z.ξ Z.dist).2.2.2.2.2.1 _

theorem seminorm_eq_one_of_seminorm_eq_one_of_isPolydiscPointOf (S : PolydiscData V F₀ N X' P) {E : K' → LaurentPowerSeries p O S.c.n l} (hE : IsLaurentRepresentation S E)
    (hRL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v) {Z₁ Z₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t} {q₁ q₂ : PolydiscPoint p O S.c.n l}
    (hq₁ : IsOpenUnitBallPoint V q₁.1 q₁.2.1) (hγ₁ : ∀ i, V.v ((q₁.2.2 i : O) - 1) < 1)
    (hZ₁ : IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Z₁ q₁)
    (hq₂ : IsOpenUnitBallPoint V q₂.1 q₂.2.1) (hγ₂ : ∀ i, V.v ((q₂.2.2 i : O) - 1) < 1)
    (hZ₂ : IsPolydiscPointOf S.c S.J S.tiltUniformizer S.h S.vb X'.v Z₂ q₂) {b : K'} (hb : b ∈ S.chartRing) (h1 : Z₁.seminorm b = 1) : Z₂.seminorm b = 1 := by
  obtain ⟨-, -, e₁⟩ := exists_eval_chartRing_eq_laurentEval S hE hRL hq₁ hZ₁ hb
  obtain ⟨-, -, e₂⟩ := exists_eval_chartRing_eq_laurentEval S hE hRL hq₂ hZ₂ hb
  have r₁ := laurentEval_sub_sum_constantCoeff_mem V (E b) q₁ hq₁ hγ₁
  have r₂ := laurentEval_sub_sum_constantCoeff_mem V (E b) q₂ hq₂ hγ₂
  have hn1 : evalLaurent (E b) q₁ ∉ constantCoeffComapMaximalIdeal V := fun h => by
    have := LeadingTeichmuller.untiltNorm_lt_one_of_coeff_zero V (ChartDistanceProperties.untiltNormIsValuation V) Z₁.dist _ h
    rw [e₁] at h1
    have h1' : untiltNorm V Z₁.ξ (evalLaurent (E b) q₁) = 1 := by exact_mod_cast h1
    rw [h1'] at this; exact lt_irrefl _ this
  have hn2 : evalLaurent (E b) q₂ ∉ constantCoeffComapMaximalIdeal V := fun h => hn1 (by
    have := sub_mem (sub_mem h r₂) (neg_mem r₁)
    convert this using 1; ring)
  rw [e₂]
  have hle := (ChartDistanceProperties.untiltNormIsValuation V Z₂.ξ Z₂.dist).2.2.2.2.2.1 (evalLaurent (E b) q₂)
  have hge : ¬ untiltNorm V Z₂.ξ (evalLaurent (E b) q₂) < 1 := fun h =>
    hn2 (LeadingTeichmuller.valuation_coeff_zero_lt_one_of_untiltNorm_lt_one V (ChartDistanceProperties.untiltNormIsValuation V) Z₂.dist _ h)
  exact_mod_cast le_antisymm hle (not_lt.1 hge)
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}

theorem move_self [IsLocalRing k] (hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPtF : ValuativePointProperties k) (hCy : UntiltFieldIsValued V)
    (hP : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X) (S : PolydiscData V F₀ N X' P) (st : Bool) : IsMove (some N) X' P P st := by
  have hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t := fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t
  have hu : untiltIdealNorm X'.F.X X'.F.π P = ((V.v (∏ i, S.τ i ^ S.c.C.α i) : NNReal) : ℝ) := by
    have e := UntiltChartLift.seminorm_eq_untiltNorm_lift hCy S.lift (boundaryMonomial S.c) S.c.C.monomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial S.c).symm
    simp only [IsScalarTower.coe_toAlgHom'] at e
    rw [OpenMoveReflexivity.untiltIdealNorm_boundaryIdeal_eq_seminorm_monomial hBase hPtF hT (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase) hCy X' S.c hP
      S.lift]
    rw [show ((∏ i, S.c.xA i ^ S.c.C.α i : S.c.A) : K) = ((boundaryMonomial S.c : S.c.A) : K) from rfl, e]
    exact congrArg (fun x : NNReal => (x : ℝ))
      (UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent V S.c.C P.dist S.j S.τ (fun i hi => UntiltChartLift.untiltNorm_lift_coord V S.lift.2.1 P.dist i hi))
  have hr : Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N) = V.v S.ρ := by
    rw [hu, S.ρval, ← NNReal.coe_pow, Real.toNNReal_coe]
  have hpos : 0 < V.v S.ρ := by
    rw [S.ρval]; apply pow_pos; exact pos_iff_ne_zero.2 (fun h => S.lift.2.1.2.1 (V.eq_zero _ h))
  refine ⟨hP, hP, ⟨S.c, S.j, S.j, S.τ, S.τ, S.lift, S.lift, OpenMoveReflexivity.near_self V S.j, ?_⟩,
    fun i => ⟨S.vb i, 1, S.tilt i, by rw [mul_one]; exact S.tilt i, by cases st <;> simp⟩⟩
  rw [OpenMoveReflexivity.chartDistance_self, hr]
  cases st
  · simp
  · simpa using hpos
end

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem exists_homogeneous_fraction {l : ℕ} (G : TorusGrading k K' l) {A : Subalgebra k K'} (hA : G.IsHomogeneous A) (X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t)
    (hAX : A ≤ X.R) {f : K'} {d : Fin l → ℤ} (hf : f ∈ G.pc d) {a b : K'} (ha : a ∈ A) (hb : b ∈ A)
    (hη : X.η ⟨b, hAX hb⟩ ≠ 0) (hfab : f * b = a) :
    ∃ l₀ : Fin l → ℤ, ∃ a' b' : K', a' ∈ A ∧ a' ∈ G.pc (d + l₀) ∧ b' ∈ A ∧ b' ∈ G.pc l₀ ∧
      (∃ h : b' ∈ X.R, X.η ⟨b', h⟩ ≠ 0) ∧ f * b' = a' := by
  classical
  obtain ⟨β, hβ, rfl⟩ := exists_homogeneous_decomposition G hA hb
  obtain ⟨α, hα, rfl⟩ := exists_homogeneous_decomposition G hA ha
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, X.η ⟨β l₀, hAX (hβ l₀).2⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hη
    have e : (⟨β.sum (fun _ y => y), hAX hb⟩ : X.R) = ∑ n ∈ β.support, ⟨β n, hAX (hβ n).2⟩ := by
      apply Subtype.ext; simp only [Finsupp.sum]; rw [AddSubmonoidClass.coe_finsetSum]
    rw [e, map_sum]
    exact Finset.sum_eq_zero fun n _ => hall n
  refine ⟨l₀, α (d + l₀), β l₀, (hα _).2, (hα _).1, (hβ l₀).2, (hβ l₀).1, ⟨_, hl₀⟩, ?_⟩
  set n₀ := d + l₀
  have hsplitβ := sum_eq_add_sum_erase β.support (fun n => f * β n) l₀ (fun h => by
    rw [Finsupp.notMem_support_iff.1 h, mul_zero])
  have hsplitα := sum_eq_add_sum_erase α.support (fun n => α n) n₀ (fun h => Finsupp.notMem_support_iff.1 h)
  have htot : f * β l₀ - α n₀ = ∑ n ∈ α.support.erase n₀, α n - ∑ n ∈ β.support.erase l₀, f * β n := by
    have e := hfab
    simp only [Finsupp.sum] at e
    rw [Finset.mul_sum, hsplitβ, hsplitα] at e
    linear_combination e
  have hdis := G.indep.disjoint_biSup (x := n₀) (y := {j | j ≠ n₀}) (fun h => h rfl)
  have hin : f * β l₀ - α n₀ ∈ G.pc n₀ := Submodule.sub_mem _ (G.mul _ _ _ _ hf (hβ l₀).1) (hα n₀).1
  have hout : f * β l₀ - α n₀ ∈ ⨆ j ∈ {j | j ≠ n₀}, G.pc j := by
    rw [htot]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun n hn => ?_) (Submodule.sum_mem _ fun n hn => ?_)
    · exact (le_iSup₂ (f := fun j (_ : j ∈ {j | j ≠ n₀}) => G.pc j) n (Finset.ne_of_mem_erase hn)) (hα n).1
    · have hne : d + n ≠ n₀ := fun h => Finset.ne_of_mem_erase hn (add_left_cancel h)
      exact (le_iSup₂ (f := fun j (_ : j ∈ {j | j ≠ n₀}) => G.pc j) (d + n) hne) (G.mul _ _ _ _ hf (hβ n).1)
  exact sub_eq_zero.1 ((Submodule.disjoint_def.1 hdis) _ hin hout)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.UnitTwist
