import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationGap
import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthonormalPBasisCoordinates
import Desingularization.LogResolution.FFiniteResolution.GroundChange.WeightedTateMembership
import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesApprox
import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluationMultiplicative
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairAgreement
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.UniformizationStates.MaximalImmediateExtension
import Desingularization.LogResolution.FFiniteResolution.GroundChange.CompletedCompositum
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PurelyInseparableApproximation.ApproxOrthogonalFamily
import Desingularization.LogResolution.PurelyInseparableApproximation.BoxCoefficients
import Desingularization.LogResolution.PurelyInseparableApproximation.IntegralSeriesReduction
import Desingularization.LogResolution.PurelyInseparableApproximation.IntegralSeries
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalFormCoefficients
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDifferentialDeterminant
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularityCriterionOfFormallySmooth
import Desingularization.LogResolution.FFiniteResolution.PBasis.LiftModPow
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizedGroundChange
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameDatum
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePIndependence
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.MutuallyDenseValuations
import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.ResidualIndependence
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.PBasisOfClosure
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.AdicSeries
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.ApproximateRingHom
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionSetting
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebraMap
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointEvaluation
import Desingularization.HahnEmbedding.LeadingTermGraph
import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
import Desingularization.LogResolution.PurelyInseparableApproximation.SeparableAlgebraicClosureTower
import Desingularization.LogResolution.IsometricExtensions.TaylorRingHomConstruction
import Desingularization.LogResolution.IsometricExtensions.DisplacedTaylorRingHom
import Desingularization.LogResolution.OrthonormalPBasis.CompleteWoundSetting
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.LogResolution.UniformizationStates.ConvergentArcs
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.LogResolution.AdditivePolynomials.InfiniteDeckTowerCurve
import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesUniformBound
import Desingularization.LogResolution.AdditivePolynomials.ClosureLocalization
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

theorem charPBigField [CharP k p] : CharPBigField k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y
  exact charP_of_injective_algebraMap (algebraMap k P).injective p

theorem numVarPBasisEq : NumVarPBasisEq k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hjs _
  rw [Y.e''_eq, hjs, max_self]
  omega

section
variable {p}

private lemma isPBasis_apply_ne_zero {R : Type u} [CommRing R] [Nontrivial R] {ι : Type} [Fintype ι] [DecidableEq ι]
    {t : ι → R} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (i : ι) : t i ≠ 0 := by
  intro h0
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : p ≠ 0 := by omega
  let I0 : ι → Fin p := fun i' => if i' = i then ⟨1, hp1⟩ else ⟨0, by omega⟩
  let a : (ι → Fin p) → R := fun I => if I = I0 then 1 else 0
  have hmon : (∏ i', t i' ^ (I0 i' : ℕ)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [I0, h0]
  have hrep : (0 : R) = ∑ I, (∏ i', t i' ^ (I i' : ℕ)) * a I ^ p := by
    rw [Finset.sum_eq_single I0]
    · simp [a, hmon]
    · intro I _ hI; simp [a, hI, zero_pow hp0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrep0 : (0 : R) = ∑ I, (∏ i', t i' ^ (I i' : ℕ)) * (0 : (ι → Fin p) → R) I ^ p := by
    simp [zero_pow hp0]
  obtain ⟨b, _, hb⟩ := h 0
  have e1 := hb a hrep
  have e2 := hb 0 hrep0
  have : a I0 = 0 := by rw [e1, ← e2]; rfl
  simp [a] at this

private lemma isOrthonormalPBasis_div_pow_of_orthogonal_monomial {F : Type u} [NormedField F] {j : ℕ} (tK μ : Fin j → F)
    (hμ : ∀ m, μ m ≠ 0) (hn : ∀ m, ‖tK m‖ = ‖μ m‖ ^ p) (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tK)
    (ho : ∀ (c : (Fin j → Fin p) → F) (J : Fin j → Fin p), ‖monomial p tK J‖ * ‖c J‖ ^ p ≤
      ‖∑ I, monomial p tK I * c I ^ p‖) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun a : Fin j => tK a / μ a ^ p) := by
  set ν : (Fin j → Fin p) → F := fun I => ∏ m, μ m ^ (I m : ℕ) with hν
  have hν0 : ∀ I, ν I ≠ 0 := fun I => Finset.prod_ne_zero_iff.2 fun m _ => pow_ne_zero _ (hμ m)
  have hmon : ∀ I : Fin j → Fin p, (∏ m, (tK m / μ m ^ p) ^ (I m : ℕ)) = monomial p tK I / ν I ^ p := by
    intro I
    rw [hν, monomial, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm p]
  have hterm : ∀ (I : Fin j → Fin p) (c : F), (∏ m, (tK m / μ m ^ p) ^ (I m : ℕ)) * c ^ p =
      monomial p tK I * (c / ν I) ^ p := by
    intro I c
    rw [hmon, div_pow]
    field_simp [pow_ne_zero p (hν0 I)]
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
  · obtain ⟨c, hc, -⟩ := hpb x
    refine ⟨fun I => ν I * c I, ?_⟩
    rw [hc]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hterm, mul_div_cancel_left₀ _ (hν0 I)]
    rfl
  · have h1 := ho (fun I => a I / ν I) J
    have hS : (∑ I, monomial p tK I * (a I / ν I) ^ p) = ∑ I, (∏ m, (tK m / μ m ^ p) ^ (I m : ℕ)) * a I ^ p :=
      Finset.sum_congr rfl fun I _ => (hterm I (a I)).symm
    rw [hS] at h1
    have hnm : ‖monomial p tK J‖ = ‖ν J‖ ^ p := by
      rw [monomial, hν, norm_prod, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [norm_pow, norm_pow, hn, ← pow_mul, ← pow_mul, mul_comm]
    rw [hnm, norm_div, div_pow, mul_div_cancel₀ _ (pow_ne_zero p (norm_ne_zero_iff.2 (hν0 J)))] at h1
    exact h1
  · rw [norm_div, norm_pow, hn]
    exact (div_self (pow_ne_zero p (norm_ne_zero_iff.2 (hμ m)))).le

end

section
variable {p}
private lemma isOrthonormalPBasis_cast_div_pow_of_orthogonal_monomial {F : Type u} [NormedField F] {j' j : ℕ} (hjj : j' = j) (tK μ : Fin j → F)
    (hμ : ∀ m, μ m ≠ 0) (hn : ∀ m, ‖tK m‖ = ‖μ m‖ ^ p) (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tK)
    (ho : ∀ (c : (Fin j → Fin p) → F) (J : Fin j → Fin p), ‖monomial p tK J‖ * ‖c J‖ ^ p ≤
      ‖∑ I, monomial p tK I * c I ^ p‖) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun a : Fin j' => tK (Fin.cast hjj a) / μ (Fin.cast hjj a) ^ p) := by
  subst hjj
  simpa using isOrthonormalPBasis_div_pow_of_orthogonal_monomial tK μ hμ hn hpb ho
end

theorem existsOrthoPBasisScaling [CharP k p] : ExistsOrthoPBasisScaling k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hjs hjn F Δ
  have hOrthoPBasisCoords := existsOrthonormalPBasisCoordinates k p K P v G η n t s e' j hj hη hFr hsj Y hjs
  obtain ⟨z0, -, -, hlam, hT⟩ := hOrthoPBasisCoords
  have hlK : ∀ m, Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) ∈ Y.T.K' := fun m => Y.T.le₁ (hlam m).1
  have htK : ∀ m, η (t (Fin.castLE hj m)) ∈ Y.T.K' := fun m => by
    rw [(hlam m).2.2]
    exact Y.T.K'.mul_mem (hlK m) (Y.T.K'.add_mem Y.T.K'.one_mem (z0 m).2)
  let tK : Fin j → Y.T.K' := fun m => ⟨_, htK m⟩
  obtain ⟨hpb, horth⟩ := hT tK (fun _ => rfl)
  have hperf : ∀ m, ∃ μ ∈ Y.T.P₀, μ ^ p = Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) :=
    fun m => Y.T.P₀_perf _ (hlam m).1
  choose μP hμP hμp using hperf
  let μ : Fin j → Y.T.K' := fun m => ⟨μP m, Y.T.le₁ (hμP m)⟩
  have ht0 : ∀ m, t (Fin.castLE hj m) ≠ 0 := fun m => isPBasis_apply_ne_zero hFr.pb _
  have hμ0 : ∀ m, μ m ≠ 0 := by
    intro m h0
    have h1 : (μ m : P) = 0 := by rw [h0]; rfl
    have h2 : Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) = 0 := by
      rw [← hμp m]; show (μ m : P) ^ p = 0; rw [h1, zero_pow (Fact.out : p.Prime).ne_zero]
    exact ht0 m ((_root_.map_eq_zero _).1 ((_root_.map_eq_zero _).1 h2))
  have hn : ∀ m, ‖tK m‖ = ‖μ m‖ ^ p := by
    intro m
    show ‖η (t (Fin.castLE hj m))‖ = ‖(μP m)‖ ^ p
    rw [← norm_pow, hμp m, (hlam m).2.1]
  have hO := isOrthonormalPBasis_cast_div_pow_of_orthogonal_monomial Δ.ej tK μ hμ0 hn hpb horth
  have htb : ∀ a : Fin Δ.Fr.j, (tK (Fin.cast Δ.ej a) : P) = η (Y.T.tb (Fin.cast (by rw [Δ.ej, Y.T.l_eqj]) a)) :=
    fun a => by
      have h := Y.tb_eq (Fin.cast Δ.ej a)
      show (η (t (Fin.castLE hj (Fin.cast Δ.ej a))) : P) = _
      rw [← h]; rfl
  refine ⟨_, fun a => tK (Fin.cast Δ.ej a), fun a => μ (Fin.cast Δ.ej a) ^ p, hO, htb, fun a => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Δ.P_eq]
    show (μP (Fin.cast Δ.ej a)) ^ p ∈ Y.T.P₀
    rw [hμp]; exact (hlam _).1
  · exact pow_ne_zero _ (hμ0 _)
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ (hμ0 _))]
  · intro i
    refine ⟨Fin.cast Δ.ej.symm (Fin.cast Δ.nt_eq i), Subtype.ext ?_⟩
    rw [htb]
    have hc : ∀ (h1 : Δ.Fr.j = Y.T.l) (h2 : Δ.Fr.nt = Y.T.l),
        Fin.cast h1 (Fin.cast Δ.ej.symm (Fin.cast Δ.nt_eq i)) = Fin.cast h2 i := fun _ _ => Fin.ext rfl
    rw [hc _ (by rw [Δ.nt_eq, Y.T.l_eqj])]
    obtain ⟨a0, ha0, hh0⟩ := F.one
    have hl0 : Fin.cast Δ.em ⟨0, Δ.Fr.m_pos⟩ = a0 := Fin.ext (by simp [ha0])
    rw [Δ.a_eq, hl0, ← Δ.t_idx i]
    rw [F.a_eq, Finset.sum_eq_single a0]
    · rw [hh0, map_one, mul_one]
    · intro l _ hl
      have hl' : Fin.cast Δ.em (Fin.cast Δ.em.symm l) = l := Fin.ext rfl
      rw [← hl', ← Δ.a_eq, Δ.Fr.t_row _ _ (by
        intro h; apply hl; exact Fin.ext (by simp only [Fin.val_cast] at h; rw [h, ha0])), ZeroMemClass.coe_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

namespace FrameEvaluation
section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [CompleteSpace Pf] [Field κ]

lemma isRestricted_map (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) {σ : Type} {G : MvPowerSeries σ E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.map ι G) := by
  intro δ hδ
  refine (hG δ hδ).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, coeff_map, hι] at hI ⊢
  exact hI

variable (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) {m : ℕ} (x : Fin m → Pf) (hx : ∀ l, ‖x l‖ ≤ 1)
include hι hx

lemma evalFrame_add {G H : MvPowerSeries (Fin m) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) :
    evalFrame ι x (G + H) = evalFrame ι x G + evalFrame ι x H := by
  unfold evalFrame; rw [map_add]
  exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add hx (isRestricted_map ι hι hG) (isRestricted_map ι hι hH)

lemma evalFrame_mul {G H : MvPowerSeries (Fin m) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) :
    evalFrame ι x (G * H) = evalFrame ι x G * evalFrame ι x H := by
  unfold evalFrame; rw [map_mul]
  exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul hx (isRestricted_map ι hι hG) (isRestricted_map ι hι hH)

lemma evalFrame_sub {G H : MvPowerSeries (Fin m) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H) :
    evalFrame ι x (G - H) = evalFrame ι x G - evalFrame ι x H := by
  unfold evalFrame; rw [map_sub]
  exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub hx (isRestricted_map ι hι hG) (isRestricted_map ι hι hH)

omit hι hx in
lemma evalFrame_C (c : E) : evalFrame ι x (C c) = ι c := by
  unfold evalFrame; rw [map_C]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C x (ι c)

lemma evalFrame_sum {β : Type*} (s : Finset β) (f : β → MvPowerSeries (Fin m) E) (hf : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) :
    evalFrame ι x (∑ i ∈ s, f i) = ∑ i ∈ s, evalFrame ι x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; unfold evalFrame; rw [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero x
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      evalFrame_add ι hι x hx (hf b (Finset.mem_insert_self _ _))
        (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sum _ _ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma norm_evalFrame_le {G : MvPowerSeries (Fin m) E} {B : ℝ} (hB : 0 ≤ B) (h : ∀ I, ‖coeff I G‖ ≤ B) : ‖evalFrame ι x G‖ ≤ B := by
  unfold evalFrame
  exact Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.norm_evalTsum_le hx hB fun I => by rw [coeff_map, hι]; exact h I

end
end FrameEvaluation

namespace FrameEvaluation
section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [CompleteSpace Pf] [Field κ] (F : FrobeniusFiniteFrame p E κ)

lemma memWeightedTate_approxHomTaylor (c : κ) : ResidualIndependence.WeightedTateMembership.MemWeightedTate 1 (1 / 2) (F.alT c) :=
  (ResidualIndependence.WeightedTateMembership.isWeightedRestricted_iff_memWeightedTate 1 (1 / 2) _).1 (F.alT_in 1 (1 / 2) le_rfl (by norm_num) (by norm_num) (by simpa using F.ρ_lt) c)

lemma memWeightedTate_frameLinearForms (q : Fin F.m ⊕ Fin F.M1) : ResidualIndependence.WeightedTateMembership.MemWeightedTate 1 (1 / 2) (frameLinearForms F.M F.a q) :=
  Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.memWeightedTate_frameLinearForms zero_le_one (by norm_num) _ _ q

lemma memWeightedTate_eval₂_frameLinearForms (P : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    ResidualIndependence.WeightedTateMembership.MemWeightedTate 1 (1 / 2) (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂_C]; exact memWeightedTate_approxHomTaylor F c
  | add P Q hP hQ => rw [MvPolynomial.eval₂_add]; exact hP.add zero_le_one (by norm_num) hQ
  | mul_X P q hP =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hP.mul zero_le_one (by norm_num) (memWeightedTate_frameLinearForms F q)

omit [CompleteSpace Pf] in
lemma isRestricted_restrictYZero_of_memWeightedTate {f : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (hf : ResidualIndependence.WeightedTateMembership.MemWeightedTate 1 (1 / 2) f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero f) :=
  Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.WeightedTateMembership.isRestricted_restrictYZero_of_memWeightedTate le_rfl hf

omit [IsUltrametricDist E] in
lemma restrictYZero_zero {m M1 : ℕ} : restrictYZero (0 : MvPowerSeries (Fin m ⊕ Fin M1) E) = 0 := by
  ext J; rfl

omit [IsUltrametricDist E] in
lemma restrictYZero_C {m M1 : ℕ} (c : E) : restrictYZero (C c : MvPowerSeries (Fin m ⊕ Fin M1) E) = C c := by
  classical
  ext J
  rw [ResidualIndependence.WeightedTateMembership.coeff_restrictYZero, coeff_C, coeff_C]
  by_cases hJ : J = 0
  · subst hJ; simp [ResidualIndependence.WeightedTateMembership.inlMultiIndex]
  · have : ResidualIndependence.WeightedTateMembership.inlMultiIndex (M1 := M1) J ≠ 0 := fun h =>
      hJ (ResidualIndependence.WeightedTateMembership.inlMultiIndex_injective (h.trans (by simp [ResidualIndependence.WeightedTateMembership.inlMultiIndex])))
    rw [if_neg hJ, if_neg this]

omit [IsUltrametricDist E] in
lemma restrictYZero_X_inr {m M1 : ℕ} (r : Fin M1) : restrictYZero (X (Sum.inr r) : MvPowerSeries (Fin m ⊕ Fin M1) E) = 0 := by
  classical
  ext J
  rw [ResidualIndependence.WeightedTateMembership.coeff_restrictYZero, coeff_X, if_neg]
  · rfl
  · intro h
    have := congrArg (fun I : Fin m ⊕ Fin M1 →₀ ℕ => I (Sum.inr r)) h
    simp [ResidualIndependence.WeightedTateMembership.inlMultiIndex_apply_inr] at this

omit [IsUltrametricDist E] in
lemma restrictYZero_frameCoordInl {m M1 : ℕ} (l : Fin m) : restrictYZero (frameCoordInl (E := E) (M1 := M1) l) = frameCoord l := by
  unfold frameCoordInl frameCoord; split_ifs
  · exact ResidualIndependence.WeightedTateMembership.restrictYZero_one
  · exact ResidualIndependence.WeightedTateMembership.restrictYZero_X_inl l

omit [IsUltrametricDist E] in
lemma isRestricted_X {m : ℕ} (l : Fin m) : Desingularization.NonarchimedeanAnalysis.IsRestricted (X l : MvPowerSeries (Fin m) E) := by
  classical
  intro δ hδ
  apply (Set.finite_singleton (Finsupp.single l 1)).subset
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI
  by_contra h
  rw [coeff_X, if_neg (by simpa using h), norm_zero] at hI; linarith

lemma isRestricted_frameCoord {m : ℕ} (l : Fin m) : Desingularization.NonarchimedeanAnalysis.IsRestricted (frameCoord (H := E) l) := by
  unfold frameCoord; split_ifs
  · exact ResidualIndependence.WeightedTateMembership.isRestricted_one
  · exact isRestricted_X l

variable (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin F.m → Pf) (hx : ∀ l, ‖x l‖ ≤ 1)
include hι hx

noncomputable def coeffEvalHom : κ →+* Pf where
  toFun c := evalFrame ι x (restrictYZero (F.alT c))
  map_one' := by
    simp only [map_one, ResidualIndependence.WeightedTateMembership.restrictYZero_one]
    unfold evalFrame; rw [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one x
  map_mul' c d := by
    simp only [map_mul, ResidualIndependence.WeightedTateMembership.restrictYZero_mul]
    exact evalFrame_mul ι hι x hx (isRestricted_restrictYZero_of_memWeightedTate F (memWeightedTate_approxHomTaylor F c)) (isRestricted_restrictYZero_of_memWeightedTate F (memWeightedTate_approxHomTaylor F d))
  map_zero' := by
    simp only [map_zero, restrictYZero_zero]
    unfold evalFrame; rw [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero x
  map_add' c d := by
    simp only [map_add, ResidualIndependence.WeightedTateMembership.restrictYZero_add]
    exact evalFrame_add ι hι x hx (isRestricted_restrictYZero_of_memWeightedTate F (memWeightedTate_approxHomTaylor F c)) (isRestricted_restrictYZero_of_memWeightedTate F (memWeightedTate_approxHomTaylor F d))

lemma coeffEvalHom_apply (c : κ) : coeffEvalHom F ι hι x hx c = evalFrame ι x (restrictYZero (F.alT c)) := rfl

lemma evalFrame_eval₂_frameLinearForms (P : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    evalFrame ι x (restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) P)) =
      MvPolynomial.eval₂ (coeffEvalHom F ι hι x hx) (fun q => evalFrame ι x (restrictYZero (frameLinearForms F.M F.a q))) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]; rfl
  | add P Q hP hQ =>
    rw [MvPolynomial.eval₂_add, ResidualIndependence.WeightedTateMembership.restrictYZero_add,
      evalFrame_add ι hι x hx (isRestricted_restrictYZero_of_memWeightedTate F (memWeightedTate_eval₂_frameLinearForms F P)) (isRestricted_restrictYZero_of_memWeightedTate F (memWeightedTate_eval₂_frameLinearForms F Q)), hP, hQ, MvPolynomial.eval₂_add]
  | mul_X P q hP =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ResidualIndependence.WeightedTateMembership.restrictYZero_mul,
      evalFrame_mul ι hι x hx (isRestricted_restrictYZero_of_memWeightedTate F (memWeightedTate_eval₂_frameLinearForms F P)) (isRestricted_restrictYZero_of_memWeightedTate F (memWeightedTate_frameLinearForms F q)), hP, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X]

lemma evalFrame_sum_C_mul_frameCoord (hx0 : x ⟨0, F.m_pos⟩ = 1) (c : Fin F.m → E) :
    evalFrame ι x (∑ l', C (c l') * frameCoord (H := E) l') = ∑ l', ι (c l') * x l' := by
  rw [evalFrame_sum ι hι x hx _ _ fun l' _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l')]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [evalFrame_mul ι hι x hx (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l'), evalFrame_C]
  congr 1
  unfold evalFrame frameCoord; split_ifs with h
  · have : l' = ⟨0, F.m_pos⟩ := Fin.ext h
    rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one, this, hx0]
  · rw [map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

lemma evalFrame_restrictYZero_frameLinearForms_inl (hx0 : x ⟨0, F.m_pos⟩ = 1) (l : Fin F.m) :
    evalFrame ι x (restrictYZero (frameLinearForms F.M F.a (Sum.inl l))) = ∑ l', ι (F.M⁻¹ l l') * x l' := by
  have : restrictYZero (frameLinearForms F.M F.a (Sum.inl l)) = ∑ l', C (F.M⁻¹ l l') * frameCoord (H := E) l' := by
    show restrictYZero (∑ l', C (F.M⁻¹ l l') * frameCoordInl l') = _
    rw [ResidualIndependence.WeightedTateMembership.restrictYZero_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [ResidualIndependence.WeightedTateMembership.restrictYZero_mul, restrictYZero_C, restrictYZero_frameCoordInl]
  rw [this, evalFrame_sum_C_mul_frameCoord F ι hι x hx hx0]

lemma evalFrame_restrictYZero_frameLinearForms_inr (r : Fin F.M1) :
    evalFrame ι x (restrictYZero (frameLinearForms F.M F.a (Sum.inr r))) = ∑ l, ι (F.a r l) * evalFrame ι x (restrictYZero (frameLinearForms F.M F.a (Sum.inl l))) := by
  have : restrictYZero (frameLinearForms F.M F.a (Sum.inr r)) = ∑ l, C (F.a r l) * restrictYZero (frameLinearForms F.M F.a (Sum.inl l)) := by
    show restrictYZero (X (Sum.inr r) + ∑ l, C (F.a r l) * frameLinearForms F.M F.a (Sum.inl l)) = _
    rw [ResidualIndependence.WeightedTateMembership.restrictYZero_add, restrictYZero_X_inr, zero_add, ResidualIndependence.WeightedTateMembership.restrictYZero_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ResidualIndependence.WeightedTateMembership.restrictYZero_mul, restrictYZero_C]
  rw [this, evalFrame_sum ι hι x hx _ _ fun l _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _)
    (isRestricted_restrictYZero_of_memWeightedTate F (memWeightedTate_frameLinearForms F _))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [evalFrame_mul ι hι x hx (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_restrictYZero_of_memWeightedTate F (memWeightedTate_frameLinearForms F _)), evalFrame_C]

end
end FrameEvaluation

namespace FrameEvaluation
section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [Algebra k P] [IsUltrametricDist P] {η : K →ₐ[k] P} {n n' j : ℕ} {v : Valuation K ℝ≥0} {G : Ground p K v}
  {T : GroundSetting p η n n' j G} (F : CoeffFrame T) (Δ : FrameDatum F)

lemma norm_subtype_coeffField (y : T.K') : ‖T.K'.subtype y‖ = ‖y‖ := rfl

lemma norm_values_le_one (l : Fin Δ.Fr.m) : ‖F.x (Fin.cast Δ.em l)‖ ≤ 1 := F.x_le _

lemma values_zero_eq_one : F.x (Fin.cast Δ.em ⟨0, Δ.Fr.m_pos⟩) = 1 := by
  obtain ⟨a0, ha0, hh0⟩ := F.one
  have hl0 : Fin.cast Δ.em ⟨0, Δ.Fr.m_pos⟩ = a0 := Fin.ext (by simp [ha0])
  rw [hl0, F.x_eq, Finset.sum_eq_single a0]
  · rw [hh0, map_one, mul_one, ← hl0, ← Δ.M_eq, Δ.Fr.M00]; rfl
  · intro l _ hl
    rw [F.tri a0 l (by
      rw [Fin.lt_def, ha0]; exact Nat.pos_of_ne_zero fun h => hl (Fin.ext (by rw [h, ha0]))), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma values_eq_sum_matrix_mul_generators (l : Fin Δ.Fr.m) : F.x (Fin.cast Δ.em l) =
    ∑ l'' : Fin Δ.Fr.m, ((Δ.Fr.M l l'' : T.K') : P) * η (F.h (Fin.cast Δ.em l'')) := by
  rw [F.x_eq]
  refine Fintype.sum_equiv (finCongr Δ.em.symm) _ _ fun a => ?_
  have h1 : Fin.cast Δ.em ((finCongr Δ.em.symm) a) = a := Fin.ext rfl
  rw [Δ.M_eq, h1]

lemma isUnit_det_matrix : IsUnit Δ.Fr.M.det := by
  rw [Matrix.det_of_isLowerTriangular Δ.Fr.M (fun i j h => Δ.Fr.tri i j h)]
  exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => (Δ.Fr.diag a).2)

def generatorValue (q : Fin Δ.Fr.m ⊕ Fin Δ.Fr.M1) : K := Sum.elim F.h F.h1 (Sum.map (Fin.cast Δ.em) (Fin.cast Δ.M1_eq) q)

variable [CompleteSpace P]

lemma evalFrame_frameLinearForms_inl_eq_generators (l : Fin Δ.Fr.m) :
    evalFrame T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (restrictYZero (frameLinearForms Δ.Fr.M Δ.Fr.a (Sum.inl l))) =
      η (F.h (Fin.cast Δ.em l)) := by
  rw [evalFrame_restrictYZero_frameLinearForms_inl Δ.Fr T.K'.subtype norm_subtype_coeffField _ (norm_values_le_one F Δ) (values_zero_eq_one F Δ)]
  simp_rw [values_eq_sum_matrix_mul_generators F Δ, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have hinv := Matrix.nonsing_inv_mul Δ.Fr.M (isUnit_det_matrix F Δ)
  have hc : ∀ l'', ∑ l', T.K'.subtype (Δ.Fr.M⁻¹ l l') * ((Δ.Fr.M l' l'' : T.K') : P) =
      if l = l'' then 1 else 0 := by
    intro l''
    have := congrArg (fun N : Matrix (Fin Δ.Fr.m) (Fin Δ.Fr.m) T.K' => ((N l l'' : T.K') : P)) hinv
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    calc _ = ((∑ l', Δ.Fr.M⁻¹ l l' * Δ.Fr.M l' l'' : T.K') : P) := by push_cast; rfl
      _ = _ := by rw [this]; split_ifs <;> rfl
  simp_rw [← Finset.sum_mul, hc]
  simp

lemma evalFrame_frameLinearForms_eq_generatorValue (q : Fin Δ.Fr.m ⊕ Fin Δ.Fr.M1) :
    evalFrame T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (restrictYZero (frameLinearForms Δ.Fr.M Δ.Fr.a q)) = η (generatorValue F Δ q) := by
  cases q with
  | inl l => exact evalFrame_frameLinearForms_inl_eq_generators F Δ l
  | inr r =>
    rw [evalFrame_restrictYZero_frameLinearForms_inr Δ.Fr T.K'.subtype norm_subtype_coeffField _ (norm_values_le_one F Δ)]
    simp_rw [evalFrame_frameLinearForms_inl_eq_generators F Δ]
    show _ = η (F.h1 (Fin.cast Δ.M1_eq r))
    rw [F.a_eq]
    refine (Fintype.sum_equiv (finCongr Δ.em) _ _ fun l => ?_)
    rw [show T.K'.subtype (Δ.Fr.a r l) = ((Δ.Fr.a r l : T.K') : P) from rfl, Δ.a_eq]; rfl

end
end FrameEvaluation

namespace FrameEvaluation
section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [Algebra k P] [IsUltrametricDist P] [CompleteSpace P] {η : K →ₐ[k] P} {n n' j : ℕ} {v : Valuation K ℝ≥0}
  {G : Ground p K v} {T : GroundSetting p η n n' j G} (F : CoeffFrame T) (Δ : FrameDatum F)

lemma coeffEvalHom_eq_apply_coe [CharP K p] [CharP P p] (c : T.an.kst) :
    coeffEvalHom Δ.Fr T.K'.subtype norm_subtype_coeffField (fun l => F.x (Fin.cast Δ.em l)) (norm_values_le_one F Δ) c = η (c : K) := by
  have : CharP T.an.kst p := RingHom.charP T.an.kst.subtype Subtype.val_injective p
  set ψ := coeffEvalHom Δ.Fr T.K'.subtype norm_subtype_coeffField (fun l => F.x (Fin.cast Δ.em l)) (norm_values_le_one F Δ) with hψdef
  let φ : T.an.kst →+* P := η.toRingHom.comp T.an.kst.subtype
  obtain ⟨r, hr1, hr⟩ := Δ.Fr.alT_cong 1 0 le_rfl le_rfl zero_lt_one (by simpa using Δ.Fr.ρ_lt)
  let ρ : NNReal := ⟨max (max T.an.ρ0 r) 0, le_max_right _ _⟩
  have hρ : ρ < 1 := by
    rw [← NNReal.coe_lt_coe]
    exact max_lt (max_lt T.an.ρ0_lt hr1) one_pos
  have hadd : ∀ a b : P, ‖a + b‖₊ ≤ max ‖a‖₊ ‖b‖₊ := fun a b => by
    rw [← NNReal.coe_le_coe, NNReal.coe_max]
    simpa using IsUltrametricDist.norm_add_le_max a b
  have hφ : ∀ g, ‖φ g‖₊ ≤ 1 := fun g => by
    rw [← NNReal.coe_le_coe]
    show ‖η.toRingHom (g : K)‖ ≤ 1
    by_cases hg : (g : K) = 0
    · rw [hg, map_zero, norm_zero]; exact zero_le_one
    · rw [T.an.triv _ g.2 hg]
  have hψ : ∀ g, ‖ψ g‖₊ ≤ 1 := fun g => by
    rw [← NNReal.coe_le_coe]
    refine norm_evalFrame_le T.K'.subtype norm_subtype_coeffField _ (norm_values_le_one F Δ) zero_le_one fun J => ?_
    rw [ResidualIndependence.WeightedTateMembership.coeff_restrictYZero]
    exact Δ.Fr.alT_le g _
  have hd : ∀ g, ‖φ g - ψ g‖₊ ≤ ρ := fun g => by
    rw [← NNReal.coe_le_coe]
    show ‖η.toRingHom (g : K) - ψ g‖ ≤ max (max T.an.ρ0 r) 0
    have h1 : ‖η.toRingHom (g : K) - ((Δ.Fr.al g : T.K') : P)‖ ≤ T.an.ρ0 := by
      rw [Δ.al_eq]; exact T.an.al_lnk g
    have h2 : ‖((Δ.Fr.al g : T.K') : P) - ψ g‖ ≤ max r 0 := by
      rw [← norm_neg, neg_sub, hψdef, coeffEvalHom_apply]
      have e1 : ((Δ.Fr.al g : T.K') : P) = evalFrame T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (C (Δ.Fr.al g)) :=
        (evalFrame_C T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (Δ.Fr.al g)).symm
      rw [e1, ← evalFrame_sub T.K'.subtype norm_subtype_coeffField _ (norm_values_le_one F Δ) (isRestricted_restrictYZero_of_memWeightedTate _ (memWeightedTate_approxHomTaylor _ g)) (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _),
        ← restrictYZero_C (M1 := Δ.Fr.M1), ← ResidualIndependence.WeightedTateMembership.restrictYZero_sub]
      refine norm_evalFrame_le T.K'.subtype norm_subtype_coeffField _ (norm_values_le_one F Δ) (le_max_right _ _) fun J => ?_
      rw [ResidualIndependence.WeightedTateMembership.coeff_restrictYZero]
      have := hr g (ResidualIndependence.WeightedTateMembership.inlMultiIndex J)
      change ‖_‖ * 1 ^ ResidualIndependence.WeightedTateMembership.degreeX (ResidualIndependence.WeightedTateMembership.inlMultiIndex J) * 0 ^ ResidualIndependence.WeightedTateMembership.degreeY (ResidualIndependence.WeightedTateMembership.inlMultiIndex J) ≤ r at this
      rw [one_pow, mul_one, ResidualIndependence.WeightedTateMembership.degreeY_inlMultiIndex, pow_zero, mul_one] at this
      exact this.trans (le_max_left _ _)
    calc ‖η.toRingHom (g : K) - ψ g‖
        = ‖(η.toRingHom (g : K) - ((Δ.Fr.al g : T.K') : P)) + (((Δ.Fr.al g : T.K') : P) - ψ g)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ max ‖η.toRingHom (g : K) - ((Δ.Fr.al g : T.K') : P)‖ ‖((Δ.Fr.al g : T.K') : P) - ψ g‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max (max T.an.ρ0 r) 0 := by
          refine max_le (h1.trans ((le_max_left _ _).trans (le_max_left _ _))) (h2.trans (max_le ?_ ?_))
          · exact (le_max_right _ _).trans (le_max_left _ _)
          · exact le_max_right _ _
  have hag : ∀ i, φ (Sum.elim Δ.Fr.s0 Δ.Fr.ss i) = ψ (Sum.elim Δ.Fr.s0 Δ.Fr.ss i) := by
    intro i
    cases i with
    | inl i =>
      have hs : Δ.Fr.s0 i = T.an.s0 (Fin.cast Δ.e0_eq i) := by
        have := Δ.s0_eq (Fin.cast Δ.e0_eq i)
        rwa [show Fin.cast Δ.e0_eq.symm (Fin.cast Δ.e0_eq i) = i from Fin.ext rfl] at this
      show η.toRingHom (Δ.Fr.s0 i : K) = ψ (Δ.Fr.s0 i)
      rw [hψdef, coeffEvalHom_apply, Δ.Fr.alT_s0, restrictYZero_C, evalFrame_C]
      show _ = ((Δ.Fr.al (Δ.Fr.s0 i) : T.K') : P)
      rw [Δ.al_eq, hs, T.an.al_s0]
    | inr b =>
      have hs : Δ.Fr.ss b = T.an.ss (Fin.cast Δ.e''_eq b) := by
        have := Δ.ss_eq (Fin.cast Δ.e''_eq b)
        rwa [show Fin.cast Δ.e''_eq.symm (Fin.cast Δ.e''_eq b) = b from Fin.ext rfl] at this
      show η.toRingHom (Δ.Fr.ss b : K) = ψ (Δ.Fr.ss b)
      rw [hψdef, coeffEvalHom_apply, Δ.Fr.alT_ss, evalFrame_frameLinearForms_eq_generatorValue F Δ, generatorValue, Δ.ss_idx, hs]
      rfl
  have key := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.ringHomEqOfUltrametricNormCloseOnPBasis p T.an.kst P (Sum.elim Δ.Fr.s0 Δ.Fr.ss) Δ.Fr.pbst (fun y => ‖y‖₊)
    hadd (fun a b => (nnnorm_mul a b).le) (fun a => (nnnorm_pow a p).le) (fun a h => nnnorm_eq_zero.1 h)
    φ ψ ρ hρ hφ hψ hd hag
  exact (RingHom.congr_fun key c).symm

end
end FrameEvaluation

namespace FrameEvaluation
section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [Algebra k P] [IsUltrametricDist P] [CompleteSpace P] {η : K →ₐ[k] P} {n n' j : ℕ} {v : Valuation K ℝ≥0}
  {G : Ground p K v} {T : GroundSetting p η n n' j G} (F : CoeffFrame T) (Δ : FrameDatum F)

lemma isRestricted_relationsAtZero (i : Fin Δ.Fr.nf) : Desingularization.NonarchimedeanAnalysis.IsRestricted (Δ.Fr.relationsAtZero i) :=
  isRestricted_restrictYZero_of_memWeightedTate Δ.Fr (memWeightedTate_eval₂_frameLinearForms Δ.Fr (Δ.Fr.f i))

omit [CompleteSpace P] in
lemma eval₂_generatorValue_residueRelations (i : Fin Δ.Fr.nf) : MvPolynomial.eval₂ T.an.kst.subtype (generatorValue F Δ) (Δ.Fr.f i) = 0 := by
  rw [Δ.f_eq, MvPolynomial.eval₂_rename]
  have h3 : generatorValue F Δ ∘ Sum.map (Fin.cast Δ.em.symm) (Fin.cast Δ.M1_eq.symm) = Sum.elim F.h F.h1 := by
    funext q
    cases q with
    | inl a => show F.h (Fin.cast Δ.em (Fin.cast Δ.em.symm a)) = F.h a; rfl
    | inr r => show F.h1 (Fin.cast Δ.M1_eq (Fin.cast Δ.M1_eq.symm r)) = F.h1 r; rfl
  rw [h3, (F.f_ker _).2 (Ideal.subset_span ⟨_, rfl⟩)]

lemma evalFrame_eval₂_eq_map_eval₂_generatorValue [CharP K p] [CharP P p] (Q : MvPolynomial (Fin Δ.Fr.m ⊕ Fin Δ.Fr.M1) T.an.kst) :
    evalFrame T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (restrictYZero (MvPolynomial.eval₂ Δ.Fr.alT (frameLinearForms Δ.Fr.M Δ.Fr.a) Q)) =
      η (MvPolynomial.eval₂ T.an.kst.subtype (generatorValue F Δ) Q) := by
  rw [evalFrame_eval₂_frameLinearForms Δ.Fr T.K'.subtype norm_subtype_coeffField _ (norm_values_le_one F Δ)]
  have h1 : coeffEvalHom Δ.Fr T.K'.subtype norm_subtype_coeffField (fun l => F.x (Fin.cast Δ.em l)) (norm_values_le_one F Δ) =
      η.toRingHom.comp T.an.kst.subtype := RingHom.ext (coeffEvalHom_eq_apply_coe F Δ)
  have h2 : (fun q => evalFrame T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (restrictYZero (frameLinearForms Δ.Fr.M Δ.Fr.a q))) =
      η.toRingHom ∘ generatorValue F Δ := funext (evalFrame_frameLinearForms_eq_generatorValue F Δ)
  rw [h1, h2, ← MvPolynomial.eval₂_comp_left]
  rfl

lemma evalFrame_relationsAtZero [CharP K p] [CharP P p] (i : Fin Δ.Fr.nf) :
    evalFrame T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (Δ.Fr.relationsAtZero i) = 0 := by
  show evalFrame T.K'.subtype (fun l => F.x (Fin.cast Δ.em l))
    (restrictYZero (MvPolynomial.eval₂ Δ.Fr.alT (frameLinearForms Δ.Fr.M Δ.Fr.a) (Δ.Fr.f i))) = 0
  rw [evalFrame_eval₂_eq_map_eval₂_generatorValue F Δ, eval₂_generatorValue_residueRelations F Δ, map_zero]

lemma evalFrame_X_values (l : Fin Δ.Fr.m) :
    evalFrame T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (X l) = F.x (Fin.cast Δ.em l) := by
  unfold evalFrame; rw [map_X]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X _ l

lemma evalFrame_eq_zero_of_memIdealRelationsAtZeroWithUnit [CharP K p] [CharP P p] (G' : MvPowerSeries (Fin Δ.Fr.m) T.K') (hG : Δ.Fr.MemIdealRelationsAtZeroWithUnit G') :
    evalFrame T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) G' = 0 := by
  obtain ⟨q, q0, hq, hq0, rfl⟩ := hG
  have hX : Desingularization.NonarchimedeanAnalysis.IsRestricted (X ⟨0, Δ.Fr.m_pos⟩ - 1 : MvPowerSeries (Fin Δ.Fr.m) T.K') :=
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sub (isRestricted_X _) ResidualIndependence.WeightedTateMembership.isRestricted_one
  have hterm : ∀ i ∈ Finset.univ, Desingularization.NonarchimedeanAnalysis.IsRestricted (q i * Δ.Fr.relationsAtZero i) := fun i _ =>
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (hq i) (isRestricted_relationsAtZero F Δ i)
  rw [evalFrame_add T.K'.subtype norm_subtype_coeffField _ (norm_values_le_one F Δ) (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sum _ _ hterm)
      (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul hq0 hX), evalFrame_sum T.K'.subtype norm_subtype_coeffField _ (norm_values_le_one F Δ) _ _ hterm,
    evalFrame_mul T.K'.subtype norm_subtype_coeffField _ (norm_values_le_one F Δ) hq0 hX,
    evalFrame_sub T.K'.subtype norm_subtype_coeffField _ (norm_values_le_one F Δ) (isRestricted_X _) ResidualIndependence.WeightedTateMembership.isRestricted_one, evalFrame_X_values, values_zero_eq_one F Δ]
  have h1 : evalFrame T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (1 : MvPowerSeries (Fin Δ.Fr.m) T.K') = 1 := by
    unfold evalFrame; rw [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one _
  rw [h1, sub_self, mul_zero, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [evalFrame_mul T.K'.subtype norm_subtype_coeffField _ (norm_values_le_one F Δ) (hq i) (isRestricted_relationsAtZero F Δ i), evalFrame_relationsAtZero F Δ i, mul_zero]

omit [CompleteSpace P] in
lemma isFrameValues_values : IsFrameValues p Δ.Fr T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) := by
  refine ⟨values_zero_eq_one F Δ, norm_values_le_one F Δ, fun b l => ?_⟩
  have h := F.orth (fun a => ((b (Fin.cast Δ.em.symm a) : T.K') : P)) (fun a => (b _).2) (Fin.cast Δ.em l)
  have hc : Fin.cast Δ.em.symm (Fin.cast Δ.em l) = l := Fin.ext rfl
  simp only [hc] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Fintype.sum_equiv (finCongr Δ.em.symm) _ _ fun a => ?_
  have h1 : Fin.cast Δ.em ((finCongr Δ.em.symm) a) = a := Fin.ext rfl
  show _ = ((b (Fin.cast Δ.em.symm a) : T.K') : P) * F.x (Fin.cast Δ.em ((finCongr Δ.em.symm) a))
  rw [h1]

end
end FrameEvaluation

def IsPIndependentOfEqLengthLtDim : Prop := ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ n _ j _} s _ Y => j = s → j < n →
  ∀ (F : CoeffFrame Y.T.toGroundSetting) (Δ : FrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall →
    IsPIndependentOverRestrictedValues p Δ.Fr Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l))

theorem relationGapHypotheses_of_isPIndependentOfEqLengthLtDim [CharP k p] (hI : IsPIndependentOfEqLengthLtDim k p) : RelationGapHypotheses k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hjs hjn F Δ hO
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  exact ⟨FrameEvaluation.isFrameValues_values F Δ, hI K P v G η n t s e' j hj hη hFr hsj Y hjs hjn F Δ hO,
    fun i => FrameEvaluation.evalFrame_relationsAtZero F Δ i, fun G' hG' => ⟨Δ.normal G' hG', FrameEvaluation.evalFrame_eq_zero_of_memIdealRelationsAtZeroWithUnit F Δ G'⟩⟩

namespace FrameEvaluation
section
open Desingularization.LogResolution.PBasisDegree.PDegree

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [Algebra k P] [IsUltrametricDist P] {η : K →ₐ[k] P} {n n' j : ℕ} {v : Valuation K ℝ≥0}
  {G : Ground p K v}

def evalTransitionPoly {T : GroundSetting p η n n' j G} (F : CoeffFrame T) (Δ : FrameDatum F) (b : Fin Δ.Fr.mτ) : K :=
  MvPolynomial.eval₂ T.an.kst.subtype (generatorValue F Δ) (Δ.Fr.Tpol b)

lemma isPBasis_sum_elim_evalTransitionPoly [CharP K p] {T : GroundSetting p η n n' j G} (F : CoeffFrame T) (Δ : FrameDatum F) {t : Fin n → K} (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim T.tb (evalTransitionPoly F Δ)) := by
  set S := pCombinationSubring p (Sum.elim T.tb (evalTransitionPoly F Δ)) with hS
  let ev := MvPolynomial.eval₂Hom T.an.kst.subtype (generatorValue F Δ)
  have hker : Ideal.span (Set.range Δ.Fr.f) ≤ RingHom.ker ev :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact eval₂_generatorValue_residueRelations F Δ i)
  have hgen : ∀ Q : MvPolynomial (Fin Δ.Fr.m ⊕ Fin Δ.Fr.M1) T.an.kst, ev Q ∈ S := by
    intro Q
    obtain ⟨c, hc⟩ := Δ.Fr.pbA Q
    have h0 := hker hc
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h0
    rw [h0, map_sum]
    refine S.sum_mem fun I _ => ?_
    rw [map_sum]
    refine S.sum_mem fun J _ => ?_
    simp only [map_mul, map_pow, map_prod]
    refine S.mul_mem (S.mul_mem (S.prod_mem fun i _ => S.pow_mem ?_ _) (S.prod_mem fun b _ => S.pow_mem ?_ _))
      (pow_mem_pCombinations p _ _)
    · have : ev (MvPolynomial.X (Sum.inr (Δ.Fr.tIdx i))) = T.tb (Fin.cast (by rw [Δ.nt_eq, T.l_eqj]) i) := by
        show MvPolynomial.eval₂ _ _ (MvPolynomial.X _) = _
        rw [MvPolynomial.eval₂_X]; exact Δ.t_idx i
      rw [this]; exact apply_mem_pCombinations p _ (Sum.inl _)
    · exact apply_mem_pCombinations p _ (Sum.inr b)
  have hA : ∀ g ∈ F.Aring, g ∈ S := by
    rw [F.Aring_eq]
    intro g hg
    refine (Subring.closure_le.2 ?_) hg
    rintro g ((hg | ⟨l, rfl⟩) | ⟨r, rfl⟩)
    · have := hgen (MvPolynomial.C ⟨g, hg⟩)
      simpa [ev] using this
    · have := hgen (MvPolynomial.X (Sum.inl (Fin.cast Δ.em.symm l)))
      simpa [ev, generatorValue] using this
    · have := hgen (MvPolynomial.X (Sum.inr (Fin.cast Δ.M1_eq.symm r)))
      simpa [ev, generatorValue] using this
  have hall : ∀ g : K, g ∈ pCombinations p (Sum.elim T.tb (evalTransitionPoly F Δ)) := by
    intro g
    obtain ⟨c, hc, d, hd, hd0, rfl⟩ := F.frac g
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have e : c / d = c * d ^ (p - 1) * (d⁻¹) ^ p := by
      obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel, inv_pow, pow_succ]
      field_simp
    rw [e]
    exact S.mul_mem (S.mul_mem (hA c hc) (S.pow_mem (hA d hd) _)) (pow_mem_pCombinations p _ _)
  refine (isPBasis_iff p _).2 ⟨hall, (linearIndependent_pMonomial_iff p _).1 (linearIndependent_of_top_le_span_of_card_eq_finrank
    ((top_le_span_pMonomial_iff p _).2 hall) ?_)⟩
  have := (finrank_frobeniusFieldRange_of_isPBasis p t ht).2
  rw [this, Fintype.card_fun]
  simp only [Fintype.card_fin, Fintype.card_sum]
  have hmt := Δ.mt_eq
  have hl := T.l_eqj
  congr 1
  omega

end
end FrameEvaluation

namespace FrameEvaluation
section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [Algebra k P] [IsUltrametricDist P] {η : K →ₐ[k] P} {n n' j : ℕ} {v : Valuation K ℝ≥0}
  {G : Ground p K v}

lemma exists_isGaussVariables_mem_closure [CharP P p] {m : ℕ} (T : HullSetting p η n n' j m G) :
    ∃ w : Fin m → P, (∀ l, w l ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η)) ∧ IsGaussVariables T.K' w := by
  obtain ⟨hadd, hiso, hK', -, -⟩ := TaylorRestriction.taylorRestriction_spec T
  let resH : T.KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P :=
    { toFun := T.taylorRestriction
      map_one' := by rw [hK' 1 T.K'.one_mem]; exact map_one C
      map_mul' := fun x y => (hadd x y).2
      map_zero' := by rw [hK' 0 T.K'.zero_mem]; exact map_zero C
      map_add' := fun x y => (hadd x y).1 }
  have hresH : ∀ x, resH x = T.taylorRestriction x := fun _ => rfl
  have hres_eta : ∀ h : K, T.taylorRestriction ⟨η h, T.L_le h⟩ = T.H.ex ⟨h, trivial⟩ := fun h => T.lift_L h
  obtain ⟨y, hy, hGauss⟩ := T.indep
  have hrep : ∀ l, ∃ (nl : ℕ) (f : Fin nl → T.K') (hh : Fin nl → K),
      y l = ∑ i, (f i : P) • T.H.ex ⟨hh i, trivial⟩ := by
    intro l
    obtain ⟨nl, f, gg, hsum⟩ := Submodule.mem_span_set'.1 (hy l).1
    choose hh' hhh using fun i => (gg i).2
    refine ⟨nl, f, fun i => (hh' i : K), ?_⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hhh i]; rfl
  choose nl f hh hyrep using hrep
  let YK : Fin m → T.KK := fun l =>
    ∑ i, (⟨(f l i : P), T.le₂ (f l i).2⟩ : T.KK) * ⟨η (hh l i), T.L_le _⟩
  have hresY : ∀ l, resH (YK l) = y l := by
    intro l
    rw [map_sum, hyrep l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hresH, hresH, hK' _ (f l i).2, hres_eta, MvPowerSeries.smul_eq_C_mul]
  have hcoe : ∀ l, ((YK l : T.KK) : P) = ∑ i, (f l i : P) * η (hh l i) := by
    intro l; simp only [YK]; push_cast; rfl
  refine ⟨fun l => (YK l : P), fun l => ?_, ⟨fun l => ?_, fun Gp hGp I => ?_⟩⟩
  · show ((YK l : T.KK) : P) ∈ _
    rw [hcoe]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (Subring.subset_closure (Or.inl (f l i).2))
      (Subring.subset_closure (Or.inr ⟨_, rfl⟩))
  · show ‖YK l‖ ≤ 1
    rw [← (hiso (YK l)).2.2, ← hresH, hresY]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hy l).2
  · classical
    let z : T.KK := ∑ d ∈ Gp.support, (⟨Gp.coeff d, T.le₂ (hGp d)⟩ : T.KK) * ∏ i ∈ d.support, YK i ^ d i
    have hz : ((z : T.KK) : P) = MvPolynomial.eval (fun l => (YK l : P)) Gp := by
      rw [MvPolynomial.eval_eq]; simp only [z]; push_cast; rfl
    have hrz : resH z = MvPolynomial.aeval y Gp := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      simp only [z, map_sum, map_mul, map_prod, map_pow, hresY]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hresH, hK' _ (hGp d)]
      rfl
    have h1 := hGauss Gp I
    rw [← hrz, hresH, (hiso z).2.2] at h1
    calc ‖Gp.coeff I‖ ≤ ‖z‖ := h1
      _ = ‖MvPolynomial.eval (fun l => (YK l : P)) Gp‖ := by rw [← hz]; rfl

lemma isGaussVariables_cast {E : Type u} [NormedField E] (K' : Subfield E) {m m' : ℕ} (h : m = m') (w : Fin m → E)
    (hw : IsGaussVariables K' w) : IsGaussVariables K' (fun i : Fin m' => w (Fin.cast h.symm i)) := by
  subst h; simpa using hw

end
end FrameEvaluation

theorem isPIndependentOfEqLengthLtDim_of_isPBasisOfOrthonormal [CharP k p] (hIND : IsPBasisOfOrthonormal.{u} p) : IsPIndependentOfEqLengthLtDim k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hFr hsj Y hjs hjn F Δ hO
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hKc : IsClosed (Y.T.K' : Set P) :=
    (completeSpace_coe_iff_isComplete.mp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.sph)).isClosed
  have hpb := FrameEvaluation.isPBasis_sum_elim_evalTransitionPoly F Δ hFr.pb
  have hxtb : ∀ i, η.toRingHom (Y.T.tb i) ∈ Y.T.K' := fun i => Y.T.B₀_le _ (by
    rw [Y.T.B0_eq]; exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  let D : DenseModelData p Y.T.K' K :=
    { kst := Y.T.an.kst, e0 := Y.T.an.e0, e'' := Y.T.an.e'', s0 := Y.T.an.s0, ss := Y.T.an.ss,
      pbst := Y.T.an.pbst, fg := Y.T.an.fin, l := Y.T.l, m := Δ.Fr.mτ, tb := Y.T.tb, y := FrameEvaluation.evalTransitionPoly F Δ,
      pb := hpb, s0_tb := Y.T.s0_mem, x := η.toRingHom, x_tb := hxtb, al := Y.T.K'.subtype.comp Y.T.an.al,
      al_mem := fun c => (Y.T.an.al c).2, al_le := Y.T.an.al_le, al_s0 := Y.T.an.al_s0, ρ0 := Y.T.an.ρ0,
      ρ0_lt := Y.T.an.ρ0_lt, al_lnk := Y.T.an.al_lnk }
  have hsub : Subring.closure ((Y.T.K' : Set P) ∪ Set.range η) ≤
      (Subfield.closure ((Y.T.K' : Set P) ∪ Set.range D.x)).toSubring :=
    Subring.closure_le.2 fun z hz => Subfield.subset_closure hz
  have hRF : ∀ z ∈ Subring.closure ((Y.T.K' : Set P) ∪ Set.range η), z ∈ D.completedCompositum := fun z hz =>
    subset_closure (hsub hz)
  obtain ⟨w, hwR, hwG⟩ := FrameEvaluation.exists_isGaussVariables_mem_closure Y.T
  have hm : n - j = Δ.Fr.mτ := by have := Δ.mt_eq; omega
  obtain ⟨-, huniq⟩ := hIND P Y.T.K' hKc K D Δ.Fr.u Δ.Fr.opb
    ⟨fun i => w (Fin.cast hm.symm i), fun i => ⟨hRF _ (hwR _), hwG.1 _⟩, FrameEvaluation.isGaussVariables_cast Y.T.K' hm w hwG⟩
  have hsub' : Subring.closure (Set.range Y.T.K'.subtype ∪ Set.range (fun l => F.x (Fin.cast Δ.em l))) ≤
      (Subfield.closure ((Y.T.K' : Set P) ∪ Set.range D.x)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro z (⟨y, rfl⟩ | ⟨l, rfl⟩)
    · exact Subfield.subset_closure (Or.inl y.2)
    · show F.x (Fin.cast Δ.em l) ∈ Subfield.closure ((Y.T.K' : Set P) ∪ Set.range D.x)
      rw [F.x_eq]
      exact Subfield.sum_mem _ fun a _ => Subfield.mul_mem _ (Subfield.subset_closure (Or.inl (F.A_mem _ _)))
        (Subfield.subset_closure (Or.inr ⟨_, rfl⟩))
  intro c _ hsum I J
  have hmem : ∀ I J, evalFrame Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (c I J) ∈ D.completedCompositum := fun I J =>
    closure_mono hsub' (evalFrame_mem_closureAdjoinRange _ _ (c I J))
  have hev : ∀ b, evalFrame Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (restrictYZero (Δ.Fr.extraPBasisSeries b)) =
      η (FrameEvaluation.evalTransitionPoly F Δ b) := fun b => FrameEvaluation.evalFrame_eval₂_eq_map_eval₂_generatorValue F Δ (Δ.Fr.Tpol b)
  have h0 := huniq (fun I J => evalFrame Y.T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) (c I J)) hmem (by
    rw [← hsum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    simp only [hev]
    rfl)
  exact congrFun (congrFun h0 I) J

theorem relationGapHypotheses_of_isPBasisOfOrthonormal [CharP k p] (hIND : IsPBasisOfOrthonormal.{u} p) : RelationGapHypotheses k p :=
  relationGapHypotheses_of_isPIndependentOfEqLengthLtDim k p (isPIndependentOfEqLengthLtDim_of_isPBasisOfOrthonormal k p hIND)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
