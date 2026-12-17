import Desingularization.FunctorialResolution.AdicRegularityDescent.AwayPolynomialMap
import Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.ExtendedCharts
import Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.NormalizedChartLocalization
import Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.NormalizedChartMap
import Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.RegularityDescent
import Desingularization.FunctorialResolution.AdicRegularityDescent.Conditions
import Desingularization.FunctorialResolution.FiniteNormalization.FinitenessOverFiniteType
import Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.BlowupCharts
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.NoetherianCharts.IntegralClosure
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.SncCharts.ChartTransfer.RingEquivalences
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.Descent.FromLaurentLocalization
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
namespace Desingularization.FunctorialResolution.SncCharts.ChartTransfer.PolynomialExtensions
universe u

open IsLocalRing

section

open MvPolynomial

section

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_aeval_comap {R : Type u} [CommRing R] [IsNoetherianRing R] {σ : Type} [Fintype σ] (c : σ → R)
    (p : Ideal R) [p.IsPrime] (t : R)
    (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime (p.comap (MvPolynomial.aeval c : MvPolynomial σ R →ₐ[R] R).toRingHom))
      (Ideal.span {(algebraMap (MvPolynomial σ R)
        (Localization.AtPrime (p.comap (MvPolynomial.aeval c : MvPolynomial σ R →ₐ[R] R).toRingHom))
        (MvPolynomial.C t))}) Fin.elim0) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime p) (Ideal.span {algebraMap R (Localization.AtPrime p) t}) Fin.elim0 := by
  classical
  have : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  let cL : σ → Localization.AtPrime p := fun i => algebraMap R _ (c i)
  let 𝔐 : Ideal (MvPolynomial σ (Localization.AtPrime p)) := (maximalIdeal (Localization.AtPrime p)).comap
    (MvPolynomial.aeval cL : MvPolynomial σ (Localization.AtPrime p) →ₐ[Localization.AtPrime p] _).toRingHom
  have hev : ∀ x : MvPolynomial σ R, MvPolynomial.aeval cL
      (algebraMap (MvPolynomial σ R) (MvPolynomial σ (Localization.AtPrime p)) x) =
        algebraMap R (Localization.AtPrime p) (MvPolynomial.aeval c x) := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, hp, MvPolynomial.aeval_X, cL]; simp
  have hcomap : 𝔐.comap (algebraMap (MvPolynomial σ R) (MvPolynomial σ (Localization.AtPrime p))) =
      p.comap (MvPolynomial.aeval c : MvPolynomial σ R →ₐ[R] R).toRingHom := by
    ext x
    simp only [𝔐, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hev]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff _ p _
  have hAt : IsLocalization.AtPrime (Localization.AtPrime 𝔐)
      (p.comap (MvPolynomial.aeval c : MvPolynomial σ R →ₐ[R] R).toRingHom) := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (p.primeCompl.map (MvPolynomial.C (σ := σ))) (Localization.AtPrime 𝔐) 𝔐
    exact hcomap.symm
  let e := IsLocalization.algEquiv (p.comap (MvPolynomial.aeval c : MvPolynomial σ R →ₐ[R] R).toRingHom).primeCompl
    (Localization.AtPrime (p.comap (MvPolynomial.aeval c : MvPolynomial σ R →ₐ[R] R).toRingHom))
    (Localization.AtPrime 𝔐)
  refine _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.isSimpleNormalCrossing_of_polynomial_localization (Localization.AtPrime p) σ cL (algebraMap R _ t)
    (_root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_ringEquiv e.toRingEquiv _ _ ?_ h)
  show e (algebraMap (MvPolynomial σ R) _ (MvPolynomial.C t)) = _
  rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply (MvPolynomial σ R) (MvPolynomial σ (Localization.AtPrime p))
    (Localization.AtPrime 𝔐), MvPolynomial.algebraMap_def, MvPolynomial.map_C]

end

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_map_congr {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing S] (f : R →+* S) {a b : R} (h : a = b)
    (hx : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing S (Ideal.span {f a}) Fin.elim0) : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing S (Ideal.span {f b}) Fin.elim0 := h ▸ hx

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_localization {P N : Type u} [CommRing P] [CommRing N] [Algebra P N] (x : P)
    [IsLocalization (Submonoid.powers x) N] (Q₃ : Ideal P) [Q₃.IsPrime]
    (hd : Disjoint (Submonoid.powers x : Set P) (Q₃ : Set P)) [hQ : (Q₃.map (algebraMap P N)).IsPrime] (y : P)
    (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime (Q₃.map (algebraMap P N)))
      (Ideal.span {algebraMap N (Localization.AtPrime (Q₃.map (algebraMap P N))) (algebraMap P N y)}) Fin.elim0) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q₃) (Ideal.span {algebraMap P (Localization.AtPrime Q₃) y}) Fin.elim0 := by
  have hAt : IsLocalization.AtPrime (Localization.AtPrime (Q₃.map (algebraMap P N))) Q₃ := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers x) (Localization.AtPrime (Q₃.map (algebraMap P N))) (Q₃.map (algebraMap P N))
    exact (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) _ inferInstance hd).symm
  refine _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_ringEquiv (IsLocalization.algEquiv Q₃.primeCompl
    (Localization.AtPrime (Q₃.map (algebraMap P N))) (Localization.AtPrime Q₃)).toRingEquiv _ _ ?_ h
  show (IsLocalization.algEquiv Q₃.primeCompl
    (Localization.AtPrime (Q₃.map (algebraMap P N))) (Localization.AtPrime Q₃)) _ = _
  rw [← IsScalarTower.algebraMap_apply]
  exact AlgEquiv.commutes _ _

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.hasNormalCrossingsOnNormalizedBlowup_of_polynomialExtension (k : Type u) [Field k] [PerfectField k] (A₁ : Type u) [CommRing A₁] [IsDomain A₁]
    [IsNoetherianRing A₁] [Algebra k A₁] [Algebra.FiniteType k A₁] (c : ℕ) (σZ : Type) [Fintype σZ]
    (s : MvPolynomial σZ k) (hz : ∃ z₀ : σZ → k, MvPolynomial.eval z₀ s ≠ 0) (TA : A₁) (JFF : Ideal A₁)
    (H : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup (JFF.map (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.baseInclusion k A₁ c σZ s)) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.baseInclusion k A₁ c σZ s TA)) : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup JFF TA := by
  intro j hj Qp hQ
  refine hz.elim fun z₀ hz₀ => ?_
  have hs : s ≠ 0 := by rintro rfl; simp at hz₀
  by_cases hj0 : j = 0
  · subst hj0
    exfalso
    have : Subsingleton (Localization.Away (0 : A₁)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0 : A₁)) ⟨1, pow_one 0⟩
    have h1 : (1 : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF 0) = 0 := Subtype.ext (Subsingleton.elim _ _)
    exact Qp.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ Qp.asIdeal.zero_mem))
  have hdomL : IsDomain (Localization.Away j) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hj0)
  have hN : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j) :=
    _root_.Desingularization.FunctorialResolution.FormalTubes.NoetherianCharts.isNoetherianRing_integralClosure_restrictScalars _root_.Desingularization.FunctorialResolution.FiniteNormalization.finite_integralClosure_of_finiteType k j (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart JFF j) (_root_.Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.blowupChart_fg JFF j)
  let _ : Algebra (MvPolynomial σZ (MvPolynomial (Fin c) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j))) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.ExtendedNormalizedChart c σZ s JFF j) := (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.normalizedChartPolynomialEval c σZ s JFF j).toAlgebra
  have hL := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.isLocalization_normalizedChartPolynomialEval c σZ s JFF j hj0 hs
  let φ₀ := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.fieldToNormalizedChart (k := k) JFF j
  let evZ : (MvPolynomial σZ (MvPolynomial (Fin c) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j))) →+* MvPolynomial (Fin c) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j) := eval₂Hom (RingHom.id _) (fun z => C (φ₀ (z₀ z)))
  let ev : (MvPolynomial σZ (MvPolynomial (Fin c) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j))) →+* (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j) := MvPolynomial.constantCoeff.comp evZ
  have hev_s : ev (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.denominatorOverNormalizedChart c σZ s JFF j) = φ₀ (MvPolynomial.eval z₀ s) := by
    have h : ev.comp (MvPolynomial.map (C.comp φ₀)) = φ₀.comp (MvPolynomial.eval z₀) :=
      MvPolynomial.ringHom_ext (fun r => by
        simp only [ev, evZ, RingHom.comp_apply, map_C, eval₂Hom_C, RingHom.id_apply, constantCoeff_C, eval_C])
        (fun z => by simp only [ev, evZ, RingHom.comp_apply, map_X, eval₂Hom_X', constantCoeff_C, eval_X])
    exact RingHom.congr_fun h s
  let Q₃ : Ideal (MvPolynomial σZ (MvPolynomial (Fin c) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j))) := Qp.asIdeal.comap ev
  have hdisj : Disjoint (Submonoid.powers (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.denominatorOverNormalizedChart c σZ s JFF j) : Set (MvPolynomial σZ (MvPolynomial (Fin c) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j)))) (Q₃ : Set (MvPolynomial σZ (MvPolynomial (Fin c) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j)))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    have h1 : ev (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.denominatorOverNormalizedChart c σZ s JFF j ^ n) ∈ Qp.asIdeal := hmem
    rw [map_pow, hev_s] at h1
    have hu : IsUnit (φ₀ (MvPolynomial.eval z₀ s)) := (isUnit_iff_ne_zero.2 hz₀).map φ₀
    exact Qp.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (Qp.isPrime.mem_of_pow_mem n h1) hu)
  let Q'' : Ideal (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.ExtendedNormalizedChart c σZ s JFF j) := Q₃.map (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j))) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.ExtendedNormalizedChart c σZ s JFF j))
  have hQ''p : Q''.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.denominatorOverNormalizedChart c σZ s JFF j)) _ Q₃ inferInstance hdisj
  have e : algebraMap (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.ExtendedNormalizedChart c σZ s JFF j) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.baseInclusion k A₁ c σZ s TA) =
      algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j))) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.ExtendedNormalizedChart c σZ s JFF j) (C (C (algebraMap A₁ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j) TA))) := by
    apply Subtype.val_injective
    show _ = ((_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.normalizedChartPolynomialEval c σZ s JFF j (C (C (algebraMap A₁ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j) TA))) : _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.ExtendedNormalizedChart c σZ s JFF j) : _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.ExtendedChartLocalization c σZ s j)
    simp only [_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.normalizedChartPolynomialEval, eval₂Hom_C, _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.normalizedChartMap]
    exact (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.extendedChartMap_algebraMap c σZ s j TA).symm
  have ht : algebraMap (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.ExtendedNormalizedChart c σZ s JFF j) (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.baseInclusion k A₁ c σZ s TA) ∈ Q'' := by
    rw [e]
    refine Ideal.mem_map_of_mem _ ?_
    show ev (C (C (algebraMap A₁ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j) TA))) ∈ Qp.asIdeal
    simp only [ev, evZ, RingHom.comp_apply, eval₂Hom_C, RingHom.id_apply, constantCoeff_C]
    exact hQ
  have hsnc := H (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.baseInclusion k A₁ c σZ s j) (Ideal.mem_map_of_mem _ hj) ⟨Q'', hQ''p⟩ ht
  have h3 := _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_localization (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.denominatorOverNormalizedChart c σZ s JFF j) Q₃ hdisj (C (C (algebraMap A₁ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j) TA)))
    (_root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_map_congr _ e hsnc)
  let b : σZ → MvPolynomial (Fin c) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j) := fun z => C (φ₀ (z₀ z))
  let p₁ : Ideal (MvPolynomial (Fin c) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j)) := Qp.asIdeal.comap MvPolynomial.constantCoeff
  have hQ3 : Q₃ = p₁.comap (MvPolynomial.aeval b : MvPolynomial σZ (MvPolynomial (Fin c) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j)) →ₐ[_] _).toRingHom := by
    ext x
    exact Iff.rfl
  have h4 := _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_aeval_comap b p₁ _ ((_root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_atPrime_congr hQ3 _).1 h3)
  have hp1 : p₁ = Qp.asIdeal.comap (MvPolynomial.aeval (0 : Fin c → _root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j) :
      MvPolynomial (Fin c) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart JFF j) →ₐ[_] _).toRingHom := by
    ext x
    simp only [p₁, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_zero,
      Algebra.algebraMap_self, RingHom.id_apply]
  exact _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_aeval_comap 0 Qp.asIdeal _ ((_root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_atPrime_congr hp1 _).1 h4)

end

end Desingularization.FunctorialResolution.SncCharts.ChartTransfer.PolynomialExtensions
