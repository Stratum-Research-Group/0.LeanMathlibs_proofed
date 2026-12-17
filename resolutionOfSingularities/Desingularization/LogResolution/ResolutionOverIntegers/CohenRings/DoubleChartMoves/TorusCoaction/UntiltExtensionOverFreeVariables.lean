import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltCenterPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity MvPolynomial

namespace LiftedPoint
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {nt : ℕ} {t : Fin nt → Λ}
variable {σ : Type}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.evalInExtension (ι : K →ₐ[Λ] K₂) (y : σ → K₂) (S : Subalgebra Λ K) : MvPolynomial σ S →+* K₂ :=
  eval₂Hom (ι.toRingHom.comp S.val.toRingHom) y

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.evalInUntilt (Q : UntiltPoint Vp Λ K t) (cT : σ → UntiltField Vp Q.ξ) : MvPolynomial σ Q.R →+* UntiltField Vp Q.ξ :=
  eval₂Hom Q.η cT

variable (ι : K →ₐ[Λ] K₂) (y : σ → K₂)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.evalInExtension_C (S : Subalgebra Λ K) (s : S) : evalInExtension ι y S (C s) = ι (s : K) := by simp [evalInExtension]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.evalInExtension_X (S : Subalgebra Λ K) (i : σ) : evalInExtension ι y S (X i) = y i := by simp [evalInExtension]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.evalInExtension_eq_eval₂ (S : Subalgebra Λ K) (b : MvPolynomial σ S) :
    evalInExtension ι y S b = eval₂ ι.toRingHom y (b.map S.val.toRingHom) := by
  rw [eval₂_map]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.evalInUntilt_C (Q : UntiltPoint Vp Λ K t) (cT : σ → UntiltField Vp Q.ξ) (s : Q.R) : evalInUntilt Q cT (C s) = Q.η s := by simp [evalInUntilt]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.evalInUntilt_X (Q : UntiltPoint Vp Λ K t) (cT : σ → UntiltField Vp Q.ξ) (i : σ) : evalInUntilt Q cT (X i) = cT i := by simp [evalInUntilt]

variable {ι y}
variable (hy : ∀ P : MvPolynomial σ K, eval₂ ι.toRingHom y P = 0 → P = 0)
include hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.evalInExtension_injective (S : Subalgebra Λ K) : Function.Injective (evalInExtension ι y S) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  rw [evalInExtension_eq_eval₂] at hb
  have h0 := hy _ hb
  exact MvPolynomial.map_injective _ Subtype.val_injective (h0.trans (map_zero _).symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.mul_coeff_eq_of_mul_evalInExtension_eq (S : Subalgebra Λ K) {f : K} {a b : MvPolynomial σ S}
    (h : ι f * evalInExtension ι y S b = evalInExtension ι y S a) (d : σ →₀ ℕ) : f * ((b.coeff d : S) : K) = ((a.coeff d : S) : K) := by
  have e : C f * b.map S.val.toRingHom - a.map S.val.toRingHom = 0 := by
    apply hy
    rw [eval₂_sub, eval₂_mul, eval₂_C, ← evalInExtension_eq_eval₂, ← evalInExtension_eq_eval₂, sub_eq_zero]
    exact h
  have := congrArg (fun q => MvPolynomial.coeff d q) e
  simpa [coeff_C_mul, coeff_map, sub_eq_zero] using this

omit hy in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.exists_eval_coeff_ne_zero_of_evalInUntilt_ne_zero (Q : UntiltPoint Vp Λ K t) (cT : σ → UntiltField Vp Q.ξ) {b : MvPolynomial σ Q.R} (h : evalInUntilt Q cT b ≠ 0) :
    ∃ d, Q.η (b.coeff d) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  simp only [evalInUntilt, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_eq_zero (fun d _ => ?_)
  simp [hc d]

section
variable (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t) (cT : σ → UntiltField Vp Q.ξ) [IsDomain (UntiltRing Vp Q.ξ)]

omit hy in
def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.liftedSupport (ι : K →ₐ[Λ] K₂) (y : σ → K₂) : Subalgebra Λ K₂ where
  carrier := {f | ∃ a b : MvPolynomial σ Q.R, evalInUntilt Q cT b ≠ 0 ∧ f * evalInExtension ι y Q.R b = evalInExtension ι y Q.R a}
  mul_mem' := by
    rintro x x' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']; ring
  add_mem' := by
    rintro x x' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring
  algebraMap_mem' := by
    intro r
    refine ⟨C (algebraMap Λ Q.R r), 1, by rw [map_one]; exact one_ne_zero, ?_⟩
    rw [map_one, mul_one, evalInExtension_C, Subalgebra.coe_algebraMap, AlgHom.commutes]

variable {Q cT}

omit hy in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.mem_liftedSupport_iff {f : K₂} : f ∈ liftedSupport Q cT ι y ↔
    ∃ a b : MvPolynomial σ Q.R, evalInUntilt Q cT b ≠ 0 ∧ f * evalInExtension ι y Q.R b = evalInExtension ι y Q.R a := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.evalInUntilt_cross_mul_eq {f : K₂} {a b a' b' : MvPolynomial σ Q.R}
    (h : f * evalInExtension ι y Q.R b = evalInExtension ι y Q.R a) (h' : f * evalInExtension ι y Q.R b' = evalInExtension ι y Q.R a') :
    evalInUntilt Q cT a * evalInUntilt Q cT b' = evalInUntilt Q cT a' * evalInUntilt Q cT b := by
  have e : a * b' = a' * b := by
    apply evalInExtension_injective hy Q.R
    rw [map_mul, map_mul, ← h, ← h']; ring
  rw [← map_mul, ← map_mul, e]

omit hy in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.liftedValue (x : liftedSupport Q cT ι y) : UntiltField Vp Q.ξ :=
  evalInUntilt Q cT (x.2.choose) / evalInUntilt Q cT (x.2.choose_spec.choose)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.liftedValue_eq_div (x : liftedSupport Q cT ι y) {a b : MvPolynomial σ Q.R} (hb : evalInUntilt Q cT b ≠ 0)
    (h : (x : K₂) * evalInExtension ι y Q.R b = evalInExtension ι y Q.R a) : liftedValue x = evalInUntilt Q cT a / evalInUntilt Q cT b := by
  obtain ⟨hb0, h0⟩ := x.2.choose_spec.choose_spec
  unfold liftedValue
  rw [div_eq_div_iff hb0 hb]
  exact evalInUntilt_cross_mul_eq hy h0 h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.liftedValueHom : liftedSupport Q cT ι y →+* UntiltField Vp Q.ξ where
  toFun := liftedValue
  map_one' := by
    rw [liftedValue_eq_div hy 1 (a := 1) (b := 1) (by rw [map_one]; exact one_ne_zero) (by simp)]; simp
  map_mul' := by
    intro x x'
    obtain ⟨a, b, hb, h⟩ := x.2
    obtain ⟨a', b', hb', h'⟩ := x'.2
    have hbb : evalInUntilt Q cT (b * b') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hb'
    rw [liftedValue_eq_div hy x hb h, liftedValue_eq_div hy x' hb' h', liftedValue_eq_div hy (x * x') hbb (a := a * a')
      (by rw [Subalgebra.coe_mul, map_mul, map_mul, ← h, ← h']; ring)]
    rw [map_mul, map_mul, mul_div_mul_comm]
  map_zero' := by
    rw [liftedValue_eq_div hy 0 (a := 0) (b := 1) (by rw [map_one]; exact one_ne_zero) (by simp)]; simp
  map_add' := by
    intro x x'
    obtain ⟨a, b, hb, h⟩ := x.2
    obtain ⟨a', b', hb', h'⟩ := x'.2
    have hbb : evalInUntilt Q cT (b * b') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hb'
    rw [liftedValue_eq_div hy x hb h, liftedValue_eq_div hy x' hb' h', liftedValue_eq_div hy (x + x') hbb (a := a * b' + a' * b)
      (by rw [Subalgebra.coe_add, map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring)]
    rw [div_add_div _ _ hb hb', map_add, map_mul, map_mul, map_mul]
    congr 1; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.liftedValueHom_algebraMap (r : Λ) : liftedValueHom hy (algebraMap Λ (liftedSupport Q cT ι y) r) = Q.η (algebraMap Λ Q.R r) := by
    have hm : ((algebraMap Λ (liftedSupport Q cT ι y) r : liftedSupport Q cT ι y) : K₂) * evalInExtension ι y Q.R 1 =
        evalInExtension ι y Q.R (C (algebraMap Λ Q.R r)) := by
      rw [map_one, mul_one, evalInExtension_C, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, AlgHom.commutes]
    show liftedValue _ = _
    rw [liftedValue_eq_div hy _ (by rw [map_one]; exact one_ne_zero) hm, map_one, div_one, evalInUntilt_C]

end

section
variable {Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t} {cT : σ → UntiltField Vp Q.ξ} [IsDomain (UntiltRing Vp Q.ξ)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.evalInExtension_ne_zero {b : MvPolynomial σ Q.R} (hb : evalInUntilt Q cT b ≠ 0) : evalInExtension ι y Q.R b ≠ 0 := by
  intro h0; apply hb
  have : b = 0 := evalInExtension_injective hy Q.R (by rw [h0, map_zero])
  rw [this, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.liftedValueHom_eq_zero_iff (x : liftedSupport Q cT ι y) : liftedValueHom hy x = 0 ↔ ¬ IsUnitIn (liftedSupport Q cT ι y) (x : K₂) := by
  constructor
  · rintro h0 ⟨-, hne, hinv⟩
    have e : x * (⟨(x : K₂)⁻¹, hinv⟩ : liftedSupport Q cT ι y) = 1 := Subtype.ext (by simp [hne])
    have := congrArg (liftedValueHom hy) e
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  · intro hU
    by_contra h0
    apply hU
    obtain ⟨a, b, hb, h⟩ := x.2
    have hpa : evalInUntilt Q cT a ≠ 0 := by
      intro hz; apply h0; show liftedValue x = 0; rw [liftedValue_eq_div hy x hb h, hz, zero_div]
    have hx0 : (x : K₂) ≠ 0 := by
      intro hz; apply evalInExtension_ne_zero hy hpa; rw [← h, hz, zero_mul]
    refine ⟨x.2, hx0, b, a, hpa, ?_⟩
    rw [← h, inv_mul_cancel_left₀ hx0]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.liftedPoint : UntiltPoint Vp Λ K₂ t where
  ξ := Q.ξ
  dist := Q.dist
  R := liftedSupport Q cT ι y
  η := liftedValueHom hy
  ker := liftedValueHom_eq_zero_iff hy
  adm i := by rw [liftedValueHom_algebraMap hy]; exact Q.adm i
  bdd c := by rw [liftedValueHom_algebraMap hy]; exact Q.bdd c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.liftedPoint_isRestriction : UntiltPointRestriction.IsRestriction ι (liftedPoint hy (cT := cT)) Q := by
  refine ⟨rfl, ?_, ?_⟩
  · ext f
    simp only [Subalgebra.mem_comap]
    constructor
    · intro hf
      refine ⟨C ⟨f, hf⟩, 1, by rw [map_one]; exact one_ne_zero, ?_⟩
      rw [map_one, mul_one, evalInExtension_C]
    · rintro ⟨a, b, hb, h⟩
      obtain ⟨d, hd⟩ := exists_eval_coeff_ne_zero_of_evalInUntilt_ne_zero Q cT hb
      have hU : IsUnitIn Q.R ((b.coeff d : Q.R) : K) := by
        by_contra hn; exact hd ((Q.ker _).2 hn)
      have hc := mul_coeff_eq_of_mul_evalInExtension_eq hy Q.R h d
      have e : f = ((a.coeff d : Q.R) : K) * ((b.coeff d : Q.R) : K)⁻¹ := by
        rw [← hc, mul_inv_cancel_right₀ hU.2.1]
      rw [e]; exact Q.R.mul_mem (a.coeff d).2 hU.2.2
  · intro x hx hx'
    show Q.η ⟨x, hx⟩ = liftedValue (⟨ι x, hx'⟩ : liftedSupport Q cT ι y)
    have hm : ((⟨ι x, hx'⟩ : liftedSupport Q cT ι y) : K₂) * evalInExtension ι y Q.R 1 = evalInExtension ι y Q.R (C ⟨x, hx⟩) := by
      rw [map_one, mul_one, evalInExtension_C]
    have e := liftedValue_eq_div hy _ (by rw [map_one]; exact one_ne_zero) hm
    rw [map_one, div_one, evalInUntilt_C] at e
    exact e.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.liftedPoint_eval_X (i : σ) : ∃ h : y i ∈ (liftedPoint hy (cT := cT)).R, (liftedPoint hy (cT := cT)).η ⟨y i, h⟩ = cT i := by
  have hm : y i * evalInExtension ι y Q.R 1 = evalInExtension ι y Q.R (X i) := by rw [map_one, mul_one, evalInExtension_X]
  have hmem : y i ∈ liftedSupport Q cT ι y := (mem_liftedSupport_iff (Q := Q)).2 ⟨X i, 1, by rw [map_one]; exact one_ne_zero, hm⟩
  refine ⟨hmem, ?_⟩
  have e := liftedValue_eq_div hy (⟨y i, hmem⟩ : liftedSupport Q cT ι y) (a := X i) (b := 1) (by rw [map_one]; exact one_ne_zero) hm
  rw [map_one, div_one, evalInUntilt_X] at e
  exact e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.LiftedPoint.isUnitIn_evalInExtension {b : MvPolynomial σ Q.R} (hb : evalInUntilt Q cT b ≠ 0) : IsUnitIn (liftedPoint hy (cT := cT)).R (evalInExtension ι y Q.R b) := by
  have hne := evalInExtension_ne_zero hy hb
  refine ⟨⟨b, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one]⟩, hne, 1, b, hb, ?_⟩
  rw [map_one, inv_mul_cancel₀ hne]

end
end LiftedPoint

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.existsUntiltExtensionOverFreeVariables {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) : ExistsUntiltExtensionOverFreeVariables Vp := by
  intro Λ K K₂ _ _ _ _ _ mt t ι σ _ y Q c hy
  have : IsDomain (UntiltRing Vp Q.ξ) := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp Q.ξ Q.dist).2.1
  let cT : σ → UntiltField Vp Q.ξ := fun i =>
    algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p (c i)))
  refine ⟨LiftedPoint.liftedPoint hy (cT := cT), LiftedPoint.liftedPoint_isRestriction hy, fun i => LiftedPoint.liftedPoint_eval_X hy i, ?_⟩
  rintro f ⟨a, b, hb, h⟩
  refine ⟨a.map Q.R.val.toRingHom, b.map Q.R.val.toRingHom, fun d => ?_, fun d => ?_, ?_, ?_⟩
  · rw [coeff_map]; exact (a.coeff d).2
  · rw [coeff_map]; exact (b.coeff d).2
  · rw [← LiftedPoint.evalInExtension_eq_eval₂]; exact LiftedPoint.isUnitIn_evalInExtension hy hb
  · rw [← LiftedPoint.evalInExtension_eq_eval₂, ← LiftedPoint.evalInExtension_eq_eval₂]; exact h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter
