import Desingularization.SemistableReduction.PushedTowers.BallMoveTransfer
import Desingularization.SemistableReduction.StableCharts.EqualizerSubalgebra
import Desingularization.SemistableReduction.StableCharts.MonomialNormalizedCoeff
import Desingularization.SemistableReduction.StableCharts.UnitBallSeries
import Desingularization.SemistableReduction.StableCharts.PowerSeriesUnitBall
import Desingularization.SemistableReduction.StableCharts.CenteredPoints
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
namespace CoordinateSeriesEvaluation
noncomputable section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {F : IntermediateField k Ω} (A' : FormalFlow F) (R : MonomialChart (normValuation Ω) F) (hSR : (A'.Sg : Set Ω) ⊆ R.R)

def coeToField (f : A'.Sg) : F := ⟨(f : Ω), ScaledCoeffsInChartIffBall.mem_of_mem_localRing R (hSR f.2)⟩

def coeffInChartRing (e : ℕ) (f : A'.Sg) : R.R := ⟨A'.coeff e (coeToField A' R hSR f), hSR (A'.Sg_co _ e f.2)⟩

theorem coe_coeffInChartRing (e : ℕ) (f : A'.Sg) : (coeffInChartRing A' R hSR e f : Ω) = A'.coeff e (coeToField A' R hSR f) := rfl

theorem coeffInChartRing_add (e : ℕ) (f g : A'.Sg) : coeffInChartRing A' R hSR e (f + g) = coeffInChartRing A' R hSR e f + coeffInChartRing A' R hSR e g := by
  apply Subtype.ext
  simp only [coe_coeffInChartRing, Subalgebra.coe_add]
  have hfg : coeToField A' R hSR (f + g) = coeToField A' R hSR f + coeToField A' R hSR g := rfl
  rw [hfg, ScaledCoeffsInChartIffBall.coeff_add]

theorem coeffInChartRing_mul (e : ℕ) (f g : A'.Sg) : coeffInChartRing A' R hSR e (f * g) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, coeffInChartRing A' R hSR p.1 f * coeffInChartRing A' R hSR p.2 g := by
  apply Subtype.ext
  simp only [coe_coeffInChartRing]
  have hfg : coeToField A' R hSR (f * g) = coeToField A' R hSR f * coeToField A' R hSR g := rfl
  rw [hfg, ScaledCoeffsInChartIffBall.coeff_mul]
  push_cast
  rfl

theorem coe_coeffInChartRing_algebraMap (e : ℕ) (r : k) :
    (coeffInChartRing A' R hSR e (algebraMap k A'.Sg r) : Ω) = if e = 0 then algebraMap k Ω r else 0 := by
  rw [coe_coeffInChartRing]
  have hr : coeToField A' R hSR (algebraMap k A'.Sg r) = algebraMap k F r := rfl
  rw [hr, ScaledCoeffsInChartIffBall.coeff_algebraMap]

variable (π : R.R →ₐ[k] Ω) (t : Ω)

def axisSeriesEval (f : A'.Sg) : Ω := ∑' e, π (coeffInChartRing A' R hSR e f) * t ^ e

variable {π} (hπ : InUnitBall (normValuation Ω) R.R R.x π) {t} (ht : ‖t‖ < 1)
include hπ

theorem norm_coeffInChartRing_le_one (e : ℕ) (f : A'.Sg) : ‖π (coeffInChartRing A' R hSR e f)‖ ≤ 1 := ScaledCoeffsInChartIffBall.norm_apply_le_one_of_inUnitBall R hπ _

variable [CompleteSpace Ω]
include ht

theorem hasSum_axisSeriesEval (f : A'.Sg) : HasSum (fun e => π (coeffInChartRing A' R hSR e f) * t ^ e) (axisSeriesEval A' R hSR π t f) :=
  (CoefficientChartSeries.summable_mul_pow (norm_coeffInChartRing_le_one A' R hSR hπ · f) ht).hasSum

def axisSeriesEvalAlgHom : A'.Sg →ₐ[k] Ω where
  toFun := axisSeriesEval A' R hSR π t
  map_one' := by
    have h1 : (1 : A'.Sg) = algebraMap k A'.Sg 1 := (map_one _).symm
    rw [axisSeriesEval, h1]
    rw [tsum_eq_single 0 (fun e he => ?_)]
    · have : coeffInChartRing A' R hSR 0 (algebraMap k A'.Sg 1) = 1 := Subtype.ext (by rw [coe_coeffInChartRing_algebraMap]; simp)
      rw [this, map_one, pow_zero, mul_one]
    · have : coeffInChartRing A' R hSR e (algebraMap k A'.Sg 1) = 0 := Subtype.ext (by rw [coe_coeffInChartRing_algebraMap, if_neg he]; rfl)
      rw [this, map_zero, zero_mul]
  map_mul' f g := by
    simp only [axisSeriesEval]
    rw [← CoefficientChartSeries.tsum_antidiagonal_mul_pow_eq_mul (norm_coeffInChartRing_le_one A' R hSR hπ · f) (norm_coeffInChartRing_le_one A' R hSR hπ · g) ht]
    refine tsum_congr fun e => ?_
    rw [coeffInChartRing_mul, map_sum]
    simp only [map_mul]
  map_zero' := by
    simp only [axisSeriesEval]
    have : ∀ e, coeffInChartRing A' R hSR e (0 : A'.Sg) = 0 := fun e => Subtype.ext (by
      rw [coe_coeffInChartRing]; have : coeToField A' R hSR 0 = 0 := rfl; rw [this]; simp [FormalFlow.coeff, powerSeriesCoeff])
    simp [this]
  map_add' f g := by
    simp only [axisSeriesEval]
    rw [← CoefficientChartSeries.tsum_add_mul_pow_eq_add (norm_coeffInChartRing_le_one A' R hSR hπ · f) (norm_coeffInChartRing_le_one A' R hSR hπ · g) ht]
    refine tsum_congr fun e => ?_
    rw [coeffInChartRing_add, map_add]
  commutes' r := by
    show axisSeriesEval A' R hSR π t _ = _
    rw [axisSeriesEval, tsum_eq_single 0 (fun e he => ?_)]
    · have : coeffInChartRing A' R hSR 0 (algebraMap k A'.Sg r) = algebraMap k R.R r := Subtype.ext (by rw [coe_coeffInChartRing_algebraMap]; simp)
      rw [this, AlgHom.commutes, pow_zero, mul_one]
    · have : coeffInChartRing A' R hSR e (algebraMap k A'.Sg r) = 0 := Subtype.ext (by rw [coe_coeffInChartRing_algebraMap, if_neg he]; rfl)
      rw [this, map_zero, zero_mul]

theorem axisSeriesEvalAlgHom_apply (f : A'.Sg) : axisSeriesEvalAlgHom A' R hSR hπ ht f = axisSeriesEval A' R hSR π t f := rfl

end
end CoordinateSeriesEvaluation
end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum

namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ballMoveTransfer_false_of_hasSumCoordinateSeries (h : HasSumCoordinateSeriesLetterExtension k Ω) : BallMoveTransfer k Ω false := by
  unfold BallMoveTransfer
  intro _ _ _ hB K p N n nA a FF ℓA X i A z hser hB₀ hzM hzρ hνρ hzν F R emb Zs A' hemb hmono hco hSg hZs hSR hZR
    zR ez π π' c c'' hez hπ hπ' hc hzc
  rw [if_neg Bool.false_ne_true]
  intro hAx
  classical
  obtain ⟨B₀, -, hSgB, hden⟩ := hB₀
  have hS1 : ∀ x ∈ A.Sg, x ∈ X.C₁.R := by
    intro x hx
    have hx' : x ∈ (A.Sg : Set Ω) := hx
    rw [hSgB] at hx'
    obtain ⟨g, hg, h', hh, h1, rfl⟩ := hx'
    rw [← X.C₁.localizationAtCenterSubalgebra_localRing]
    exact ⟨g, hden.1 hg, h', hden.1 hh, h1, rfl⟩
  have h12 : X.C₁.R ≤ X.C₂.R := (X.hA i).le.1.1
  let embR : chartSubring X.C₂ →+* R.R :=
    { toFun := fun b => ⟨emb (b : K), (hemb (b : K) b.2).1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  let π₂ : chartSubring X.C₂ →+* Ω := (π : R.R →+* Ω).comp embR
  have hπ₂ : ∀ b : chartSubring X.C₂, π₂ b = π (embR b) := fun _ => rfl
  have hmono_pi : ∀ b : chartSubring X.C₂, X.C₂.IsMonomial ((b : K) : Ω) → ‖π (embR b)‖ = ‖((b : K) : Ω)‖ := by
    intro b hb
    rw [ScaledCoeffsInChartIffBall.norm_apply_eq_of_isMonomial R hπ _ (hmono _ hb).1]
    exact (hmono _ hb).2
  have hν1 : (X.ρA : ℝ) * ‖((X.νA : K) : Ω)‖ = 1 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hνρ
    simpa using this
  have hzρ' : ‖((z : K) : Ω)‖ * (X.ρA : ℝ) < 1 := by
    have : ((‖((z : K) : Ω)‖₊ * X.ρA : ℝ≥0) : ℝ) < 1 := by exact_mod_cast hzρ
    simpa using this
  have hc' : ‖c‖ ≤ (X.ρA : ℝ) := by
    have : ((‖c‖₊ : ℝ≥0) : ℝ) ≤ X.ρA := by exact_mod_cast hc
    simpa using this
  set σ : Ω := π₂ X.νA * c with hσdef
  have hσ : ‖σ‖ ≤ 1 := by
    rw [hσdef, norm_mul, hπ₂, hmono_pi _ (X.hA i).mono]
    calc ‖((X.νA : K) : Ω)‖ * ‖c‖ ≤ ‖((X.νA : K) : Ω)‖ * X.ρA := by gcongr
      _ = 1 := by rw [mul_comm]; exact hν1
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₂) 1) (Desingularization.HenselianFunctions.evalPoint π₂ fun _ => σ) := by
    refine HenselianExtensionMap.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₂) π₂ (fun r => ⟨ScaledCoeffsInChartIffBall.norm_apply_le_one_of_inUnitBall R hπ _, fun hr => ?_⟩) _
      (fun _ => hσ)
    have hr' : ‖((r : K) : Ω)‖ < 1 := by
      have : ‖((r : K) : Ω)‖₊ < 1 := hr
      exact_mod_cast this
    have h1 : ‖emb (r : K)‖ < 1 := (hemb (r : K) r.2).2 hr'
    have h2 : ‖π (embR r) - (embR r : Ω)‖ < 1 := (ScaledCoeffsInChartIffBall.normValuation_lt_one_iff _).1 (hπ.1 _)
    rw [hπ₂]
    have : π (embR r) = (π (embR r) - (embR r : Ω)) + (embR r : Ω) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 h1)
  obtain ⟨zν, hzν⟩ := hzν
  have hzνK : (zν : K) * (X.νA : K) = z := Subtype.ext (by simpa using hzν)
  have hzν1 : ‖((zν : K) : Ω)‖ < 1 := by
    calc ‖((zν : K) : Ω)‖ = ‖((zν : K) : Ω)‖ * (X.ρA * ‖((X.νA : K) : Ω)‖) := by rw [hν1, mul_one]
      _ = X.ρA * (‖((zν : K) : Ω)‖ * ‖((X.νA : K) : Ω)‖) := by ring
      _ = X.ρA * ‖((z : K) : Ω)‖ := by rw [← norm_mul, hzν]
      _ < 1 := by linarith
  have hezR : embR (zν * X.νA) = ez := by
    apply Subtype.ext
    rw [hez]
    show emb (((zν * X.νA : chartSubring X.C₂)) : K) = emb z
    rw [Subring.coe_mul, hzνK]
  have hts : π₂ zν * σ = π zR * c'' := by
    rw [hzc, hσdef, ← hezR, ← hπ₂, map_mul]; ring
  have ht : ‖π zR * c''‖ < 1 := by
    rw [hzc, norm_mul, ← hezR]
    have hzz : ((zν * X.νA : chartSubring X.C₂) : K) = z := by rw [Subring.coe_mul, hzνK]
    have hm : ‖π (embR (zν * X.νA))‖ = ‖((z : K) : Ω)‖ := by
      rw [hmono_pi _ (by rw [hzz]; exact hzM), hzz]
    rw [hm]
    calc ‖((z : K) : Ω)‖ * ‖c‖ ≤ ‖((z : K) : Ω)‖ * X.ρA := by gcongr
      _ < 1 := hzρ'
  let ev := CoordinateSeriesEvaluation.axisSeriesEvalAlgHom A' R hSR hπ ht
  have hSR' : A'.Sg ≤ R.R := fun x hx => hSR hx
  let π'' : A'.Sg →ₐ[k] Ω := π'.comp (Subalgebra.inclusion hSR')
  have hSgeq : A'.Sg = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : K => emb f) '' {f | (f : Ω) ∈ A.Sg}) ⊔
      Algebra.adjoin k Zs) := SetLike.coe_injective hSg
  have hmemS : ∀ y ∈ Algebra.adjoin k ((fun f : K => emb f) '' {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin k Zs,
      y ∈ A'.Sg := fun y hy => by
    rw [hSgeq]; exact ⟨y, hy, 1, one_mem _, map_one _, (div_one y).symm⟩
  have hSle : Algebra.adjoin k ((fun f : K => emb f) '' {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin k Zs ≤
      TowerExtensions.GenericShiftDynamics.equalizerSubalgebra ev π'' := by
    refine sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro _ ⟨b, hb, rfl⟩
      have hy : emb b ∈ A'.Sg := hmemS _ (le_sup_left (a := Algebra.adjoin k _) (Algebra.subset_adjoin ⟨b, hb, rfl⟩))
      refine (TowerExtensions.GenericShiftDynamics.mem_equalizerSubalgebra ev π'').2 ⟨hy, ?_⟩
      let co : ℕ → chartSubring X.C₂ := fun e => ⟨PowerSeries.coeff e (A.τ b), h12 (hS1 _ (A.Sg_co b e hb))⟩
      let b₁ : chartSubring X.C₁ := ⟨b, hS1 _ hb⟩
      have hAL := h hB K A z (ℓA i) hser X.C₁ X.C₂ X.νA (X.TA i) (X.hA i) (fun x hx => hS1 x hx) zν hzνK hzν1
        π₂ σ hadm b₁ co hb (fun e => rfl)
      have hAxe : π' ⟨emb b, hSR' hy⟩ = X.TA i (Desingularization.HenselianFunctions.evalPoint π₂ fun _ => π₂ X.νA * c) b₁ :=
        hAx.2 π₂ (fun b' f hf => by rw [hπ₂]; congr 1; exact Subtype.ext hf.symm) b₁ ⟨emb b, hSR' hy⟩ rfl
      have hterm : ∀ e, π (CoordinateSeriesEvaluation.coeffInChartRing A' R hSR e ⟨emb b, hy⟩) * (π zR * c'') ^ e =
          π₂ (co e) * (π₂ zν * σ) ^ e := by
        intro e
        rw [hts, hπ₂]
        congr 2
        apply Subtype.ext
        rw [CoordinateSeriesEvaluation.coe_coeffInChartRing]
        exact hco b _ _ e rfl rfl
      show CoordinateSeriesEvaluation.axisSeriesEval A' R hSR π (π zR * c'') ⟨emb b, hy⟩ = π' ⟨emb b, hSR' hy⟩
      rw [CoordinateSeriesEvaluation.axisSeriesEval, tsum_congr hterm, hAL.tsum_eq, hAxe]
    · intro y hyZ
      have hy : y ∈ A'.Sg := hmemS _ (le_sup_right (b := Algebra.adjoin k Zs) (Algebra.subset_adjoin hyZ))
      refine (TowerExtensions.GenericShiftDynamics.mem_equalizerSubalgebra ev π'').2 ⟨hy, ?_⟩
      show CoordinateSeriesEvaluation.axisSeriesEval A' R hSR π (π zR * c'') ⟨y, hy⟩ = π' ⟨y, hSR' hy⟩
      have hfix := hZs (CoordinateSeriesEvaluation.coeToField A' R hSR ⟨y, hy⟩) hyZ
      rw [CoordinateSeriesEvaluation.axisSeriesEval, tsum_eq_single 0 (fun e he => ?_)]
      · have : CoordinateSeriesEvaluation.coeffInChartRing A' R hSR 0 ⟨y, hy⟩ = ⟨y, hSR' hy⟩ := Subtype.ext (by
          rw [CoordinateSeriesEvaluation.coe_coeffInChartRing, ScaledCoeffsInChartIffBall.coeff_of_toPowerSeries_eq_C _ _ _ hfix, if_pos rfl]; rfl)
        rw [this, pow_zero, mul_one]
        exact (hAx.1 ⟨y, hSR' hy⟩ hyZ).symm
      · have : CoordinateSeriesEvaluation.coeffInChartRing A' R hSR e ⟨y, hy⟩ = 0 := Subtype.ext (by
          rw [CoordinateSeriesEvaluation.coe_coeffInChartRing, ScaledCoeffsInChartIffBall.coeff_of_toPowerSeries_eq_C _ _ _ hfix, if_neg he]; rfl)
        rw [this, map_zero, zero_mul]
  refine ⟨hAx.1, fun f f' hf hff' => ?_⟩
  let fs : A'.Sg := ⟨f, hf⟩
  refine ⟨fun e => CoordinateSeriesEvaluation.coeffInChartRing A' R hSR e fs, fun e => rfl, ?_⟩
  have hE := TowerExtensions.GenericShiftDynamics.mem_equalizerSubalgebra_of_eq_centerSubalgebra ev π'' hSgeq hSle f hf
  obtain ⟨hf2, hE⟩ := (TowerExtensions.GenericShiftDynamics.mem_equalizerSubalgebra ev π'').1 hE
  have hs := CoordinateSeriesEvaluation.hasSum_axisSeriesEval A' R hSR hπ ht fs
  have e1 : CoordinateSeriesEvaluation.axisSeriesEval A' R hSR π (π zR * c'') fs = π' f' := by
    have : f' = Subalgebra.inclusion hSR' ⟨f, hf2⟩ := Subtype.ext hff'.symm
    rw [this]
    exact hE
  rw [e1] at hs
  exact hs
end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
