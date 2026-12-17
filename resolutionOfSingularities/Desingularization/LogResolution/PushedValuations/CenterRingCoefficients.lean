import Desingularization.LogResolution.PushedValuations.FlowTranslateTransfer
import Desingularization.LogResolution.StableChartRefinement.EqualizerSubalgebra
import Desingularization.LogResolution.StableChartRefinement.MonomialUnitBall
import Desingularization.LogResolution.StableChartRefinement.UnitBallPowerSeries
import Desingularization.LogResolution.StableChartRefinement.ClosedUnitBallSubring
import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace CenterRingSeries
noncomputable section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {F : IntermediateField k Ω} (A' : FormalFlow F) (R : ValuationChart (normValuation Ω) F) (hSR : (A'.Sg : Set Ω) ⊆ R.R)

def toField (f : A'.Sg) : F := ⟨(f : Ω), RingFormIffBallForm.mem_of_mem_centerRing R (hSR f.2)⟩

def coeffInCenterRing (e : ℕ) (f : A'.Sg) : R.R := ⟨A'.coeff e (toField A' R hSR f), hSR (A'.Sg_co _ e f.2)⟩

theorem coe_coeffInCenterRing (e : ℕ) (f : A'.Sg) : (coeffInCenterRing A' R hSR e f : Ω) = A'.coeff e (toField A' R hSR f) := rfl

theorem coeffInCenterRing_add (e : ℕ) (f g : A'.Sg) : coeffInCenterRing A' R hSR e (f + g) = coeffInCenterRing A' R hSR e f + coeffInCenterRing A' R hSR e g := by
  apply Subtype.ext
  simp only [coe_coeffInCenterRing, Subalgebra.coe_add]
  have : toField A' R hSR (f + g) = toField A' R hSR f + toField A' R hSR g := rfl
  rw [this, RingFormIffBallForm.coeff_add]

theorem coeffInCenterRing_mul (e : ℕ) (f g : A'.Sg) : coeffInCenterRing A' R hSR e (f * g) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, coeffInCenterRing A' R hSR p.1 f * coeffInCenterRing A' R hSR p.2 g := by
  apply Subtype.ext
  simp only [coe_coeffInCenterRing]
  have : toField A' R hSR (f * g) = toField A' R hSR f * toField A' R hSR g := rfl
  rw [this, RingFormIffBallForm.coeff_mul]
  push_cast
  rfl

theorem coe_coeffInCenterRing_algebraMap (e : ℕ) (r : k) :
    (coeffInCenterRing A' R hSR e (algebraMap k A'.Sg r) : Ω) = if e = 0 then algebraMap k Ω r else 0 := by
  rw [coe_coeffInCenterRing]
  have : toField A' R hSR (algebraMap k A'.Sg r) = algebraMap k F r := rfl
  rw [this, RingFormIffBallForm.coeff_algebraMap]

variable (π : R.R →ₐ[k] Ω) (t : Ω)

def evalSeries (f : A'.Sg) : Ω := ∑' e, π (coeffInCenterRing A' R hSR e f) * t ^ e

variable {π} (hπ : IsInUnitBall (normValuation Ω) R.R R.x π) {t} (ht : ‖t‖ < 1)
include hπ

theorem norm_apply_coeffInCenterRing_le_one (e : ℕ) (f : A'.Sg) : ‖π (coeffInCenterRing A' R hSR e f)‖ ≤ 1 := RingFormIffBallForm.norm_le_one_of_isInUnitBall R hπ _

variable [CompleteSpace Ω]
include ht

theorem hasSum_evalSeries (f : A'.Sg) : HasSum (fun e => π (coeffInCenterRing A' R hSR e f) * t ^ e) (evalSeries A' R hSR π t f) :=
  (ChartSeriesEvaluation.summable_mul_pow (norm_apply_coeffInCenterRing_le_one A' R hSR hπ · f) ht).hasSum

def evalAlgHom : A'.Sg →ₐ[k] Ω where
  toFun := evalSeries A' R hSR π t
  map_one' := by
    have h1 : (1 : A'.Sg) = algebraMap k A'.Sg 1 := (map_one _).symm
    rw [evalSeries, h1]
    rw [tsum_eq_single 0 (fun e he => ?_)]
    · have : coeffInCenterRing A' R hSR 0 (algebraMap k A'.Sg 1) = 1 := Subtype.ext (by rw [coe_coeffInCenterRing_algebraMap]; simp)
      rw [this, map_one, pow_zero, mul_one]
    · have : coeffInCenterRing A' R hSR e (algebraMap k A'.Sg 1) = 0 := Subtype.ext (by rw [coe_coeffInCenterRing_algebraMap, if_neg he]; rfl)
      rw [this, map_zero, zero_mul]
  map_mul' f g := by
    simp only [evalSeries]
    rw [← ChartSeriesEvaluation.tsum_antidiagonal_mul_pow_eq_mul (norm_apply_coeffInCenterRing_le_one A' R hSR hπ · f) (norm_apply_coeffInCenterRing_le_one A' R hSR hπ · g) ht]
    refine tsum_congr fun e => ?_
    rw [coeffInCenterRing_mul, map_sum]
    simp only [map_mul]
  map_zero' := by
    simp only [evalSeries]
    have : ∀ e, coeffInCenterRing A' R hSR e (0 : A'.Sg) = 0 := fun e => Subtype.ext (by
      rw [coe_coeffInCenterRing]; have : toField A' R hSR 0 = 0 := rfl; rw [this]; simp [FormalFlow.coeff, axisCoeff])
    simp [this]
  map_add' f g := by
    simp only [evalSeries]
    rw [← ChartSeriesEvaluation.tsum_add_mul_pow (norm_apply_coeffInCenterRing_le_one A' R hSR hπ · f) (norm_apply_coeffInCenterRing_le_one A' R hSR hπ · g) ht]
    refine tsum_congr fun e => ?_
    rw [coeffInCenterRing_add, map_add]
  commutes' r := by
    show evalSeries A' R hSR π t _ = _
    rw [evalSeries, tsum_eq_single 0 (fun e he => ?_)]
    · have : coeffInCenterRing A' R hSR 0 (algebraMap k A'.Sg r) = algebraMap k R.R r := Subtype.ext (by rw [coe_coeffInCenterRing_algebraMap]; simp)
      rw [this, AlgHom.commutes, pow_zero, mul_one]
    · have : coeffInCenterRing A' R hSR e (algebraMap k A'.Sg r) = 0 := Subtype.ext (by rw [coe_coeffInCenterRing_algebraMap, if_neg he]; rfl)
      rw [this, map_zero, zero_mul]

theorem evalAlgHom_apply (f : A'.Sg) : evalAlgHom A' R hSR hπ ht f = evalSeries A' R hSR π t f := rfl

end
end CenterRingSeries
end Desingularization.LogResolution.PushedBall.PushedRefinement

namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem flowTranslateTransfer_false_of_flowLetterEval (h : FlowLetterEvalAtAdmissiblePoint k Ω) : FlowTranslateTransfer k Ω false := by
  unfold FlowTranslateTransfer
  intro κg _ _ _ hB K p N n nA a FF ℓA X i A z hser hB₀ hzM hzρ hνρ hzν F R emb Zs A' hemb hmono hco hSg hZs hSR hZR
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
    rw [← X.C₁.centerSubalgebra_centerRing]
    exact ⟨g, hden.1 hg, h', hden.1 hh, h1, rfl⟩
  have h12 : X.C₁.R ≤ X.C₂.R := (X.hA i).le.1.1
  let embR : centerSubring X.C₂ →+* R.R :=
    { toFun := fun b => ⟨emb (b : K), (hemb (b : K) b.2).1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  let π₂ : centerSubring X.C₂ →+* Ω := (π : R.R →+* Ω).comp embR
  have hπ₂ : ∀ b : centerSubring X.C₂, π₂ b = π (embR b) := fun _ => rfl
  have hmono_pi : ∀ b : centerSubring X.C₂, X.C₂.IsMonomial ((b : K) : Ω) → ‖π (embR b)‖ = ‖((b : K) : Ω)‖ := by
    intro b hb
    rw [RingFormIffBallForm.norm_apply_eq_of_isMonomial_of_isInUnitBall R hπ _ (hmono _ hb).1]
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
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) 1) (Desingularization.HenselianFunctions.evalPoint π₂ fun _ => σ) := by
    refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) π₂ (fun r => ⟨RingFormIffBallForm.norm_le_one_of_isInUnitBall R hπ _, fun hr => ?_⟩) _
      (fun _ => hσ)
    have hr' : ‖((r : K) : Ω)‖ < 1 := by
      have : ‖((r : K) : Ω)‖₊ < 1 := hr
      exact_mod_cast this
    have h1 : ‖emb (r : K)‖ < 1 := (hemb (r : K) r.2).2 hr'
    have h2 : ‖π (embR r) - (embR r : Ω)‖ < 1 := (RingFormIffBallForm.normValuation_lt_one_iff _).1 (hπ.1.elim fun _ h => lt_of_le_of_lt (h.2 _) h.1)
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
    show emb (((zν * X.νA : centerSubring X.C₂)) : K) = emb z
    rw [Subring.coe_mul, hzνK]
  have hts : π₂ zν * σ = π zR * c'' := by
    rw [hzc, hσdef, ← hezR, ← hπ₂, map_mul]; ring
  have ht : ‖π zR * c''‖ < 1 := by
    rw [hzc, norm_mul, ← hezR]
    have hzz : ((zν * X.νA : centerSubring X.C₂) : K) = z := by rw [Subring.coe_mul, hzνK]
    have hm : ‖π (embR (zν * X.νA))‖ = ‖((z : K) : Ω)‖ := by
      rw [hmono_pi _ (by rw [hzz]; exact hzM), hzz]
    rw [hm]
    calc ‖((z : K) : Ω)‖ * ‖c‖ ≤ ‖((z : K) : Ω)‖ * X.ρA := by gcongr
      _ < 1 := hzρ'
  let ev := CenterRingSeries.evalAlgHom A' R hSR hπ ht
  have hSR' : A'.Sg ≤ R.R := fun x hx => hSR hx
  let π'' : A'.Sg →ₐ[k] Ω := π'.comp (Subalgebra.inclusion hSR')
  have hSgeq : A'.Sg = centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : K => emb f) '' {f | (f : Ω) ∈ A.Sg}) ⊔
      Algebra.adjoin k Zs) := SetLike.coe_injective hSg
  have hmemS : ∀ y ∈ Algebra.adjoin k ((fun f : K => emb f) '' {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin k Zs,
      y ∈ A'.Sg := fun y hy => by
    rw [hSgeq]; exact ⟨y, hy, 1, one_mem _, map_one _, (div_one y).symm⟩
  have hSle : Algebra.adjoin k ((fun f : K => emb f) '' {f | (f : Ω) ∈ A.Sg}) ⊔ Algebra.adjoin k Zs ≤
      ChartDynamics.GaussStableDynamics.equalizerSubalgebra ev π'' := by
    refine sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro _ ⟨b, hb, rfl⟩
      have hy : emb b ∈ A'.Sg := hmemS _ (le_sup_left (a := Algebra.adjoin k _) (Algebra.subset_adjoin ⟨b, hb, rfl⟩))
      refine (ChartDynamics.GaussStableDynamics.mem_equalizerSubalgebra ev π'').2 ⟨hy, ?_⟩
      let co : ℕ → centerSubring X.C₂ := fun e => ⟨PowerSeries.coeff e (A.τ b), h12 (hS1 _ (A.Sg_co b e hb))⟩
      let b₁ : centerSubring X.C₁ := ⟨b, hS1 _ hb⟩
      have hAL := h κg hB K A z (ℓA i) hser X.C₁ X.C₂ X.νA (X.TA i) (X.grΘ.2.2 i) X.G₁ X.full X.vff.1.2 (X.hA i) (fun x hx => hS1 x hx) zν hzνK hzν1
        π₂ σ hadm b₁ co hb (fun e => rfl)
      have hAxe : π' ⟨emb b, hSR' hy⟩ = X.TA i (Desingularization.HenselianFunctions.evalPoint π₂ fun _ => π₂ X.νA * c) b₁ :=
        hAx.2 π₂ (fun b' f hf => by rw [hπ₂]; congr 1; exact Subtype.ext hf.symm) b₁ ⟨emb b, hSR' hy⟩ rfl
      have hterm : ∀ e, π (CenterRingSeries.coeffInCenterRing A' R hSR e ⟨emb b, hy⟩) * (π zR * c'') ^ e =
          π₂ (co e) * (π₂ zν * σ) ^ e := by
        intro e
        rw [hts, hπ₂]
        congr 2
        apply Subtype.ext
        rw [CenterRingSeries.coe_coeffInCenterRing]
        exact hco b _ _ e rfl rfl
      show CenterRingSeries.evalSeries A' R hSR π (π zR * c'') ⟨emb b, hy⟩ = π' ⟨emb b, hSR' hy⟩
      rw [CenterRingSeries.evalSeries, tsum_congr hterm, hAL.tsum_eq, hAxe]
    · intro y hyZ
      have hy : y ∈ A'.Sg := hmemS _ (le_sup_right (b := Algebra.adjoin k Zs) (Algebra.subset_adjoin hyZ))
      refine (ChartDynamics.GaussStableDynamics.mem_equalizerSubalgebra ev π'').2 ⟨hy, ?_⟩
      show CenterRingSeries.evalSeries A' R hSR π (π zR * c'') ⟨y, hy⟩ = π' ⟨y, hSR' hy⟩
      have hfix := hZs (CenterRingSeries.toField A' R hSR ⟨y, hy⟩) hyZ
      rw [CenterRingSeries.evalSeries, tsum_eq_single 0 (fun e he => ?_)]
      · have : CenterRingSeries.coeffInCenterRing A' R hSR 0 ⟨y, hy⟩ = ⟨y, hSR' hy⟩ := Subtype.ext (by
          rw [CenterRingSeries.coe_coeffInCenterRing, RingFormIffBallForm.coeff_of_expansion_eq_C _ _ _ hfix, if_pos rfl]; rfl)
        rw [this, pow_zero, mul_one]
        exact (hAx.1 ⟨y, hSR' hy⟩ hyZ).symm
      · have : CenterRingSeries.coeffInCenterRing A' R hSR e ⟨y, hy⟩ = 0 := Subtype.ext (by
          rw [CenterRingSeries.coe_coeffInCenterRing, RingFormIffBallForm.coeff_of_expansion_eq_C _ _ _ hfix, if_neg he]; rfl)
        rw [this, map_zero, zero_mul]
  refine ⟨hAx.1, fun f f' hf hff' => ?_⟩
  let fs : A'.Sg := ⟨f, hf⟩
  refine ⟨fun e => CenterRingSeries.coeffInCenterRing A' R hSR e fs, fun e => rfl, ?_⟩
  have hE := ChartDynamics.GaussStableDynamics.mem_equalizerSubalgebra_of_centerSubalgebra ev π'' hSgeq hSle f hf
  obtain ⟨hf2, hE⟩ := (ChartDynamics.GaussStableDynamics.mem_equalizerSubalgebra ev π'').1 hE
  have hs := CenterRingSeries.hasSum_evalSeries A' R hSR hπ ht fs
  have e1 : CenterRingSeries.evalSeries A' R hSR π (π zR * c'') fs = π' f' := by
    have : f' = Subalgebra.inclusion hSR' ⟨f, hf2⟩ := Subtype.ext hff'.symm
    rw [this]
    exact hE
  rw [e1] at hs
  exact hs
end Desingularization.LogResolution.PushedBall.PushedRefinement
