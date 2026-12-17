import Desingularization.LogResolution.StableChartRefinement.CoordinateSeriesEvaluation
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FormalFlow
import Desingularization.LogResolution.ValuationCharts.TrivialValuationProductCharts
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.PushedBall.ChartSeriesEvaluation

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace ChartSeriesEvaluation
def axisRingCoordinate {L : IntermediateField k Ω} (A : FormalFlow L) (i : Fin A.D) : axisSubalgebra A := ⟨A.tt i, A.tt_mem i⟩

theorem ringHom_eq_of_eq_axisRingCoordinate_of_norm_sub_le {L : IntermediateField k Ω} (A : FormalFlow L) (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] (ψ₁ ψ₂ : axisSubalgebra A →+* Ω)
    (h1 : ∀ f, ‖ψ₁ f‖ ≤ 1) (ht : ∀ i, ψ₁ (axisRingCoordinate A i) = ψ₂ (axisRingCoordinate A i)) {θ : ℝ} (hθ : θ < 1) (hc : ∀ f, ‖ψ₁ f - ψ₂ f‖ ≤ θ) (f : axisSubalgebra A) :
    ψ₁ f = ψ₂ f := by
  have hq : ringExpChar Ω = p := by
    haveI : ExpChar Ω p := ExpChar.prime hp.out
    exact ringExpChar.eq Ω p
  have h0 : 0 ≤ θ := (norm_nonneg _).trans (hc 0)
  have key : ∀ n : ℕ, ∀ f, ‖ψ₁ f - ψ₂ f‖ ≤ θ ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      intro f
      obtain ⟨c, hcm, he⟩ := A.span f f.2
      have he' : f = ∑ I, (∏ i, axisRingCoordinate A i ^ (I i : ℕ)) * (⟨c I, hcm I⟩ : axisSubalgebra A) ^ ringExpChar Ω := by
        apply Subtype.ext
        rw [he]; simp [axisRingCoordinate]
      rw [he', map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
      have e1 : ψ₂ (∏ i, axisRingCoordinate A i ^ (I i : ℕ)) = ψ₁ (∏ i, axisRingCoordinate A i ^ (I i : ℕ)) := by simp [map_prod, map_pow, ht]
      rw [map_mul, map_mul, e1, ← mul_sub, map_pow, map_pow]
      have e2 : ∀ x y : Ω, x ^ ringExpChar Ω - y ^ ringExpChar Ω = (x - y) ^ p := fun x y => by rw [hq, sub_pow_char]
      rw [e2, norm_mul, norm_pow]
      calc _ ≤ 1 * (θ ^ (n + 1)) ^ p := by gcongr; exacts [h1 _, ih _]
        _ ≤ θ ^ (n + 1 + 1) := by
          rw [one_mul, ← pow_mul]
          exact pow_le_pow_of_le_one h0 hθ.le (by nlinarith [hp.out.two_le])
  have : ‖ψ₁ f - ψ₂ f‖ ≤ 0 := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 hθ).comp (Filter.tendsto_add_atTop_nat 1))
    fun n => key n f
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem norm_tsum_mul_pow_sub_coeff_zero_le_norm [CompleteSpace Ω] {a : ℕ → Ω} {ζ : Ω} (ha : ∀ e, ‖a e‖ ≤ 1) (hζ : ‖ζ‖ < 1) :
    ‖∑' e, a e * ζ ^ e - a 0‖ ≤ ‖ζ‖ := by
  rw [(summable_mul_pow ha hζ).tsum_eq_zero_add, pow_zero, mul_one, add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg ζ) fun e => ?_
  rw [norm_mul, norm_pow, pow_succ]
  exact (mul_le_of_le_one_left (by positivity) (ha _)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hζ.le))

def algHomOfRingHom (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)
    (π : centerSubring C →+* Ω) : C.R →ₐ[k] Ω :=
  { π.comp ({ toFun := fun f => ⟨⟨f, C.mem_of_mem_centerRing f.2⟩, f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
              map_add' := fun _ _ => rfl } : C.R →+* centerSubring C) with
    commutes' := fun c => by
      let φ : k →+* centerSubring C :=
        { toFun := fun c => ⟨algebraMap k L c, C.R.algebraMap_mem c⟩, map_one' := Subtype.ext (map_one _),
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _), map_zero' := Subtype.ext (map_zero _),
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
      obtain ⟨y, hy, hyc⟩ := (bot_le : (⊥ : Subfield Ω) ≤
        (RingHom.eqLocusField (π.comp φ) (algebraMap k Ω)).map (algebraMap k Ω)) (hk c)
      obtain rfl : y = c := (algebraMap k Ω).injective hyc
      exact hy }
end ChartSeriesEvaluation

theorem flowLetterEvalAtAdmissiblePoint : FlowLetterEvalAtAdmissiblePoint k Ω := by
  intro κ _ _ _ hB L A z ℓ hser C₁ C₂ ν T hgr hG₁ hF hSm hT hSg zν hzν hzν1 π₂ σ hadm b co hb hco
  classical
  have h12 : centerSubring C₁ ≤ centerSubring C₂ := fun _ hf => hT.le.1.1 hf
  have hS₂ : (A.Sg : Set Ω) ⊆ C₂.R := hSg.trans hT.le.1.1
  obtain ⟨p, hp, hch, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  haveI : CharP L p := (L.val : L →+* Ω).charP (L.val : L →+* Ω).injective p
  set π := Desingularization.HenselianFunctions.evalPoint π₂ (fun _ : Fin 1 => σ) with hπdef
  have hπC : ∀ x : centerSubring C₂, π (C x) = π₂ x := fun x => by simp [hπdef, Desingularization.HenselianFunctions.evalPoint]
  have hπX : π (X 0) = σ := by simp [hπdef, Desingularization.HenselianFunctions.evalPoint]
  have hπ1 : ∀ x : centerSubring C₂, ‖π₂ x‖ ≤ 1 := fun x => by rw [← hπC]; exact hadm.1 _
  have hσ : ‖σ‖ ≤ 1 := by rw [← hπX]; exact hadm.1 _
  have hzm : (C zν : MvPolynomial (Fin 1) (centerSubring C₂)) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (centerSubring C₂) 1 := Ideal.subset_span ⟨zν, by
      show ‖((zν : L) : Ω)‖₊ < 1
      have : ((‖((zν : L) : Ω)‖₊ : ℝ≥0) : ℝ) < 1 := by simpa using hzν1
      exact_mod_cast this, rfl⟩
  have hζ : ‖π₂ zν * σ‖ < 1 := by
    rw [norm_mul]
    have := hadm.2 _ hzm
    rw [hπC] at this
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hσ) this
  have hS₁ : ∀ f : axisSubalgebra A, (f : L) ∈ centerSubring C₁ := fun f => hSg f.2
  let incl : axisSubalgebra A →+* centerSubring C₁ :=
    { toFun := fun f => ⟨(f : L), hS₁ f⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let ψ₁ : axisSubalgebra A →+* Ω := (T π).comp incl
  let ψ₂ : axisSubalgebra A →+* Ω := evalSeriesRingHom A C₂ hS₂ hπ1 hζ
  have hψ₁ : ∀ f : axisSubalgebra A, ψ₁ f = T π ⟨(f : L), hS₁ f⟩ := fun _ => rfl
  have hbd : ∀ x : centerSubring C₁, ‖T π x - π₂ (Subring.inclusion h12 x)‖ < 1 ∧ ‖T π x‖ ≤ 1 := fun x => by
    have := IsPresentedFunction.norm_sub_lt_one_and_norm_le_one (hT.hf x (Subring.inclusion h12 x) rfl) π hadm
    rwa [hπC] at this
  let P : L →ₐ[k] Ω := L.val
  have hP : IsIsometricPoint (Desingularization.restrict (normValuation Ω) L) P := fun _ => rfl
  obtain ⟨s₀, hs1, hs2⟩ := hB.gauss L hSm 1 1 fun _ => one_pos
  have hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s₀ := by
    refine ⟨fun i => le_of_eq (congrArg (fun x : ℝ≥0 => (x : ℝ)) (hs1 i)), fun q d => ?_⟩
    have := hs2 (MvPolynomial.map (Desingularization.restrict (normValuation Ω) L).integer.subtype q) d
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, coeff_map, eval₂_map] at this
    exact this
  have hOver : PreservesValuation (normValuation Ω) P := fun f => hP f
  let π₀ := Desingularization.HenselianFunctions.evalPoint (restrictPoint P (centerSubring C₂)) fun l => P (ν : L) * s₀ l
  have hν0 : (ν : L) ≠ 0 := fun h => hT.mono.ne_zero (by rw [h]; rfl)
  have ht : ∀ i, ψ₁ (axisRingCoordinate A i) = ψ₂ (axisRingCoordinate A i) := by
    intro i
    obtain ⟨d, hd⟩ := A.poly i
    have hz : ∀ e, d < e → coeffInChartRing A C₂ hS₂ (axisRingCoordinate A i) e = 0 := fun e he => by
      apply Subtype.ext
      rw [coe_coeffInChartRing, ZeroMemClass.coe_zero]
      have h := hd e he
      unfold axisCoeff at h
      exact_mod_cast h
    have hzL : ∀ e, d < e → PowerSeries.coeff e (A.τ (A.tt i)) = 0 := fun e he => by
      have := congrArg (fun x : centerSubring C₂ => (x : L)) (hz e he)
      simpa [coe_coeffInChartRing, axisRingCoordinate] using this
    set c := coeffInChartRing A C₂ hS₂ (axisRingCoordinate A i) with hcdef
    let q : MvPolynomial (Fin 1) (centerSubring C₂) := ∑ e ∈ Finset.range (d + 1), C (c e) * (C zν * X 0) ^ e
    have hq : ∀ π' : MvPolynomial (Fin 1) (centerSubring C₂) →+* Ω,
        π' q = ∑ e ∈ Finset.range (d + 1), π' (C (c e)) * (π' (C zν) * π' (X 0)) ^ e := fun π' => by
      simp [q, map_sum, map_mul, map_pow]
    let t1 : centerSubring C₁ := ⟨A.tt i, hS₁ (axisRingCoordinate A i)⟩
    have h0 : T π₀ t1 = π₀ q := by
      rw [hT.act P s₀ hP hs₀.1, hq]
      have hs := hser P s₀ hOver hs₀.1 (A.tt i) (A.tt_mem i)
      have hs' : HasSum (fun e => P (PowerSeries.coeff e (A.τ (A.tt i))) * (P z * s₀ 0) ^ e)
          (∑ e ∈ Finset.range (d + 1), P (PowerSeries.coeff e (A.τ (A.tt i))) * (P z * s₀ 0) ^ e) :=
        hasSum_sum_of_ne_finset_zero fun e he => by
          rw [Finset.mem_range, not_lt] at he
          rw [hzL e (by omega), map_zero, zero_mul]
      have e1 := hs.unique hs'
      rw [show (restrictPoint (ℓ.act P s₀) (centerSubring C₁)) t1 = ℓ.act P s₀ (A.tt i) from rfl, e1]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [π₀, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', restrictPoint, RingHom.comp_apply,
        Subring.coe_subtype, RingHom.coe_coe]
      rw [← hzν, map_mul]
      rw [mul_assoc (P (zν : L))]
      rfl
    have key := IsPresentedFunction.eq_of_eq_at_gaussPoint p (g := groundIn ℓ.gr (centerSubring C₂)) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.isThickPBasisRing_comap_chartRing p hk C₂ hF) (P : L →+* Ω) hP s₀ ν hν0 (C₂.valuation_le_one ν.2) hs₀
      (f := fun π' => T π' t1) (f' := fun π' => π' q)
      ⟨_, hT.hf t1 (Subring.inclusion h12 t1) rfl⟩ ⟨q, IsPresentedFunction.const q⟩ h0 π hadm
    rw [hψ₁]
    refine key.trans ?_
    rw [hq, evalSeriesRingHom_apply, tsum_eq_sum (s := Finset.range (d + 1)) fun e he => by
      rw [Finset.mem_range, not_lt] at he
      rw [show coeffInChartRing A C₂ hS₂ (axisRingCoordinate A i) e = 0 from hz e (by omega), map_zero, zero_mul]]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hπC, hπC, hπX]
  have hw : Henselization.IsTrivialOn k Ω (normValuation Ω) := fun c hc => NNReal.eq (by simpa using hB.triv c hc)
  obtain ⟨θ₀, hθ₀, hl⟩ := hT.lnk π hadm
  obtain ⟨θ₁, hθ₁, hu⟩ := TrivialOnGroundField.uniformlyCloseOfLinked_of_isTrivialOn hw κ L C₁ hG₁ Ω (normValuation Ω) (algHomOfRingHom hk C₁ (π₂.comp (Subring.inclusion h12)))
    (algHomOfRingHom hk C₁ (T π)) (fun f => ⟨hπ1 _, fun h => by
      have := hadm.2 (C (Subring.inclusion h12 ⟨⟨f, C₁.mem_of_mem_centerRing f.2⟩, f.2⟩)) (Ideal.subset_span ⟨Subring.inclusion h12 ⟨⟨f, C₁.mem_of_mem_centerRing f.2⟩, f.2⟩, h, rfl⟩)
      rw [hπC] at this; exact this⟩) (fun f => (hbd _).1)
    ⟨θ₀.toNNReal, by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']; exact max_lt hθ₀ one_pos, fun f hf => by
      have := hl ⟨⟨f, C₁.mem_of_mem_centerRing f.2⟩, f.2⟩ (Subring.inclusion h12 ⟨⟨f, C₁.mem_of_mem_centerRing f.2⟩, f.2⟩) (by rw [hgr]; exact hf) rfl
      rw [hπC] at this
      exact this.trans (Real.le_coe_toNNReal θ₀)⟩
  have hall := ringHom_eq_of_eq_axisRingCoordinate_of_norm_sub_le A p ψ₁ ψ₂ (fun f => (hbd _).2) ht (θ := max θ₁ ‖π₂ zν * σ‖) (max_lt hθ₁ hζ) fun f => by
    let x : centerSubring C₂ := Subring.inclusion h12 ⟨f, hS₁ f⟩
    have h1 : ‖ψ₁ f - π₂ x‖ ≤ θ₁ := hu ⟨((f : L) : Ω), hS₁ f⟩
    have h2 : ‖ψ₂ f - π₂ x‖ ≤ ‖π₂ zν * σ‖ := by
      have h := norm_tsum_mul_pow_sub_coeff_zero_le_norm (a := fun e => π₂ (coeffInChartRing A C₂ hS₂ f e)) (fun e => hπ1 _) hζ
      have e0 : coeffInChartRing A C₂ hS₂ f 0 = x := Subtype.ext (coe_coeffInChartRing_zero_eq_self A C₂ hS₂ f)
      rw [e0] at h; exact h
    have e : ψ₁ f - ψ₂ f = (ψ₁ f - π₂ x) + -(ψ₂ f - π₂ x) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h1 (by rwa [norm_neg]))
  let b' : axisSubalgebra A := ⟨(b : L), hb⟩
  have hcoe : ∀ e, co e = coeffInChartRing A C₂ hS₂ b' e := fun e => Subtype.ext (Subtype.ext (hco e))
  have hsum := (summable_mul_pow (a := fun e => π₂ (co e)) (fun e => hπ1 _) hζ).hasSum
  have e1 : T π b = ∑' e, π₂ (coeffInChartRing A C₂ hS₂ b' e) * (π₂ zν * σ) ^ e := hall b'
  rw [e1]
  convert hsum using 1
  exact tsum_congr fun e => by rw [hcoe]

end Desingularization.LogResolution.PushedBall
