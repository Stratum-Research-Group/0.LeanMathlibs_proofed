import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HassePartialSums
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ZerosIntegralOverCompletion : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (Ψ : ℕ → Ω),
      (∀ j, Ψ j ∈ closureSubfield w (l : Set Ω) ∧ w (Ψ j) ≤ 1) → (∃ j, Ψ j ≠ 0) →
      ∀ z : Ω, w z < 1 → ValuationHasSum w (fun j => Ψ j * z ^ j) 0 → IsIntegral (closureSubfield w (l : Set Ω)) z

def ExistsKrasnerApproximationOfUnstableDiscs : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (U : Ω), ThickLocalUniformization.IsFFinite κ p → IsTriviallyValued w κ →
    Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l) → Transcendental l U → w U < 1 →
    (∃ τ, IsIntegral (closureSubfield w (l : Set Ω)) τ ∧ w (U - τ) < infDist w U l) →
    ¬ StableDiscsNear w (closureSubfield w (l : Set Ω)) U (infDist w U l) →
    (∃ c : Ω, (∀ i, ((minpoly (closureSubfield w (l : Set Ω)) c).map (closureSubfield w (l : Set Ω)).subtype).coeff i ∈ l) ∧
      (derivative ((minpoly (closureSubfield w (l : Set Ω)) c).map (closureSubfield w (l : Set Ω)).subtype)).eval c ≠ 0 ∧
      (∀ z, ((minpoly (closureSubfield w (l : Set Ω)) c).map (closureSubfield w (l : Set Ω)).subtype).eval z = 0 → z ≠ c →
        w (U - c) < w (c - z)) ∧
      w (U - c) < infDist w U l) ∨
    ∃ (j : ℕ) (a : Ω), 1 ≤ j ∧ a ∉ l ∧ w (U ^ p ^ j - a) < infDist w U l ^ p ^ j ∧
      (∀ i, ((minpoly (closureSubfield w (l : Set Ω)) a).map (closureSubfield w (l : Set Ω)).subtype).coeff i ∈ l) ∧
      (derivative ((minpoly (closureSubfield w (l : Set Ω)) a).map (closureSubfield w (l : Set Ω)).subtype)).eval a ≠ 0 ∧
      (∀ z, ((minpoly (closureSubfield w (l : Set Ω)) a).map (closureSubfield w (l : Set Ω)).subtype).eval z = 0 → z ≠ a →
        infDist w U l ^ p ^ j ≤ w (a - z)) ∧
      infDist w U (IntermediateField.adjoin κ ((l : Set Ω) ∪ {a}) : Set Ω) = infDist w U l ∧
      (∀ j' < j, 1 ≤ j' → ∀ b ∈ IntermediateField.adjoin κ ((l : Set Ω) ∪ {a}),
        infDist w U l ^ p ^ j' ≤ w (U ^ p ^ j' - b)) ∧
      StableDiscsNear w (closureSubfield w (IntermediateField.adjoin κ ((l : Set Ω) ∪ {a}) : Set Ω)) U (infDist w U l)

variable {p}

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

private theorem mem_baseField_and_le_one_of_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) {x : Ω}
    (hx : x ∈ S.ambientSubring) : x ∈ l ∧ w x ≤ 1 := by
  obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
  obtain ⟨_, _, _, hle, _, _, _⟩ := S.regm
  exact ⟨y.2, hle ⟨y, hy⟩⟩

private theorem exists_mem_ne_zero_mul_coeff_le_one {κ : Subfield Ω} (l : IntermediateField κ Ω) (f₀ : Polynomial Ω)
    (hf : ∀ i, f₀.coeff i ∈ l) : ∃ lam : Ω, lam ∈ l ∧ lam ≠ 0 ∧ ∀ i, w (lam * f₀.coeff i) ≤ 1 := by
  classical
  by_cases h0 : f₀ = 0
  · exact ⟨1, l.one_mem, one_ne_zero, fun i => by simp [h0]⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image f₀.support (fun i => w (f₀.coeff i))
    (Polynomial.support_nonempty.2 h0)
  have hne : f₀.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.1 hi₀
  refine ⟨(f₀.coeff i₀)⁻¹, inv_mem (hf i₀), inv_ne_zero hne, fun i => ?_⟩
  by_cases hi : i ∈ f₀.support
  · have hpos : 0 < w (f₀.coeff i₀) := (Valuation.pos_iff w).2 hne
    rw [map_mul, map_inv₀, inv_mul_le_iff₀ hpos, mul_one]
    exact hmax i hi
  · rw [Polynomial.notMem_support_iff.1 hi, mul_zero, map_zero]; exact zero_le

private theorem exists_refinesMonomially_mul_coeff_mem_ambientSubring (hRef : ExistsRefinedChartWithMonomials.{u} p) [IsAlgClosed Ω] (hc : ThickLocalUniformization.IsCompleteValuation w)
    {κ₀ : Subfield Ω} {K₀ : Set Ω} {n r₀ d₀ : ℕ} {ψ : Ω}
    (hE : ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n) (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (f₀ : Polynomial Ω)
    (hf : ∀ i, f₀.coeff i ∈ σ.l) :
    ∃ (Sp : CoordinateChart p w σ.κ σ.l) (lam : Ω), lam ≠ 0 ∧ RefinesMonomially p w σ.ch Sp ∧
      ∀ i, (C lam * f₀).coeff i ∈ Sp.ambientSubring := by
  classical
  obtain ⟨lam, hlam, hlam0, hle⟩ := exists_mem_ne_zero_mul_coeff_le_one (w := w) σ.l f₀ hf
  have htr : Algebra.trdeg σ.κ σ.l = n := by
    have := σ.trdeg
    rw [Nat.cast_add, Nat.cast_one] at this
    exact Cardinal.add_one_inj.1 this
  have hMonomialChartUniformization : Desingularization.MonomialChartUniformization σ.κ (Desingularization.restrict w σ.l) := hE σ.κ σ.ffin σ.l (Desingularization.restrict w σ.l) σ.vff σ.thick htr
  obtain ⟨Sp, hRefinement, hG, -⟩ := hRef Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick hMonomialChartUniformization σ.ch
    (f₀.support.image fun i => lam * f₀.coeff i) ∅ (by
      intro g hg
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
      exact ⟨mul_mem hlam (hf i), hle i⟩) (by simp)
  refine ⟨Sp, lam, hlam0, hRefinement, fun i => ?_⟩
  rw [coeff_C_mul]
  by_cases hi : i ∈ f₀.support
  · exact hG _ (Finset.mem_image.2 ⟨i, hi, rfl⟩)
  · rw [Polynomial.notMem_support_iff.1 hi, mul_zero]; exact Sp.ambientSubring.zero_mem

private noncomputable def stepRecordOfChart {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (k : Fin 4) (Sp : CoordinateChart p w σ.κ σ.l) (c a : Ω) (j : ℕ)
    (f : Polynomial Ω) : StepRecord p w σ.toUniformizationState :=
  { kind := k, adj := false, Sp := Sp, c := c, b := 0, a := a, j := j, f := f, β := 0, h := 0, δ₀ := 0,
    DDw := fun _ g => g, sig := Sp.ambientSubring.subtype, wc := 0, wlog := false, e := 0, ζ := 0, xn := 0 }

private theorem eval_map_subtype_minpoly_self (E : Subfield Ω) (c : Ω) :
    ((minpoly E c).map E.subtype).eval c = 0 := by
  rw [eval_map]
  exact minpoly.aeval E c

private theorem exists_isIntegral_closureSubfield_lt_infDist (hRho : DistToAlgebraicNotAttained.{u} p) (hW : ZerosIntegralOverCompletion.{u} p) [IsAlgClosed Ω]
    (hc : ThickLocalUniformization.IsCompleteValuation w) {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (hψ : ψ ≠ 0)
    (hF : ∃ F : Subfield Ω, (F : Set Ω) = K₀) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (hpos : 0 < σ.potential) :
    ∃ τ, IsIntegral (closureSubfield w (σ.l : Set Ω)) τ ∧ w (σ.U - τ) < infDist w σ.U σ.l := by
  classical
  have hpos' := hpos
  unfold UniformizationState.potential potential at hpos'
  simp only [lt_iSup_iff] at hpos'
  obtain ⟨Z, m, hZ, hsum⟩ := hpos'
  have hsum' : 0 < ∑ z ∈ Z, m z := by exact_mod_cast hsum
  obtain ⟨z, hzZ, hmz⟩ := Finset.sum_pos_iff.1 hsum'
  obtain ⟨hreg, hord⟩ := hZ z hzZ
  have h0 : ValuationHasSum w (fun j => σ.Ψ j * z ^ j) 0 := by
    have := hord 0 hmz
    simpa using this
  have hcoef : ∀ j, σ.Ψ j ∈ closureSubfield w (σ.l : Set Ω) ∧ w (σ.Ψ j) ≤ 1 := by
    intro j
    obtain ⟨r, -, hlim⟩ := σ.hΨ j
    constructor
    · apply Subfield.subset_closure
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hlim ε hε
      exact ⟨(r N₀ : Ω), (mem_baseField_and_le_one_of_mem_ambientSubring σ.ch (r N₀).2).1, hN₀ N₀ le_rfl⟩
    · obtain ⟨N₀, hN₀⟩ := hlim 1 one_pos
      have h1 := hN₀ N₀ le_rfl
      have h2 := (mem_baseField_and_le_one_of_mem_ambientSubring σ.ch (r N₀).2).2
      have : σ.Ψ j = (σ.Ψ j - r N₀) + r N₀ := by ring
      rw [this]
      exact le_trans (w.map_add _ _) (max_le h1.le h2)
  have hne : ∃ j, σ.Ψ j ≠ 0 := by
    by_contra h
    push Not at h
    have hwψ : 0 < w ψ := (Valuation.pos_iff w).2 hψ
    obtain ⟨N, hN⟩ := σ.hψ (w ψ) hwψ
    have := hN N le_rfl
    simp [h] at this
  have hzi := hW Ω w hc σ.κ σ.l σ.Ψ hcoef hne z hreg.1 h0
  have hlt := hRho Ω w hc κ₀ K₀ n₀ r₀ d₀ ψ σ hF z hzi
  have : Nonempty {x : Ω // IsIntegral (closureSubfield w (σ.l : Set Ω)) x} := ⟨⟨z, hzi⟩⟩
  obtain ⟨τ, hτ⟩ := exists_lt_of_ciInf_lt hlt
  refine ⟨τ, τ.2, lt_of_lt_of_le hτ ?_⟩
  apply le_ciInf
  intro c
  exact (hreg.2 c c.2).le

end

theorem existsRecentreOrAdjoinData_of_distToAlgebraicNotAttained (hRho : DistToAlgebraicNotAttained.{u} p) (hRef : ExistsRefinedChartWithMonomials.{u} p) (hW : ZerosIntegralOverCompletion.{u} p)
    (hA : ExistsKrasnerApproximationOfUnstableDiscs.{u} p) : ExistsRecentreOrAdjoinData.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ hpos hns
  classical
  have hτ := exists_isIntegral_closureSubfield_lt_infDist hRho hW hc hψ hF σ hpos
  rcases hA Ω w hc σ.κ σ.l σ.U σ.ffin σ.triv σ.vff σ.thick σ.Utr σ.hU hτ hns with
    ⟨c, hcl, hder, hroots, hlt⟩ | ⟨j, a, hj, hal, hqa, hcl, hder, hroots, hd, hmin, hst⟩
  · left
    set f₀ := (minpoly (closureSubfield w (σ.l : Set Ω)) c).map (closureSubfield w (σ.l : Set Ω)).subtype with hf₀
    obtain ⟨Sp, lam, hlam, hRefinement, hco⟩ := exists_refinesMonomially_mul_coeff_mem_ambientSubring hRef hc hE σ f₀ hcl
    refine ⟨stepRecordOfChart σ 0 Sp c 0 0 (C lam * f₀), rfl, hRefinement, hco, ⟨lam, hlam, rfl⟩, ?_, ?_, ?_, hlt⟩
    · show (C lam * f₀).eval c = 0
      rw [eval_mul, eval_C, hf₀, eval_map_subtype_minpoly_self, mul_zero]
    · show (derivative (C lam * f₀)).eval c ≠ 0
      rw [derivative_C_mul, eval_mul, eval_C]
      exact mul_ne_zero hlam hder
    · intro z hz hzc
      apply hroots z _ hzc
      have hz' : (C lam * f₀).eval z = 0 := hz
      rw [eval_mul, eval_C] at hz'
      exact (mul_eq_zero.1 hz').resolve_left hlam
  · right
    set f₀ := (minpoly (closureSubfield w (σ.l : Set Ω)) a).map (closureSubfield w (σ.l : Set Ω)).subtype with hf₀
    obtain ⟨Sp, lam, hlam, hRefinement, hco⟩ := exists_refinesMonomially_mul_coeff_mem_ambientSubring hRef hc hE σ f₀ hcl
    refine ⟨stepRecordOfChart σ 3 Sp 0 a j (C lam * f₀), rfl, hRefinement, hj, hal, hqa, hco, ⟨lam, hlam, rfl⟩, ?_, ?_, ?_,
      hd, hmin, hst⟩
    · show (C lam * f₀).eval a = 0
      rw [eval_mul, eval_C, hf₀, eval_map_subtype_minpoly_self, mul_zero]
    · show (derivative (C lam * f₀)).eval a ≠ 0
      rw [derivative_C_mul, eval_mul, eval_C]
      exact mul_ne_zero hlam hder
    · intro z hz hza
      apply hroots z _ hza
      have hz' : (C lam * f₀).eval z = 0 := hz
      rw [eval_mul, eval_C] at hz'
      exact (mul_eq_zero.1 hz').resolve_left hlam

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
