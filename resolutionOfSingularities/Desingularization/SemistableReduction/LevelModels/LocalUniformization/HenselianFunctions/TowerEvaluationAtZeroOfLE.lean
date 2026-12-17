import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerEvaluationAtZero
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationPointExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalIdempotent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartsResidueCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AutomorphismLetters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem isGround_of_isLargeExtension (hB : IsLargeExtension k Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground

theorem isIsometricPoint_val : IsIsometricPoint (adjoinValuation K a) (adjoinParams K a).val := fun _ => rfl

namespace ProductAtlas
variable (S : ProductAtlas K a)

def adjoinedToChartRing {C : ValuationChart (normValuation Ω) K} (C' : ValuationChart (normValuation Ω) (adjoinParams K a)) (hC' : C'.R = productChartRing C a) : C'.R →+* S.𝒜.R (S.eA.symm C) where
  toFun x := ⟨⟨x, mem_adjoinParams_of_mem_productChartRing C x (hC'.le x.2)⟩, ((S.same_chart C).mem _).2 (hC'.le x.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end ProductAtlas

noncomputable def evalZeroOfLE {L : Type u} [Field L] {R R' : Subring L} (h : R ≤ R') : MvPolynomial (Fin e) R →+* R' :=
  (evalZero R').comp (MvPolynomial.map (Subring.inclusion h))

theorem comp_evalZeroOfLE {L : Type u} [Field L] {R R' : Subring L} (h : R ≤ R') (π : R' →+* Ω) :
    π.comp (evalZeroOfLE (e := e) h) = evalPoint (π.comp (Subring.inclusion h)) 0 := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalZeroOfLE, evalZero, evalPoint]
  · intro l; simp [evalZeroOfLE, evalZero, evalPoint]

theorem evalZeroOfLE_mem_ltOneIdeal {L : Type u} [Field L] {v : Valuation L ℝ≥0} {R R' : Subring L} (h : R ≤ R') (hR' : R' ≤ v.integer) :
    ∀ x ∈ extendedMaximalIdeal v R e, evalZeroOfLE h x ∈ ltOneIdeal v R' hR' := by
  intro x hx
  have : extendedMaximalIdeal v R e ≤ (ltOneIdeal v R' hR').comap (evalZeroOfLE h) := by
    rw [extendedMaximalIdeal, Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    show evalZeroOfLE h (C r) ∈ ltOneIdeal v R' hR'
    simpa [evalZeroOfLE, evalZero, mem_ltOneIdeal_iff] using hr
  exact this hx

theorem familyLetter_extension_evalPoint_zero_apply (hB : IsLargeExtension k Ω) (hG : IsGaussTuple (normValuation Ω) K.val a 1) (S : ProductAtlas K a) (Lt : AdjoinedLetters K a FF ℓA Θ Θi)
    {i j : S.𝒜.ι} (b : Bool) (t : Fin n) {ν : S.𝒜.R j}
    {T : (MvPolynomial (Fin e) (S.𝒜.R j) →+* Ω) → (S.𝒜.R i →+* Ω)} (hT : IsLetterExtension S.𝒜 (Lt.φ' b t) i j ν T)
    {C : ValuationChart (normValuation Ω) K} (hle : S.𝒜.R j ≤ S.𝒜.R (S.eA.symm C))
    (S' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hCS : productChartRing C a ≤ S') (hS' : (S' : Set Ω) = localHenselization (normValuation Ω) (productChartRing C a))
    (π : S' →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsCentredPoint S' C.x π) (f : S.𝒜.R i) (f' : S')
    (hf : (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) ((f : adjoinParams K a) : Ω)) :
    T (evalPoint ((toRingHom (S.same_chart C) (π.comp (Subalgebra.inclusion hCS))).comp (Subring.inclusion hle)) 0) f = π f' := by
  have hw := isGround_of_isLargeExtension hB
  obtain ⟨C', hC'R, -⟩ := existsProductChart hw K (S.eA (S.eA.symm C)) N a hG
  rw [S.eA.apply_symm_apply] at hC'R
  have hC'S : C'.R ≤ S' := hC'R ▸ hCS
  have hS'' : (S' : Set Ω) = localHenselization (normValuation Ω) C'.R := by rw [hS', hC'R]
  obtain ⟨-, -, h3⟩ := chartPointsExtendToHenselization_of_isGround hw (adjoinParams K a) C' S' hC'S hS''
  obtain ⟨F, z₀, -, hF, hFπ⟩ := h3 f'
  obtain ⟨⟨S₀, hS₀, -, hS₀1, -⟩, -⟩ := chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartRingsNormal hw) (adjoinParams K a) C'
  set iC := S.eA.symm C
  have hRC : S.𝒜.R iC ≤ (adjoinValuation K a).integer := S.𝒜.R_le iC
  obtain ⟨⟨τ, hτ1, -, hτ3⟩, -, hact⟩ := hT
  obtain ⟨c, hc⟩ := hτ3 f
  have hF₁ : IsHenselianFunctionWithResidue (extendedMaximalIdeal (adjoinValuation K a) (S.𝒜.R j) e) (fun π' => T π' f) (MvPolynomial.C c) :=
    hτ1 f (MvPolynomial.C c) hc.symm
  have hG₁ := henselianFunction_comp (evalZeroOfLE (e := e) hle) (evalZeroOfLE_mem_ltOneIdeal hle hRC) hF₁
  have hψ : ∀ x ∈ Ideal.span {f : C'.R | ‖(f : Ω)‖ < 1}, S.adjoinedToChartRing C' hC'R x ∈ ltOneIdeal (adjoinValuation K a) (S.𝒜.R iC) hRC := by
    intro x hx
    have : Ideal.span {f : C'.R | ‖(f : Ω)‖ < 1} ≤ (ltOneIdeal (adjoinValuation K a) (S.𝒜.R iC) hRC).comap (S.adjoinedToChartRing C' hC'R) := by
      rw [Ideal.span_le]
      intro y hy
      show S.adjoinedToChartRing C' hC'R y ∈ ltOneIdeal (adjoinValuation K a) (S.𝒜.R iC) hRC
      rw [mem_ltOneIdeal_iff]
      change ‖(y : Ω)‖₊ < 1
      exact_mod_cast hy
    exact this hx
  have hG₂ := henselianFunction_comp (S.adjoinedToChartRing C' hC'R) hψ hF
  have hval : IsCentredPoint S' ![] S'.val := by
    refine ⟨fun g => ?_, fun i => Fin.elim0 i⟩
    have hg : (g : Ω) ∈ S₀ := by
      change (g : Ω) ∈ (S₀ : Set Ω); rw [hS₀, ← hS'']; exact g.2
    have h1 : ‖(g : Ω)‖₊ ≤ 1 := hS₀1 _ hg
    exact ⟨by exact_mod_cast h1, id⟩
  have key := eq_of_henselian_eq_at_point S.𝒜 iC (isIsometricPoint_val (K := K) (a := a)) hG₁ hG₂ ?_
    (toRingHom (S.same_chart C) (π.comp (Subalgebra.inclusion hCS))) ?_
  · simp only [comp_evalZeroOfLE] at key
    rw [key]
    have e1 : (toRingHom (S.same_chart C) (π.comp (Subalgebra.inclusion hCS))).comp (S.adjoinedToChartRing C' hC'R) =
        ((π.comp (Subalgebra.inclusion hC'S) : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : C'.R →+* Ω) := by
      ext x; rfl
    rw [e1]
    exact hFπ π ⟨hπ.1, fun i => Fin.elim0 i⟩
  · simp only [comp_evalZeroOfLE]
    have e0 : (0 : Fin e → Ω) = fun l => (adjoinParams K a).val (ν : adjoinParams K a) * (0 : Fin e → Ω) l := by
      funext l; simp
    have h1 := congrArg (fun g : S.𝒜.R i →+* Ω => g f) (hact (adjoinParams K a).val 0 isIsometricPoint_val (fun l => by simp))
    have e2 : (restrictPoint (adjoinParams K a).val (S.𝒜.R iC)).comp (Subring.inclusion hle) = restrictPoint (adjoinParams K a).val (S.𝒜.R j) := by
      ext x; rfl
    rw [e2, e0]
    rw [h1]
    have e3 : (restrictPoint (adjoinParams K a).val (S.𝒜.R iC)).comp (S.adjoinedToChartRing C' hC'R) =
        ((S'.val.comp (Subalgebra.inclusion hC'S) : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : C'.R →+* Ω) := by
      ext x; rfl
    rw [e3, hFπ S'.val hval]
    change ((Lt.φ' b t).act (adjoinParams K a).val 0) f = (f' : Ω)
    rw [Lt.hφ b t (adjoinParams K a).val 0 AlgEquiv.refl (fun _ => rfl) (fun _ => rfl) f, hf]
    rfl
  · refine isAdmissiblePoint_ltOneIdeal_of_mem_centredPoints ((S.toRingHom_mem_centredPoints_iff iC (S.same_chart C) C.x (S.mem_X_iff_mem_range_boundaryCoord C) _).2 ⟨fun g => hπ.1 _, fun l g hg => hπ.2 l _ hg⟩)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
