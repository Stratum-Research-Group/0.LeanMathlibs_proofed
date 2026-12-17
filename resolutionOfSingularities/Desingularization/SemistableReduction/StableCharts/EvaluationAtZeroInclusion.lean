import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.EvaluationAtZero
import Desingularization.SemistableReduction.StableCharts.HenselizationPointExtension
import Desingularization.SemistableReduction.StableCharts.ChartHenselizationClosed
import Desingularization.SemistableReduction.StableCharts.ResidueProductChart
import Desingularization.SemistableReduction.StableCharts.HenselizationSubalgebras
import Desingularization.SemistableReduction.EquivariantFamilies.AutomorphismAction
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem normValuation_algebraMap_eq_one (hB : LargeField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 :=
  Desingularization.SemistableReduction.EquivariantActions.ActionExtension.isTrivialOnBase_of_largeField hB

theorem isPointOverValuation_val : IsPointOverValuation (adjoinValuation K a) (adjoinTuple K a).val := fun _ => rfl

namespace ProductChartAtlas
variable (S : ProductChartAtlas K a)

def toAtlasLocalRing {C : MonomialChart (normValuation Ω) K} (C' : MonomialChart (normValuation Ω) (adjoinTuple K a)) (hC' : C'.R = productChartRing C a) : C'.R →+* S.𝒜.R (S.eA.symm C) where
  toFun x := ⟨⟨x, mem_adjoinTuple_of_mem_productChartRing C x (hC'.le x.2)⟩, ((S.sameElements_chartRing_productChartRing C).mem _).2 (hC'.le x.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end ProductChartAtlas

noncomputable def evalZeroOfLE {L : Type u} [Field L] {R R' : Subring L} (h : R ≤ R') : MvPolynomial (Fin e) R →+* R' :=
  (evalZero R').comp (MvPolynomial.map (Subring.inclusion h))

theorem comp_evalZeroInclusion_eq_evalPoint_zero {L : Type u} [Field L] {R R' : Subring L} (h : R ≤ R') (π : R' →+* Ω) :
    π.comp (evalZeroOfLE (e := e) h) = Desingularization.HenselianFunctions.evalPoint (π.comp (Subring.inclusion h)) 0 := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalZeroOfLE, evalZero, Desingularization.HenselianFunctions.evalPoint]
  · intro l; simp [evalZeroOfLE, evalZero, Desingularization.HenselianFunctions.evalPoint]

theorem evalZeroInclusion_mem_idealValuationLtOne_of_mem {L : Type u} [Field L] {v : Valuation L ℝ≥0} {R R' : Subring L} (h : R ≤ R') (hR' : R' ≤ v.integer) :
    ∀ x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e, evalZeroOfLE h x ∈ idealValuationLtOne v R' hR' := by
  intro x hx
  have : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e ≤ (idealValuationLtOne v R' hR').comap (evalZeroOfLE h) := by
    rw [Desingularization.HenselianFunctions.maximalIdealMvPolynomial, Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    show evalZeroOfLE h (C r) ∈ idealValuationLtOne v R' hR'
    simpa [evalZeroOfLE, evalZero, mem_idealValuationLtOne_iff] using hr
  exact this hx

theorem extension_phiLetter_evalPoint_zero_eq_centredPoint (hB : LargeField k Ω) (hG : IsGaussTuple (normValuation Ω) K.val a 1) (S : ProductChartAtlas K a) (Lt : ExtendedLetters K a FF ℓA Θ Θi)
    {i j : S.𝒜.ι} (b : Bool) (t : Fin n) {ν : S.𝒜.R j}
    {T : (MvPolynomial (Fin e) (S.𝒜.R j) →+* Ω) → (S.𝒜.R i →+* Ω)} (hT : IsActionExtension S.𝒜 (Lt.φ' b t) i j ν T)
    {C : MonomialChart (normValuation Ω) K} (hle : S.𝒜.R j ≤ S.𝒜.R (S.eA.symm C))
    (S' : Subalgebra k Ω) (hCS : productChartRing C a ≤ S') (hS' : (S' : Set Ω) = localHenselization (normValuation Ω) (productChartRing C a))
    (π : S' →ₐ[k] Ω) (hπ : IsCentredPoint S' C.x π) (f : S.𝒜.R i) (f' : S')
    (hf : (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) ((f : adjoinTuple K a) : Ω)) :
    T (Desingularization.HenselianFunctions.evalPoint ((pointRingHom (S.sameElements_chartRing_productChartRing C) (π.comp (Subalgebra.inclusion hCS))).comp (Subring.inclusion hle)) 0) f = π f' := by
  have hw := normValuation_algebraMap_eq_one hB
  obtain ⟨C', hC'R, -⟩ := existsProductChart hw K (S.eA (S.eA.symm C)) N a hG
  rw [S.eA.apply_symm_apply] at hC'R
  have hC'S : C'.R ≤ S' := hC'R ▸ hCS
  have hS'' : (S' : Set Ω) = localHenselization (normValuation Ω) C'.R := by rw [hS', hC'R]
  obtain ⟨-, -, h3⟩ := pointsExtendToHenselization hw (adjoinTuple K a) C' S' hC'S hS''
  obtain ⟨F, z₀, -, hF, hFπ⟩ := h3 f'
  obtain ⟨⟨S₀, hS₀, -, hS₀1, -⟩, -⟩ := chartHenselizationClosed_of_chartsIntegrallyClosed hw (Desingularization.SemistableReduction.Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw) (adjoinTuple K a) C'
  set iC := S.eA.symm C
  have hRC : S.𝒜.R iC ≤ (adjoinValuation K a).integer := S.𝒜.R_le iC
  obtain ⟨⟨τ, hτ1, -, hτ3⟩, -, hact⟩ := hT
  obtain ⟨c, hc⟩ := hτ3 f
  have hF₁ : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (adjoinValuation K a) (S.𝒜.R j) e) (fun π' => T π' f) (MvPolynomial.C c) :=
    hτ1 f (MvPolynomial.C c) hc.symm
  have hG₁ := isHenselianFunctionWithResidue_comp_ringHom (evalZeroOfLE (e := e) hle) (evalZeroInclusion_mem_idealValuationLtOne_of_mem hle hRC) hF₁
  have hψ : ∀ x ∈ Ideal.span {f : C'.R | ‖(f : Ω)‖ < 1}, S.toAtlasLocalRing C' hC'R x ∈ idealValuationLtOne (adjoinValuation K a) (S.𝒜.R iC) hRC := by
    intro x hx
    have : Ideal.span {f : C'.R | ‖(f : Ω)‖ < 1} ≤ (idealValuationLtOne (adjoinValuation K a) (S.𝒜.R iC) hRC).comap (S.toAtlasLocalRing C' hC'R) := by
      rw [Ideal.span_le]
      intro y hy
      show S.toAtlasLocalRing C' hC'R y ∈ idealValuationLtOne (adjoinValuation K a) (S.𝒜.R iC) hRC
      rw [mem_idealValuationLtOne_iff]
      change ‖(y : Ω)‖₊ < 1
      exact_mod_cast hy
    exact this hx
  have hG₂ := isHenselianFunctionWithResidue_comp_ringHom (S.toAtlasLocalRing C' hC'R) hψ hF
  have hval : IsCentredPoint S' ![] S'.val := by
    refine ⟨fun g => ?_, fun i => Fin.elim0 i⟩
    have hg : (g : Ω) ∈ S₀ := by
      change (g : Ω) ∈ (S₀ : Set Ω); rw [hS₀, ← hS'']; exact g.2
    have h1 : ‖(g : Ω)‖₊ ≤ 1 := hS₀1 _ hg
    exact ⟨by exact_mod_cast h1, id⟩
  have key := eq_of_eq_at_restrictPoint_chartRing S.𝒜 iC (isPointOverValuation_val (K := K) (a := a)) hG₁ hG₂ ?_
    (pointRingHom (S.sameElements_chartRing_productChartRing C) (π.comp (Subalgebra.inclusion hCS))) ?_
  · simp only [comp_evalZeroInclusion_eq_evalPoint_zero] at key
    rw [key]
    have e1 : (pointRingHom (S.sameElements_chartRing_productChartRing C) (π.comp (Subalgebra.inclusion hCS))).comp (S.toAtlasLocalRing C' hC'R) =
        ((π.comp (Subalgebra.inclusion hC'S) : C'.R →ₐ[k] Ω) : C'.R →+* Ω) := by
      ext x; rfl
    rw [e1]
    exact hFπ π ⟨hπ.1, fun i => Fin.elim0 i⟩
  · simp only [comp_evalZeroInclusion_eq_evalPoint_zero]
    have e0 : (0 : Fin e → Ω) = fun l => (adjoinTuple K a).val (ν : adjoinTuple K a) * (0 : Fin e → Ω) l := by
      funext l; simp
    have h1 := congrArg (fun g : S.𝒜.R i →+* Ω => g f) (hact (adjoinTuple K a).val 0 isPointOverValuation_val (fun l => by simp))
    have e2 : (restrictPoint (adjoinTuple K a).val (S.𝒜.R iC)).comp (Subring.inclusion hle) = restrictPoint (adjoinTuple K a).val (S.𝒜.R j) := by
      ext x; rfl
    rw [e2, e0]
    rw [h1]
    have e3 : (restrictPoint (adjoinTuple K a).val (S.𝒜.R iC)).comp (S.toAtlasLocalRing C' hC'R) =
        ((S'.val.comp (Subalgebra.inclusion hC'S) : C'.R →ₐ[k] Ω) : C'.R →+* Ω) := by
      ext x; rfl
    rw [e3, hFπ S'.val hval]
    change ((Lt.φ' b t).act (adjoinTuple K a).val 0) f = (f' : Ω)
    rw [Lt.hφ b t (adjoinTuple K a).val 0 AlgEquiv.refl (fun _ => rfl) (fun _ => rfl) f, hf]
    rfl
  · refine isAdmissible_of_mem_centredPoints ((S.mem_centredPoints_iff_isCentredPoint_of_sameElements iC (S.sameElements_chartRing_productChartRing C) C.x (S.mem_monomialCoordinates_iff C) _).2 ⟨fun g => hπ.1 _, fun l g hg => hπ.2 l _ hg⟩)

end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
