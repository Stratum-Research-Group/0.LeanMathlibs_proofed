import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.LetterMapEvaluation
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem normValuation_algebraMap_eq_one (hB : IsLargeHahnField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 :=
  hB.normValuation_algebraMap_eq_one

theorem isIsometricPoint_val : IsIsometricPoint (adjoinValuation K a) (adjoinTuple K a).val := fun _ => rfl

namespace ProductChartAtlas
variable (S : ProductChartAtlas κg K a)

def centerRingToAtlasRing {C : ValuationChart (normValuation Ω) K} [Fact (C.IsCenterOfFiniteType κg)] (C' : ValuationChart (normValuation Ω) (adjoinTuple K a)) (hC' : C'.R = centerSubalgebraSupAdjoin C a) : C'.R →+* S.𝒜.R (S.index C) where
  toFun x := ⟨⟨x, mem_adjoinTuple_of_mem_centerSubalgebraAdjoin C x (hC'.le x.2)⟩, ((S.chartRing_index_eq_centerSubalgebraAdjoin C).mem _).2 (hC'.le x.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end ProductChartAtlas

noncomputable def evalZeroOfLe {L : Type u} [Field L] {R R' : Subring L} (h : R ≤ R') : MvPolynomial (Fin e) R →+* R' :=
  (evalZero R').comp (MvPolynomial.map (Subring.inclusion h))

theorem comp_evalZeroOfLe {L : Type u} [Field L] {R R' : Subring L} (h : R ≤ R') (π : R' →+* Ω) :
    π.comp (evalZeroOfLe (e := e) h) = Desingularization.HenselianFunctions.evalPoint (π.comp (Subring.inclusion h)) 0 := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalZeroOfLe, evalZero, Desingularization.HenselianFunctions.evalPoint]
  · intro l; simp [evalZeroOfLe, evalZero, Desingularization.HenselianFunctions.evalPoint]

theorem evalZeroOfLe_mem_valuationLtOneIdeal {L : Type u} [Field L] {v : Valuation L ℝ≥0} {R R' : Subring L} (h : R ≤ R') (hR' : R' ≤ v.integer) :
    ∀ x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e, evalZeroOfLe h x ∈ valuationLtOneIdeal v R' hR' := by
  intro x hx
  have hle : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e ≤ (valuationLtOneIdeal v R' hR').comap (evalZeroOfLe h) := by
    rw [Desingularization.HenselianFunctions.maximalIdealMvPolynomial, Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    show evalZeroOfLe h (C r) ∈ valuationLtOneIdeal v R' hR'
    simpa [evalZeroOfLe, evalZero, mem_valuationLtOneIdeal_iff] using hr
  exact hle hx

theorem letterExtension_evalPoint_zero_eq_of_isCentredPoint (hB : IsLargeHahnField k Ω) (hG : IsGaussTuple (normValuation Ω) K.val a 1) (S : ProductChartAtlas κg K a) (Lt : ExtendedLetters K a FF ℓA Θ Θi)
    {i j : S.𝒜.ι} (b : Bool) (t : Fin n) {ν : S.𝒜.R j}
    {T : (MvPolynomial (Fin e) (S.𝒜.R j) →+* Ω) → (S.𝒜.R i →+* Ω)} (hT : IsLetterExtension S.𝒜 (Lt.φ' b t) i j ν T)
    {C : ValuationChart (normValuation Ω) K} [hCG : Fact (C.IsCenterOfFiniteType κg)] (hle : S.𝒜.R j ≤ S.𝒜.R (S.index C))
    (S' : Subalgebra k Ω) (hCS : centerSubalgebraSupAdjoin C a ≤ S') (hS' : (S' : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a))
    (π : S' →ₐ[k] Ω) (hπ : IsCentredPoint S' C.x π) (f : S.𝒜.R i) (f' : S')
    (hf : (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) ((f : adjoinTuple K a) : Ω)) :
    T (Desingularization.HenselianFunctions.evalPoint ((ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) (π.comp (Subalgebra.inclusion hCS))).comp (Subring.inclusion hle)) 0) f = π f' := by
  have hw := normValuation_algebraMap_eq_one hB
  obtain ⟨C', hC'R, -, hC'G, -⟩ := existsProductChart hw K C N a hG
  replace hC'G := hC'G κg hCG.out
  have hFa : IsFull (normValuation Ω) (adjoinTuple K a) := isFull_adjoinTuple ⟨_, hCG.out.choose_spec.1⟩ S.full hG
  have hC'S : C'.R ≤ S' := hC'R ▸ hCS
  have hS'' : (S' : Set Ω) = localHenselization κg (normValuation Ω) C'.R := by rw [hS', hC'R]
  obtain ⟨-, -, h3⟩ := pointsExtendToHenselization hw κg (adjoinTuple K a) C' hC'G hFa S' hC'S hS''
  obtain ⟨F, z₀, -, hF, hFπ⟩ := h3 f'
  obtain ⟨⟨S₀, hS₀, -, hS₀1, -⟩, -⟩ := chartHenselizationClosed_of_chartIsIntegrallyClosed hw (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.chartIsIntegrallyClosed_of_isTrivialOn hw) κg (adjoinTuple K a) C' hC'G
  set iC := S.index C
  have hRC : S.𝒜.R iC ≤ (adjoinValuation K a).integer := S.𝒜.R_le iC
  obtain ⟨⟨τ, hτ1, -, hτ3, -⟩, -, hact⟩ := hT
  obtain ⟨c, hc⟩ := hτ3 f
  have hF₁ : IsPresentedFunctionWithResidue (groundPolynomial S.𝒜.gr (S.𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (adjoinValuation K a) (S.𝒜.R j) e) (fun π' => T π' f) (MvPolynomial.C c) :=
    hτ1 f (MvPolynomial.C c) hc.symm
  have hG₁ := isPresentedFunctionWithResidue_comp (evalZeroOfLe (e := e) hle) (evalZeroOfLe_mem_valuationLtOneIdeal hle hRC)
    (isGround_groundIn_of_map S.𝒜 iC _ (by rintro _ ⟨r, hr, rfl⟩; simpa [evalZeroOfLe, evalZero] using (show (r : adjoinTuple K a) ∈ S.𝒜.gr from hr))) hF₁
  have hψ : ∀ x ∈ Ideal.span {f : C'.R | ‖(f : Ω)‖ < 1}, S.centerRingToAtlasRing C' hC'R x ∈ valuationLtOneIdeal (adjoinValuation K a) (S.𝒜.R iC) hRC := by
    intro x hx
    have hsp : Ideal.span {f : C'.R | ‖(f : Ω)‖ < 1} ≤ (valuationLtOneIdeal (adjoinValuation K a) (S.𝒜.R iC) hRC).comap (S.centerRingToAtlasRing C' hC'R) := by
      rw [Ideal.span_le]
      intro y hy
      show S.centerRingToAtlasRing C' hC'R y ∈ valuationLtOneIdeal (adjoinValuation K a) (S.𝒜.R iC) hRC
      rw [mem_valuationLtOneIdeal_iff]
      change ‖(y : Ω)‖₊ < 1
      exact_mod_cast hy
    exact hsp hx
  have hG₂ := isPresentedFunctionWithResidue_comp (S.centerRingToAtlasRing C' hC'R) hψ (isGround_groundIn_of_map S.𝒜 iC _ fun c hc => (S.gr_iff _).2 hc) hF
  have hval : IsCentredPoint S' ![] S'.val := by
    refine ⟨fun g => ?_, fun i => Fin.elim0 i⟩
    have hg : (g : Ω) ∈ S₀ := by
      change (g : Ω) ∈ (S₀ : Set Ω); rw [hS₀, ← hS'']; exact g.2
    have h1 : ‖(g : Ω)‖₊ ≤ 1 := hS₀1 _ hg
    exact ⟨by exact_mod_cast h1, id⟩
  have key := eq_of_eq_at_restrictPoint S.𝒜 iC (isIsometricPoint_val (K := K) (a := a)) hG₁ hG₂ ?_
    (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) (π.comp (Subalgebra.inclusion hCS))) ?_
  · simp only [comp_evalZeroOfLe] at key
    rw [key]
    have e1 : (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) (π.comp (Subalgebra.inclusion hCS))).comp (S.centerRingToAtlasRing C' hC'R) =
        ((π.comp (Subalgebra.inclusion hC'S) : C'.R →ₐ[k] Ω) : C'.R →+* Ω) := by
      ext x; rfl
    rw [e1]
    exact hFπ π ⟨hπ.1, fun i => Fin.elim0 i⟩
  · simp only [comp_evalZeroOfLe]
    have e0 : (0 : Fin e → Ω) = fun l => (adjoinTuple K a).val (ν : adjoinTuple K a) * (0 : Fin e → Ω) l := by
      funext l; simp
    have h1 := congrArg (fun g : S.𝒜.R i →+* Ω => g f) (hact (adjoinTuple K a).val 0 isIsometricPoint_val (fun l => by simp))
    have e2 : (restrictPoint (adjoinTuple K a).val (S.𝒜.R iC)).comp (Subring.inclusion hle) = restrictPoint (adjoinTuple K a).val (S.𝒜.R j) := by
      ext x; rfl
    rw [e2, e0]
    rw [h1]
    have e3 : (restrictPoint (adjoinTuple K a).val (S.𝒜.R iC)).comp (S.centerRingToAtlasRing C' hC'R) =
        ((S'.val.comp (Subalgebra.inclusion hC'S) : C'.R →ₐ[k] Ω) : C'.R →+* Ω) := by
      ext x; rfl
    rw [e3, hFπ S'.val hval]
    change ((Lt.φ' b t).act (adjoinTuple K a).val 0) f = (f' : Ω)
    rw [Lt.hφ b t (adjoinTuple K a).val 0 AlgEquiv.refl (fun _ => rfl) (fun _ => rfl) f, hf]
    rfl
  · refine isAdmissible_of_mem_points ((S.mem_points_iff_isPoint_of_range_eq iC (S.chartRing_index_eq_centerSubalgebraAdjoin C) C.x (S.mem_coordSet_index_iff C) _).2 ⟨fun g => hπ.1 _, fun l g hg => hπ.2 l _ hg⟩)

end Desingularization.LogResolution.PushedBall.ChartPointTower
