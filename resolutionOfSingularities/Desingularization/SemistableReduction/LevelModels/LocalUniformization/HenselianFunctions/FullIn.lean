import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThirdChartFinsetMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricHenselizationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionValuesInHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
namespace MemHenselizationPushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem isGround_normValuation_of_isLargeExtension (hB : IsLargeExtension k Ω) : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground

theorem exists_subalgebra_eq_localHenselization (hB : IsLargeExtension k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k) {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) :
    ∃ S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, (S : Set Ω) = localHenselization (normValuation Ω) C.R ∧ C.R ≤ S ∧ (∀ f ∈ S, ‖f‖ ≤ 1) ∧
      ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S := by
  have := hc; have := hΩ; have := hk
  obtain ⟨S, hS, hRS, h1, hinv⟩ := (chartHenselizationIsLocalIdempotent_of_chartRingsNormal (isGround_normValuation_of_isLargeExtension hB) (ValuationCharts.GroundFields.chartRingsNormal (isGround_normValuation_of_isLargeExtension hB)) L C).1
  refine ⟨S, hS, hRS, fun f hf => ?_, fun f hf hn => hinv f hf ?_⟩
  · have := h1 f hf; rw [normValuation_apply] at this; exact_mod_cast this
  · rw [normValuation_apply]; exact NNReal.eq (by rw [coe_nnnorm]; exact hn)

def IsFullIn (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (x : Ω) : Prop :=
  ∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ S, x = algebraMap k Ω ϖ * g

section
variable {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}

theorem exists_algebraMap_mul_eq_of_normValuation_le {ϖ ϖ' : k} (h : normValuation Ω (algebraMap k Ω ϖ) ≤ normValuation Ω (algebraMap k Ω ϖ')) {g : Ω} (hg : g ∈ S) :
    ∃ g' ∈ S, algebraMap k Ω ϖ * g = algebraMap k Ω ϖ' * g' := by
  by_cases h0 : ϖ' = 0
  · subst h0
    have h2 : algebraMap k Ω ϖ = 0 := by
      rw [map_zero, map_zero] at h
      exact (Valuation.zero_iff _).1 (le_antisymm h zero_le')
    exact ⟨0, zero_mem _, by rw [h2]; simp⟩
  · have h0' : algebraMap k Ω ϖ' ≠ 0 := (map_ne_zero _).2 h0
    refine ⟨algebraMap k Ω (ϖ / ϖ') * g, mul_mem (ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one S ?_) hg, ?_⟩
    · rw [map_div₀, map_div₀]
      exact (div_le_one₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 h0'))).2 h
    · rw [map_div₀]; field_simp

theorem IsFullIn.zero : IsFullIn S 0 := ⟨0, by simp, 0, zero_mem _, by simp⟩

theorem IsFullIn.mul_right {x s : Ω} (h : IsFullIn S x) (hs : s ∈ S) : IsFullIn S (x * s) := by
  obtain ⟨ϖ, h1, g, hg, rfl⟩ := h
  exact ⟨ϖ, h1, g * s, S.mul_mem hg hs, by ring⟩

theorem IsFullIn.mul_left {x s : Ω} (hs : s ∈ S) (h : IsFullIn S x) : IsFullIn S (s * x) := by
  rw [mul_comm]; exact h.mul_right hs

theorem IsFullIn.add {x y : Ω} (hx : IsFullIn S x) (hy : IsFullIn S y) : IsFullIn S (x + y) := by
  obtain ⟨ϖ, h1, g, hg, rfl⟩ := hx
  obtain ⟨ϖ', h1', g', hg', rfl⟩ := hy
  rcases le_total (normValuation Ω (algebraMap k Ω ϖ)) (normValuation Ω (algebraMap k Ω ϖ')) with h | h
  · obtain ⟨g'', hg'', e⟩ := exists_algebraMap_mul_eq_of_normValuation_le h hg
    exact ⟨ϖ', h1', g'' + g', add_mem hg'' hg', by rw [e]; ring⟩
  · obtain ⟨g'', hg'', e⟩ := exists_algebraMap_mul_eq_of_normValuation_le h hg'
    exact ⟨ϖ, h1, g + g'', add_mem hg hg'', by rw [e]; ring⟩

theorem IsFullIn.sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, IsFullIn S (f i)) :
    IsFullIn S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact IsFullIn.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem IsFullIn.mem {x : Ω} (h : IsFullIn S x) : x ∈ S := by
  obtain ⟨ϖ, h1, g, hg, rfl⟩ := h
  exact S.mul_mem (ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one S h1.le) hg

theorem IsFullIn.norm_lt_one (hS1 : ∀ f ∈ S, ‖f‖ ≤ 1) {x : Ω} (h : IsFullIn S x) : ‖x‖ < 1 := by
  obtain ⟨ϖ, h1, g, hg, rfl⟩ := h
  have h1' : ‖algebraMap k Ω ϖ‖ < 1 := by rw [normValuation_apply] at h1; exact_mod_cast h1
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hS1 g hg)) h1'

theorem IsFullIn.of_isGroundMaximalIdealMultiple {L : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) L} (hRS : C.R ≤ S) {x : Ω}
    (h : C.IsGroundMaximalIdealMultiple x) : IsFullIn S x := by
  obtain ⟨ϖ, h1, g, hg, e⟩ := h
  exact ⟨ϖ, h1, g, hRS hg, e⟩

theorem IsFullIn.exists_common_divisor {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, IsFullIn S (f i)) (ϖ₀ : k) (h₀ : ϖ₀ ≠ 0)
    (h₀1 : normValuation Ω (algebraMap k Ω ϖ₀) < 1) :
    ∃ ϖ : k, ϖ ≠ 0 ∧ normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∀ i ∈ s, f i / algebraMap k Ω ϖ ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨ϖ₀, h₀, h₀1, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s hi ih =>
    obtain ⟨ϖ, hϖ0, hϖ1, hd⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨ϖ', h1', g, hg, e⟩ := h i (Finset.mem_insert_self _ _)
    have hϖ0' : algebraMap k Ω ϖ ≠ 0 := (map_ne_zero _).2 hϖ0
    rcases le_or_gt (normValuation Ω (algebraMap k Ω ϖ')) (normValuation Ω (algebraMap k Ω ϖ)) with hle | hlt
    · obtain ⟨g', hg', e'⟩ := exists_algebraMap_mul_eq_of_normValuation_le hle hg
      refine ⟨ϖ, hϖ0, hϖ1, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [e, e', mul_div_cancel_left₀ _ hϖ0']; exact hg'
      · exact hd j hj
    · have hne : algebraMap k Ω ϖ' ≠ 0 := by
        intro h0; rw [h0, map_zero] at hlt; exact not_lt_zero' hlt
      have hne' : ϖ' ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
      refine ⟨ϖ', hne', h1', fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [e, mul_div_cancel_left₀ _ hne]; exact hg
      · obtain ⟨g', hg', e'⟩ := exists_algebraMap_mul_eq_of_normValuation_le hlt.le (hd j hj)
        have e2 : f j = algebraMap k Ω ϖ * (f j / algebraMap k Ω ϖ) := by field_simp
        rw [e2, e', mul_div_cancel_left₀ _ hne]; exact hg'

theorem isFullIn_sub_of_isHenselianFunctionWithResidue [CompleteSpace Ω] (hHenselValues : HenselianFunctionValuesMemHenselization k Ω) {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) C.R) (hS1 : ∀ f ∈ S, ‖f‖ ≤ 1)
    {A : Type u} [CommRing A] (I : Ideal A) (F : (A →+* Ω) → Ω) (a₀ : A) (π : A →+* Ω) (hF : IsHenselianFunctionWithResidue I F a₀)
    (hπS : ∀ z, π z ∈ S) (hπI : ∀ z ∈ I, IsFullIn S (π z)) : IsFullIn S (F π - π a₀) := by
  classical
  obtain ⟨p, z, hz, hFe⟩ := hF
  obtain ⟨u, hu⟩ := p.hJ
  let gen : Option (Option (Fin p.m)) → A := fun o => match o with
    | none => MvPolynomial.aeval p.y₀ z - a₀
    | some none => u * (jacobian p.G p.y₀).det - 1
    | some (some i) => MvPolynomial.aeval p.y₀ (p.G i)
  have hgen : ∀ o, gen o ∈ I := by
    rintro (_ | _ | i)
    · exact hz
    · exact hu
    · exact p.hG i
  let I₀ : Ideal A := Ideal.span (Set.range gen)
  have hI₀ : I₀ ≤ I := Ideal.span_le.2 (by rintro _ ⟨o, rfl⟩; exact hgen o)
  let p₀ : HenselSystem A I₀ := ⟨p.m, p.G, p.y₀, fun i => Ideal.subset_span ⟨some (some i), rfl⟩,
    ⟨u, Ideal.subset_span ⟨some none, rfl⟩⟩⟩
  have hadm : IsAdmissiblePoint I π := ⟨fun a => hS1 _ (hπS a), fun a ha => (hπI a ha).norm_lt_one hS1⟩
  have hadm₀ : IsAdmissiblePoint I₀ π := ⟨hadm.1, fun a ha => hadm.2 a (hI₀ ha)⟩
  obtain ⟨y, hy, -⟩ := IsHenselianFunction.existsUnique_isHenselSolution p π hadm
  let F₀ : (A →+* Ω) → Ω := fun π' =>
    if h : ∃ y', p₀.IsHenselSolution π' y' then MvPolynomial.eval₂ π' h.choose z else 0
  have hF₀e : ∀ π', IsAdmissiblePoint I₀ π' → ∀ y', p₀.IsHenselSolution π' y' → F₀ π' = MvPolynomial.eval₂ π' y' z := by
    intro π' hπ' y' hy'
    have hex : ∃ y', p₀.IsHenselSolution π' y' := ⟨y', hy'⟩
    have huniq := (IsHenselianFunction.existsUnique_isHenselSolution p₀ π' hπ').unique hex.choose_spec hy'
    simp only [F₀, dif_pos hex]; rw [huniq]
  have hF₀ : IsHenselianFunctionWithResidue I₀ F₀ a₀ := ⟨p₀, z, Ideal.subset_span ⟨none, rfl⟩, hF₀e⟩
  have e1 : F π = MvPolynomial.eval₂ π y z := hFe π hadm y hy
  have e2 : F₀ π = MvPolynomial.eval₂ π y z := hF₀e π hadm₀ y hy
  obtain ⟨ϖ, hϖ0, hϖ1, hdiv⟩ := IsFullIn.exists_common_divisor (S := S) Finset.univ (fun o => π (gen o))
    (fun o _ => hπI _ (hgen o)) C.π C.pi_ne C.pi_lt
  have hμ : algebraMap k Ω ϖ ≠ 0 := (map_ne_zero _).2 hϖ0
  have hI₀div : ∀ q ∈ I₀, π q / algebraMap k Ω ϖ ∈ S := by
    intro q hq
    refine Submodule.span_induction (fun q hq => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hq
    · obtain ⟨o, rfl⟩ := hq; exact hdiv o (Finset.mem_univ _)
    · rw [map_zero, zero_div]; exact zero_mem _
    · rw [map_add, add_div]; exact add_mem hx hy
    · rw [smul_eq_mul, map_mul, mul_div_assoc]; exact S.mul_mem (hπS q) hx
  have toL : ∀ x, x ∈ S → x ∈ localHenselization (normValuation Ω) C.R := fun x hx => by rw [← hS]; exact hx
  have key := (hHenselValues L C A I₀ F₀ a₀ π hF₀ (fun q => toL _ (hπS q)) hadm₀.2).2 _ hμ
    (fun q hq => toL _ (hI₀div q hq))
  refine ⟨ϖ, hϖ1, _, (by rw [← SetLike.mem_coe, hS]; exact key), ?_⟩
  rw [e1, ← e2]; field_simp

end

noncomputable def pointChartThree (Y : PushedValuationData X) (w : Fin X.e → Ω) : MvPolynomial (Fin X.e) (chartSubring X.C₃) →+* Ω :=
  evalPoint (X.T₄ (pointChartFourOfVec Y w)) fun i => X.T₄ (pointChartFourOfVec Y w) X.ν₃ * paramDivUOfVec Y w i

theorem secondChart_localHenselization_of_isSpecialization (hB : IsLargeExtension k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k)
    (hInverseAfterExtension : InverseAfterExtensionEq (X := X)) (hV : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) (hGa : IsGaussTuple (normValuation Ω) K.val a 1) {Z : LaterGaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialization Z j c ϑ) {C' : ValuationChart (normValuation Ω) ϑ.fieldRange}
    (hChartImageMem : ∀ (b : chartSubring X.C₃) (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) → ϑ f ∈ C'.R)
    (hNu : ∀ i, ϑ (toAdjoinField Z (X.ν₃ : K)) * paramDivUOfVec Y (evalConstantsAtRatio Z j c) i ∈ C'.R) :
    (∀ b : chartSubring X.C₂, ((b : K) : Ω) ∈ localHenselization (normValuation Ω) C'.R) ∧
    (∀ b : chartSubring X.C₂, X.C₂.IsMonomial ((b : K) : Ω) → ∃ y, y ∈ localHenselization (normValuation Ω) C'.R ∧ ‖y‖ = 1 ∧
      ((b : K) : Ω) = ϑ (toAdjoinField Z (b : K)) * y) ∧
    ((∀ b : chartSubring X.C₃, ‖((b : K) : Ω)‖ < 1 → C'.IsGroundMaximalIdealMultiple (ϑ (toAdjoinField Z (b : K)))) →
      ∀ b : chartSubring X.C₂, ∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization (normValuation Ω) C'.R,
        ((b : K) : Ω) - ϑ (toAdjoinField Z (b : K)) = algebraMap k Ω ϖ * g) := by
  have := hc; have := hΩ; have := hk
  obtain ⟨S, hS, hRS, hS1, hSinv⟩ := exists_subalgebra_eq_localHenselization hB hc hΩ hk C'
  have hSl : ∀ x, x ∈ S → x ∈ localHenselization (normValuation Ω) C'.R := fun x hx => by rw [← hS]; exact hx
  have hHenselValues := henselianFunctionValuesMemHenselization_of_isGround (k := k) (Ω := Ω) (isGround_normValuation_of_isLargeExtension hB)
  have hth : ∀ r : chartSubring X.C₃, X.T₄ (pointChartFourOfVec Y (evalConstantsAtRatio Z j c)) r = ϑ (toAdjoinField Z (r : K)) := fun r =>
    (specialization_apply_eq_fourthExtension hB hc hΩ hk hj hϑ r (toAdjoinField Z (r : K)) rfl).symm
  have hcoef : ∀ r : chartSubring X.C₃, X.T₄ (pointChartFourOfVec Y (evalConstantsAtRatio Z j c)) r ∈ S := fun r => by
    rw [hth]; exact hRS (hChartImageMem r _ rfl)
  have hpar : ∀ i, X.T₄ (pointChartFourOfVec Y (evalConstantsAtRatio Z j c)) X.ν₃ * paramDivUOfVec Y (evalConstantsAtRatio Z j c) i ∈ S := fun i => by
    rw [hth]; exact hRS (hNu i)
  have hπS : ∀ z, pointChartThree Y (evalConstantsAtRatio Z j c) z ∈ S := fun z => MvPolynomial.eval₂_mem (fun d _ => hcoef _) hpar
  have hπI : ∀ z ∈ extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₃) X.e, ‖pointChartThree Y (evalConstantsAtRatio Z j c) z‖ < 1 := by
    intro z hz
    refine Submodule.span_induction (fun q hq => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
    · obtain ⟨r, hr, rfl⟩ := hq
      simp only [pointChartThree, evalPoint, MvPolynomial.eval₂Hom_C]
      have hr' : ‖((r : K) : Ω)‖ < 1 := by
        have : normValuation Ω ((r : K) : Ω) < 1 := hr
        rw [normValuation_apply] at this; exact_mod_cast this
      have hcl := (norm_fourthExtension_evalConstantsAtRatio_sub_lt_one (Y := Y) hc hΩ hj c hϑ.1 r).1
      have := IsUltrametricDist.norm_add_le_max (X.T₄ (pointChartFourOfVec Y (evalConstantsAtRatio Z j c)) r - ((r : K) : Ω)) ((r : K) : Ω)
      rw [sub_add_cancel] at this
      exact lt_of_le_of_lt this (max_lt hcl hr')
    · simp
    · rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
    · rw [smul_eq_mul, map_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hS1 _ (hπS q))) hx
  have hadm : IsAdmissiblePoint (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₃) X.e) (pointChartThree Y (evalConstantsAtRatio Z j c)) := ⟨fun a => hS1 _ (hπS a), hπI⟩
  have hinv : ∀ b : chartSubring X.C₂, X.T₃ false (pointChartThree Y (evalConstantsAtRatio Z j c)) b = ((b : K) : Ω) := fun b =>
    hInverseAfterExtension hB hc hΩ hk hV hGa (identityPointChartFour X) isAdmissiblePoint_identityPointChartFour (paramDivUOfVec Y (evalConstantsAtRatio Z j c)) (fun i => norm_mul_paramDivUOfVec_le_one (norm_evalConstantsAtRatio_le_one Z hj c hϑ.1) i X.ν_le.2.2) b
      ⟨b, (X.h₃ true).le.1.1.trans X.h₄.le.1.1 b.2⟩ rfl
  let b3 : chartSubring X.C₂ → chartSubring X.C₃ := fun b => ⟨b, (X.h₃ false).le.1.1 b.2⟩
  have hval : ∀ b : chartSubring X.C₂, pointChartThree Y (evalConstantsAtRatio Z j c) (MvPolynomial.C (b3 b)) = ϑ (toAdjoinField Z (b : K)) := fun b => by
    simp only [pointChartThree, evalPoint, MvPolynomial.eval₂Hom_C]; exact hth (b3 b)
  refine ⟨fun b => ?_, fun b hb => ?_, fun hM b => ?_⟩
  · have := (hHenselValues ϑ.fieldRange C' _ _ (fun π => X.T₃ false π b) (MvPolynomial.C (b3 b)) (pointChartThree Y (evalConstantsAtRatio Z j c))
      ((X.h₃ false).hf b (b3 b) rfl) (fun z => hSl _ (hπS z)) hπI).1
    rw [hinv] at this; exact this
  · obtain ⟨y, hy, hyT⟩ := (X.h₃ false).unit b (b3 b) rfl hb
    have h1 := hHenselValues ϑ.fieldRange C' _ _ y 1 (pointChartThree Y (evalConstantsAtRatio Z j c)) hy (fun z => hSl _ (hπS z)) hπI
    have h2 := (henselianFunction_properties.2.1 (MvPolynomial (Fin X.e) (chartSubring X.C₃)) Ω
      (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₃) X.e)).2.2.2.2.1 _ _ hy (pointChartThree Y (evalConstantsAtRatio Z j c)) hadm
    rw [map_one] at h2
    refine ⟨y (pointChartThree Y (evalConstantsAtRatio Z j c)), h1.1, norm_eq_one_of_norm_sub_lt_one norm_one h2.1, ?_⟩
    rw [← hinv b, hyT _ hadm, hval]
  · have hIμ : ∀ z ∈ extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₃) X.e, IsFullIn S (pointChartThree Y (evalConstantsAtRatio Z j c) z) := by
      intro z hz
      refine Submodule.span_induction (fun q hq => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
      · obtain ⟨r, hr, rfl⟩ := hq
        simp only [pointChartThree, evalPoint, MvPolynomial.eval₂Hom_C]
        have hr' : ‖((r : K) : Ω)‖ < 1 := by
          have : normValuation Ω ((r : K) : Ω) < 1 := hr
          rw [normValuation_apply] at this; exact_mod_cast this
        rw [hth]; exact IsFullIn.of_isGroundMaximalIdealMultiple hRS (hM r hr')
      · rw [map_zero]; exact IsFullIn.zero
      · rw [map_add]; exact hx.add hy
      · rw [smul_eq_mul, map_mul]; exact IsFullIn.mul_left (hπS q) hx
    obtain ⟨ϖ, h1, g, hg, e⟩ := isFullIn_sub_of_isHenselianFunctionWithResidue hHenselValues C' hS hS1 _ (fun π => X.T₃ false π b) (MvPolynomial.C (b3 b))
      (pointChartThree Y (evalConstantsAtRatio Z j c)) ((X.h₃ false).hf b (b3 b) rfl) hπS hIμ
    rw [hinv, hval] at e
    exact ⟨ϖ, h1, g, hSl _ hg, e⟩

end MemHenselizationPushedChart
end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
