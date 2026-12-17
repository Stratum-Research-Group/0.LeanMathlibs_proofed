import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace StabilizingGaussExtensionCorankZero
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem isGaussTuple_fin_zero {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) (u : Fin 0 → Ω) (c : Fin 0 → ℝ≥0) :
    IsGaussTuple (normValuation Ω) Q u c := by
  refine ⟨fun i => i.elim0, fun p d => ?_⟩
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have : MvPolynomial.eval₂ (Q : K →+* Ω) u p = Q (p.coeff 0) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i _ => exact i.elim0
  rw [this]

theorem localizationAtCenter_subset_ring {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (h : B ≤ C.R) :
    localizationAtCenter (normValuation Ω) B ⊆ (C.R : Set Ω) := by
  rintro f ⟨g, hg, h', hh', h1, rfl⟩
  rw [div_eq_mul_inv]
  exact C.R.mul_mem (h hg) (C.inv_mem_of_valuation_eq_one (h hh') h1)

theorem corank_eq_numInteriorCoord {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) : corank K = C.c := by
  unfold corank
  rw [← C.dim_eq, Cardinal.toNat_natCast, ← C.r_eq, ← C.s_eq]
  omega

theorem not_hasPositiveCorank_of_numInteriorCoord_eq_zero {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) (h : C.c = 0) :
    ¬ HasPositiveCorank (normValuation Ω) K := by
  unfold HasPositiveCorank
  rw [← C.dim_eq, ← C.r_eq, ← C.s_eq, h]
  simp

theorem mem_ring_of_isAdaptedMonomial {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {x : Ω} (h : C.IsAdaptedMonomial x) (h1 : ‖x‖ ≤ 1) :
    x ∈ C.R :=
  h.2.1 (by rw [normValuation_apply]; exact_mod_cast h1)

theorem flowCoeffsIntegral_congr {L : IntermediateField k Ω} {A A' : FormalFlow L} (h : ∀ f e, A'.coeff e f = A.coeff e f)
    {C : ValuationChart (normValuation Ω) L} {z : Ω} (hα : FlowCoeffsIntegral A C z) : FlowCoeffsIntegral A' C z :=
  ⟨fun f hf e => by rw [h]; exact hα.1 f hf e, fun i f hf e => by rw [h]; exact hα.2 i f hf e⟩

theorem hasUnitFlowCoeff_congr {L : IntermediateField k Ω} {A A' : FormalFlow L} (h : ∀ f e, A'.coeff e f = A.coeff e f)
    {C : ValuationChart (normValuation Ω) L} {z : Ω} (hβ : HasUnitFlowCoeff A C z) : HasUnitFlowCoeff A' C z := by
  obtain ⟨f, e, he, H⟩ := hβ
  exact ⟨f, e, he, by simpa only [h] using H⟩

theorem mem_of_isAffineModel {K : IntermediateField k Ω} {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hB : IsAffineModel (normValuation Ω) K B) {x : Ω}
    (hx : x ∈ B) : x ∈ K :=
  (hB.2.2 x).2 ⟨x, hx, 1, B.one_mem, (div_one x).symm⟩

theorem subset_localizationAtCenter (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) : (B : Set Ω) ⊆ localizationAtCenter (normValuation Ω) B :=
  fun x hx => ⟨x, hx, 1, B.one_mem, map_one _, (div_one x).symm⟩

theorem exists_ne_zero_mul_mem_of_isAffineModel {K : IntermediateField k Ω} {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hB : IsAffineModel (normValuation Ω) K B) {x : Ω}
    (hx : x ∈ K) : ∃ c ∈ B, c ≠ 0 ∧ x * c ∈ B := by
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 x).1 hx
  by_cases h0 : h = 0
  · exact ⟨1, B.one_mem, one_ne_zero, by rw [h0, div_zero, zero_mul]; exact B.zero_mem⟩
  · exact ⟨h, hh, h0, by rw [div_mul_cancel₀ g h0]; exact hg⟩

def integerSubalgebra {K : IntermediateField k Ω} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hA : IsAffineModel (normValuation Ω) K A) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω where
  carrier := {x | normValuation Ω x ≤ 1}
  mul_mem' {a b} ha hb := by
    show normValuation Ω (a * b) ≤ 1
    rw [map_mul]; exact mul_le_one' ha hb
  add_mem' {a b} ha hb := ((normValuation Ω).map_add a b).trans (max_le ha hb)
  algebraMap_mem' c := hA.2.1 _ (A.algebraMap_mem c)

theorem isAffineModel_adjoin {K : IntermediateField k Ω} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hA : IsAffineModel (normValuation Ω) K A)
    (G : Finset Ω) (hG : ∀ x ∈ G, x ∈ K ∧ normValuation Ω x ≤ 1) (hAG : A ≤ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (G : Set Ω)) :
    IsAffineModel (normValuation Ω) K (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (G : Set Ω)) := by
  have hK : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (G : Set Ω) ≤ K.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := Algebra.adjoin_le fun x hx => (hG x hx).1
  have hI : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (G : Set Ω) ≤ integerSubalgebra hA := Algebra.adjoin_le fun x hx => (hG x hx).2
  refine ⟨⟨G, rfl⟩, fun f hf => hI hf, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨g, hg, h, hh, rfl⟩ := (hA.2.2 f).1 hf
    exact ⟨g, hAG hg, h, hAG hh, rfl⟩
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact div_mem (hK hg) (hK hh)

theorem hasMonomialDenominatorsOver_of_adjoin {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}
    (G : Finset Ω) (h : C.HasMonomialDenominatorsOver (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (G : Set Ω))) (hB : B ≤ C.R)
    (hg : ∀ x ∈ G, ∃ c ∈ B, C.IsMonomial c ∧ x * c ∈ B) : C.HasMonomialDenominatorsOver B := by
  obtain ⟨D, -, hD⟩ := ValuationChart.exists_subalgebra_mem_iff_hasMonomialDenominator C B
  refine ValuationChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator h hB fun g hg' => (hD g).1 ?_
  exact Algebra.adjoin_le (fun x hx => (hD x).2 (hg x hx)) hg'

theorem hasMonomialDenominatorsOver_of_localizationAtCenter_eq {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {B₀ B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}
    (h : C.HasMonomialDenominatorsOver B₀) (hc : localizationAtCenter (normValuation Ω) B₀ = localizationAtCenter (normValuation Ω) B) : C.HasMonomialDenominatorsOver B := by
  have hBR : B ≤ C.R := fun x hx => localizationAtCenter_subset_ring C h.1 (by rw [hc]; exact subset_localizationAtCenter B hx)
  refine ValuationChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator h hBR fun g hg => ?_
  have hg' : g ∈ localizationAtCenter (normValuation Ω) B := by rw [← hc]; exact subset_localizationAtCenter B₀ hg
  obtain ⟨p, hp, q, hq, hq1, rfl⟩ := hg'
  exact ValuationChart.HasMonomialDenominator.div (ValuationChart.HasMonomialDenominator.of_mem (C := C) hp) (ValuationChart.HasMonomialDenominator.of_mem (C := C) hq)
    (C.isMonomial_of_valuation_eq_one (hBR hq) hq1)

theorem coeff_mem {L : IntermediateField k Ω} (A : FormalFlow L) (e : ℕ) (f : L) : A.coeff e f ∈ L := by
  unfold FormalFlow.coeff seriesCoeff; exact SetLike.coe_mem _

theorem exists_monomialWitness_hasUnitFlowCoeff [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hBig : IsLargeExtension k Ω) (hAx : FormalFlowRadiusProperties k Ω)
    (hUnitFlowCoeffOfMonomialWitness : HasUnitFlowCoeffOfMonomialWitness k Ω) {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) (hz : ‖z‖₊ = A.radius) (hzL : z ∈ L)
    (hMonomialLocalUniformization : HasMonomialLocalUniformization (normValuation Ω) L) (hnp : ¬ HasPositiveCorank (normValuation Ω) L) :
    ∃ W : Finset Ω, (∀ x ∈ W, x ∈ L ∧ x ≠ 0) ∧
      ∀ C : ValuationChart (normValuation Ω) L, (∀ x ∈ W, C.IsMonomial x) → FlowCoeffsIntegral A C z → ‖z‖₊ < A.cap → HasUnitFlowCoeff A C z := by
  classical
  by_cases hlt : A.radius < A.cap
  · rcases (hAx hBig L A).2.2.2.2.1 hMonomialLocalUniformization hnp with ⟨f, e, he, hf0, heq⟩ | heq
    · have hn : ‖z ^ e * A.coeff e f‖₊ = ‖(f : Ω)‖₊ := by
        rw [nnnorm_mul, nnnorm_pow, hz, mul_comm]; exact heq
      refine ⟨{(f : Ω), z ^ e * A.coeff e f}, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨f.2, hf0⟩
        · refine ⟨mul_mem (pow_mem hzL e) (coeff_mem A e f), fun h0 => hf0 ?_⟩
          rw [h0, nnnorm_zero] at hn
          exact nnnorm_eq_zero.mp hn.symm
      · intro C hm hα _
        have hr : ‖z ^ e * A.coeff e f‖ = ‖(f : Ω)‖ := by
          have := congrArg NNReal.toReal hn
          simpa only [coe_nnnorm] using this
        exact hUnitFlowCoeffOfMonomialWitness L A C z hα f e he (hm _ (by simp)) (hm _ (by simp)) hr
    · exact absurd heq (ne_of_lt hlt)
  · refine ⟨∅, by simp, fun C _ _ h => ?_⟩
    rw [hz] at h; exact absurd h hlt

theorem exists_valuationChart_and_stable_families_of_eq_adjoinParams [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hBig : IsLargeExtension k Ω)
    (hAx : FormalFlowRadiusProperties k Ω) (hSA : FlowCoeffsIntegralOfStable k Ω) (hUnitFlowCoeffOfMonomialWitness : HasUnitFlowCoeffOfMonomialWitness k Ω) (hExistsStableToricRefinement : ExistsStableToricRefinement k Ω (normValuation Ω))
    (hStabilityProperties : StabilityProperties k Ω) (hToric : ExistsToricRefinement k Ω (normValuation Ω))
    {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : FlowConfiguration K₀ j T N a n) (hgauss : IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val a 1)
    (hMonomialLocalUniformization : HasMonomialLocalUniformization (normValuation Ω) (adjoinParams K₀ T)) (hcor : corank (adjoinParams K₀ T) = 0)
    (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hA : IsAffineModel (normValuation Ω) (adjoinParams K₀ T) A) (Ψ : Finset Ω)
    (hΨ : ∀ ψ ∈ Ψ, ψ ∈ adjoinParams K₀ T ∧ ψ ≠ 0)
    (L' : IntermediateField k Ω) (h : adjoinParams K₀ T ≤ L') (e : L' = adjoinParams K₀ T) (Z : Set Ω) :
    ∃ (C : ValuationChart (normValuation Ω) L') (FF' : Fin n → ParameterFamily L' a), C.HasMonomialDenominatorsOver A ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧
      (∀ l (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), IsAffineModel (normValuation Ω) (adjoinParams K₀ T) B → ((St.Ax l).Sg : Set Ω) = localizationAtCenter (normValuation Ω) B →
        C.HasMonomialDenominatorsOver B) ∧
      (∀ t, (∀ f ∈ adjoinParams K₀ T, (FF' t).g f = (St.family t).g f) ∧ IsStableUnder C a (FF' t).g) ∧
      ∀ l, ∀ A' : FormalFlow L', (St.Ax l).IsExtendedBy h Z A' →
        FlowCoeffsIntegral A' C (T (St.var l)) ∧
          (‖T (St.var l)‖₊ < (St.Ax l).cap → HasUnitFlowCoeff A' C (T (St.var l))) := by
  subst e
  classical
  have hTL : ∀ i, T i ∈ adjoinParams K₀ T := fun i =>
    (le_sup_right : adjoin k (Set.range T) ≤ adjoinParams K₀ T) (subset_adjoin k _ ⟨i, rfl⟩)
  obtain ⟨C', -, -⟩ := hMonomialLocalUniformization A hA ∅ (by simp)
  have hnp := not_hasPositiveCorank_of_numInteriorCoord_eq_zero C' ((corank_eq_numInteriorCoord C').symm.trans hcor)
  choose W hW using fun l => exists_monomialWitness_hasUnitFlowCoeff hBig hAx hUnitFlowCoeffOfMonomialWitness (St.Ax l) (T (St.var l)) (St.var_norm l) (hTL _) hMonomialLocalUniformization hnp
  choose B hB hSgB using fun l => (St.Ax l).Sg_aff
  choose sB hsB using fun l => (hB l).1
  obtain ⟨sA, hsA⟩ := hA.1
  set G : Finset Ω := sA ∪ Finset.univ.biUnion sB with hGdef
  have hAG : A ≤ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (G : Set Ω) := by
    rw [← hsA]
    exact Algebra.adjoin_mono fun x hx => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hx))
  have hBLeAdjoin : ∀ l, B l ≤ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (G : Set Ω) := fun l => by
    rw [← hsB l]
    exact Algebra.adjoin_mono fun x hx => Finset.mem_coe.2
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_coe.1 hx⟩))
  have hGK : ∀ x ∈ G, x ∈ adjoinParams K₀ T ∧ normValuation Ω x ≤ 1 := by
    intro x hx
    rw [hGdef, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hx | ⟨l, -, hx⟩
    · have h' : x ∈ A := hsA ▸ Algebra.subset_adjoin hx
      exact ⟨mem_of_isAffineModel hA h', hA.2.1 x h'⟩
    · have h' : x ∈ B l := hsB l ▸ Algebra.subset_adjoin hx
      exact ⟨mem_of_isAffineModel (hB l) h', (hB l).2.1 x h'⟩
  have hA' := isAffineModel_adjoin hA G hGK hAG
  choose cA hcA using fun x : G => exists_ne_zero_mul_mem_of_isAffineModel hA (hGK x.1 x.2).1
  choose cB hcB using fun (l : Fin St.m) (x : G) => exists_ne_zero_mul_mem_of_isAffineModel (hB l) (hGK x.1 x.2).1
  set P : Finset Ω := Finset.univ.biUnion (fun l => W l ∪ {T (St.var l)} ∪ Finset.univ.image (cB l)) ∪
    Finset.univ.image cA with hPdef
  have hPK : ∀ x ∈ P, x ∈ adjoinParams K₀ T := by
    intro x hx
    rw [hPdef, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with ⟨l, -, hl⟩ | hx
    · rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hl
      rcases hl with (hl | rfl) | ⟨y, -, rfl⟩
      · exact ((hW l).1 x hl).1
      · exact hTL _
      · exact mem_of_isAffineModel (hB l) (hcB l y).1
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      exact mem_of_isAffineModel hA (hcA y).1
  have memW : ∀ l, ∀ x ∈ W l, x ∈ P := fun l x hx => by
    rw [hPdef]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_union_left _ hx)⟩)
  have memT : ∀ l, T (St.var l) ∈ P := fun l => by
    rw [hPdef]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))⟩)
  have memB : ∀ l x, cB l x ∈ P := fun l x => by
    rw [hPdef]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have memA : ∀ x, cA x ∈ P := fun x => by
    rw [hPdef]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  set Ψ₀ : Finset Ω := (Ψ ∪ P).filter (· ≠ 0) with hΨ₀def
  have hΨ₀ : ∀ ψ ∈ Ψ₀, ψ ∈ adjoinParams K₀ T ∧ ψ ≠ 0 := by
    intro ψ hψ
    rw [hΨ₀def, Finset.mem_filter, Finset.mem_union] at hψ
    rcases hψ with ⟨hψ | hψ, h0⟩
    · exact hΨ ψ hψ
    · exact ⟨hPK ψ hψ, h0⟩
  have memΨ : ∀ ψ ∈ Ψ, ψ ∈ Ψ₀ := fun ψ hψ => by
    rw [hΨ₀def, Finset.mem_filter]; exact ⟨Finset.mem_union_left _ hψ, (hΨ ψ hψ).2⟩
  have memP : ∀ x ∈ P, x ≠ 0 → x ∈ Ψ₀ := fun x hx h0 => by
    rw [hΨ₀def, Finset.mem_filter]; exact ⟨Finset.mem_union_right _ hx, h0⟩
  obtain ⟨C₀, hD₀, hS₀⟩ := hMonomialLocalUniformization _ hA' Ψ₀ hΨ₀
  have hDA : C₀.HasMonomialDenominatorsOver A := hasMonomialDenominatorsOver_of_adjoin G hD₀ (hAG.trans hD₀.1) fun x hx =>
    ⟨cA ⟨x, hx⟩, (hcA ⟨x, hx⟩).1, (hS₀ _ (memP _ (memA ⟨x, hx⟩) (hcA ⟨x, hx⟩).2.1)).1, (hcA ⟨x, hx⟩).2.2⟩
  have hDB : ∀ l, C₀.HasMonomialDenominatorsOver (B l) := fun l => hasMonomialDenominatorsOver_of_adjoin G hD₀ ((hBLeAdjoin l).trans hD₀.1) fun x hx =>
    ⟨cB l ⟨x, hx⟩, (hcB l ⟨x, hx⟩).1, (hS₀ _ (memP _ (memB l ⟨x, hx⟩) (hcB l ⟨x, hx⟩).2.1)).1, (hcB l ⟨x, hx⟩).2.2⟩
  have hc0 : C₀.c = 0 := (corank_eq_numInteriorCoord C₀).symm.trans hcor
  have hw : ∀ t z, normValuation Ω ((St.family t).g z) = normValuation Ω z := fun t z => by
    rw [normValuation_apply, normValuation_apply]; exact NNReal.eq ((St.family t).iso z)
  obtain ⟨C₁, hT₁, hst₁⟩ := hExistsStableToricRefinement (adjoinParams K₀ T) C₀ N a n (fun t => (St.family t).g) hc0 hgauss
    (fun t => ⟨hw t, (St.family t).map_param, fun f _ => hw t f, (St.family t).hens_eq⟩)
  obtain ⟨C₂, hLE, hSees, -, ⟨e, γ, γ₀, hγ, -, hγ₀, hx0⟩, -, -, hxy, hW', hR⟩ :=
    hToric (adjoinParams K₀ T) C₁ Ψ (fun ψ hψ => hT₁.1.isMonomial (hS₀ ψ (memΨ ψ hψ)).1) 0 zero_lt_one
  have hx : ∀ i, ∃ (γ' : k) (a' : Fin C₁.r → ℤ), γ' ≠ 0 ∧ C₂.x i = algebraMap k Ω γ' * laurentMonomial C₁.x a' := fun i => by
    obtain ⟨h0, -, hi⟩ := hγ (e.symm i)
    refine ⟨(γ (e.symm i))⁻¹, Pi.single (e.symm i) 1, inv_ne_zero h0, ?_⟩
    have hm : laurentMonomial C₁.x (Pi.single (e.symm i) 1) = C₁.x (e.symm i) := by
      unfold laurentMonomial
      rw [Fintype.prod_eq_single (e.symm i) (fun j hj => by simp [hj])]
      simp
    rw [hm, hi, e.apply_symm_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h0, map_one, one_mul]
  have hT₂ : IsToricRefinement C₁ C₂ := by
    refine ⟨hLE, hx, hxy, hW', hR, fun i => ⟨γ i, 0, Pi.single (e i) 1, (hγ i).2.1, ?_⟩, γ₀, 1, 0, hγ₀, by simpa using hx0⟩
    rw [pow_zero, mul_one, Finset.prod_eq_single (e i) (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, pow_one]
    exact (hγ i).2.2
  have hLE02 : C₀.IsRefinedBy C₂ := hT₁.1.trans hLE
  have hDB2 : ∀ l, C₂.HasMonomialDenominatorsOver (B l) := fun l => (hDB l).trans_isRefinedBy hLE02
  have hstab : ∀ t, IsStableUnder C₂ a (St.family t).g := fun t => by
    have H := fun C => hStabilityProperties (adjoinParams K₀ T) C N a (St.family t).g hgauss (St.family t).iso (St.family t).map_param
    exact (H C₂).1.mp ((H C₁).2.1 C₂ hT₂ ((H C₁).1.mpr (hst₁ t)))
  refine ⟨C₂, St.family, hDA.trans_isRefinedBy hLE02, hSees,
    fun l B' _ hSg' => hasMonomialDenominatorsOver_of_localizationAtCenter_eq (hDB2 l) ((hSgB l).symm.trans hSg'),
    fun t => ⟨fun _ _ => rfl, hstab t⟩, fun l A' hA' => ?_⟩
  have hco : ∀ (f : adjoinParams K₀ T) e, A'.coeff e f = (St.Ax l).coeff e f := fun f e => hA'.2.1 f e
  have hth1 : ‖T (St.var l)‖₊ < 1 :=
    (St.var_norm l).trans_lt (lt_of_le_of_lt (min_le_left _ _) (St.Ax l).cap_lt)
  have hz1 : ‖T (St.var l)‖ < 1 := by exact_mod_cast hth1
  have hz : T (St.var l) ∈ C₂.R := by
    by_cases h0 : T (St.var l) = 0
    · rw [h0]; exact C₂.R.zero_mem
    · exact hLE02.ring_le (mem_ring_of_isAdaptedMonomial (hS₀ _ (memP _ (memT l) h0)) hz1.le)
  have hzF : C₂.IsGroundMaximalIdealMultiple (T (St.var l)) := by
    by_cases h0 : T (St.var l) = 0
    · exact ⟨C₂.π, C₂.pi_lt, 0, C₂.R.zero_mem, by rw [h0, mul_zero]⟩
    · obtain ⟨ϖ, hϖ, g, hg, hzg⟩ := (hS₀ _ (memP _ (memT l) h0)).2.2 (show ‖T (St.var l)‖₊ < 1 from hth1)
      exact ⟨ϖ, hϖ, g, hLE02.ring_le hg, hzg⟩
  have hSg : ((St.Ax l).Sg : Set Ω) ⊆ C₂.R := by rw [hSgB l]; exact localizationAtCenter_subset_ring C₂ (hDB2 l).1
  have hFix : (St.Ax l).IsContractiveOnDisc ‖T (St.var l)‖₊ := by rw [St.var_norm l]; exact (hAx hBig _ _).1
  have hα : FlowCoeffsIntegral (St.Ax l) C₂ (T (St.var l)) :=
    hSA hBig (adjoinParams K₀ T) N a (St.Ax l) (T (St.var l)) (St.par l) (St.family (St.fam l)) C₂ hgauss
      (St.isAx l) hFix (hstab _) ⟨B l, hB l, by rw [hSgB l]; exact subset_localizationAtCenter _, hDB2 l⟩ hSg hz hz1 hzF
  exact ⟨flowCoeffsIntegral_congr hco hα, fun hlt => hasUnitFlowCoeff_congr hco
    ((hW l).2 C₂ (fun x hx => hLE02.isMonomial
      (hS₀ x (memP _ (memW l x hx) ((hW l).1 x hx).2)).1) hα hlt)⟩

end StabilizingGaussExtensionCorankZero

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankZero in
theorem stabilizingGaussExtensionCorankZero_of_existsToricRefinement (hAx : FormalFlowRadiusProperties k Ω) (hSA : FlowCoeffsIntegralOfStable k Ω) (hUnitFlowCoeffOfMonomialWitness : HasUnitFlowCoeffOfMonomialWitness k Ω)
    (hExistsStableToricRefinement : ExistsStableToricRefinement k Ω (normValuation Ω)) (hStabilityProperties : StabilityProperties k Ω) (hTor : TorusInvariantValuationIsGauss k Ω)
    (hToric : ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω], IsLargeExtension k Ω → ExistsToricRefinement k Ω (normValuation Ω)) : StabilizingGaussExtensionCorankZero k Ω := by
  intro p _ _ _ _ _ hBig K₀ j T hfin hind hall _ hfull hcor N a _ hgauss n St M _ _ g hg A hA Ψ hΨ
  have hK₀ : HasMonomialLocalUniformization (normValuation Ω) K₀ := by
    have := hall K₀.val
    rwa [IntermediateField.fieldRange_val] at this
  have hMonomialLocalUniformization : HasMonomialLocalUniformization (normValuation Ω) (adjoinParams K₀ T) :=
    (hTor K₀ j T N a hfin hind hgauss fun i => (St.tori i).elim fun t ht => ⟨St.family t, ht⟩).2 hK₀
  have hth : ∀ l, 0 < (St.Ax l).radius := fun l => (hAx hBig _ (St.Ax l)).2.1 hfull hMonomialLocalUniformization
  have hE : adjoinParams (adjoinParams K₀ T) (![] : Fin 0 → Ω) = adjoinParams K₀ T := by
    simp only [adjoinParams, Set.range_eq_empty, IntermediateField.adjoin_empty, sup_bot_eq]
  obtain ⟨C, FF', hD, hS, hB', hF, hR⟩ := exists_valuationChart_and_stable_families_of_eq_adjoinParams hBig hAx hSA hUnitFlowCoeffOfMonomialWitness hExistsStableToricRefinement hStabilityProperties (hToric hBig) St hgauss hMonomialLocalUniformization hcor A hA Ψ hΨ
    (adjoinParams (adjoinParams K₀ T) (![] : Fin 0 → Ω)) le_sup_left hE (Set.range (![] : Fin 0 → Ω))
  refine ⟨0, ![], ![], fun l => Fin.castAdd 0 (St.var l), C, FF', fun i => i.elim0, isGaussTuple_fin_zero _ _ _,
    ?_, hS, fun i => i.elim0, fun l B hB hSg => ?_, fun t => ⟨(hF t).1, fun i => i.elim0, (hF t).2⟩,
    fun _ i => i.elim0, fun l => ?_⟩
  · simpa only [Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq] using hD
  · simpa only [Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq] using hB' l B hB hSg
  · rw [Fin.append_left, St.var_norm l]
    exact ⟨min_le_left _ _, lt_mul_of_one_lt_right (hth l) hg, fun _ => rfl,
      Or.inl ⟨_, St.var_mem l, rfl⟩, fun A' hA' => by rw [← St.var_norm l]; exact hR l A' hA'⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
