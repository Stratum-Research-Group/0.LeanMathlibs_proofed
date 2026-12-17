import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialOfConstantNormOnBall
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationUnionToric
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BoundsWithDualDerivation
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
namespace BoundedMonomialSums
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.DerivationBounds
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

def IsBoundedMonomialSum (C : ValuationChart w K) (M : ℝ≥0) (z : Ω) : Prop :=
  ∃ L : List ((groundValuationRing k w × ℕ × (Fin C.r → ℕ)) × C.R), (∀ p ∈ L, p.1.1 ≠ 0 ∧ w (chartMonomial C p.1 : Ω) ≤ M) ∧ z = (chartMonomialSum C L : Ω)

theorem IsBoundedMonomialSum.mem_ring {C : ValuationChart w K} {M : ℝ≥0} {z : Ω} (h : IsBoundedMonomialSum C M z) : z ∈ C.R := by
  obtain ⟨L, -, rfl⟩ := h
  exact (chartMonomialSum C L).2

theorem IsBoundedMonomialSum.zero (C : ValuationChart w K) (M : ℝ≥0) : IsBoundedMonomialSum C M 0 := ⟨[], by simp, by simp [chartMonomialSum]⟩

theorem IsBoundedMonomialSum.add {C : ValuationChart w K} {M : ℝ≥0} {a b : Ω} (h1 : IsBoundedMonomialSum C M a) (h2 : IsBoundedMonomialSum C M b) : IsBoundedMonomialSum C M (a + b) := by
  obtain ⟨L1, hL1, rfl⟩ := h1
  obtain ⟨L2, hL2, rfl⟩ := h2
  refine ⟨L1 ++ L2, fun p hp => ?_, by simp [chartMonomialSum]⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact hL1 p hp
  · exact hL2 p hp

theorem IsBoundedMonomialSum.mono {C : ValuationChart w K} {M M' : ℝ≥0} {a : Ω} (h : IsBoundedMonomialSum C M a) (hM : M ≤ M') : IsBoundedMonomialSum C M' a := by
  obtain ⟨L, hL, e⟩ := h
  exact ⟨L, fun p hp => ⟨(hL p hp).1, (hL p hp).2.trans hM⟩, e⟩

theorem IsBoundedMonomialSum.sum {C : ValuationChart w K} {M : ℝ≥0} {ι : Type*} (s : Finset ι) (F : ι → Ω) (h : ∀ i ∈ s, IsBoundedMonomialSum C M (F i)) :
    IsBoundedMonomialSum C M (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsBoundedMonomialSum.zero C M
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem chartMonomialSum_map_mul (C : ValuationChart w K) (r : C.R) :
    ∀ L : List ((groundValuationRing k w × ℕ × (Fin C.r → ℕ)) × C.R), chartMonomialSum C (L.map fun p => (p.1, r * p.2)) = r * chartMonomialSum C L
  | [] => by simp [chartMonomialSum]
  | p :: L => by
    have ih := chartMonomialSum_map_mul C r L
    simp only [chartMonomialSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem IsBoundedMonomialSum.mul_left {C : ValuationChart w K} {M : ℝ≥0} {r a : Ω} (hr : r ∈ C.R) (h : IsBoundedMonomialSum C M a) : IsBoundedMonomialSum C M (r * a) := by
  obtain ⟨L, hL, rfl⟩ := h
  refine ⟨L.map fun p => (p.1, (⟨r, hr⟩ : C.R) * p.2), fun p hp => ?_, by rw [chartMonomialSum_map_mul]; rfl⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact hL q hq

theorem isBoundedMonomialSum_of_mem_center_baseSubalgebra (C : ValuationChart w K) (a : Ω) (ha : a ∈ localizationAtCenterSubalgebra w (baseSubalgebra C)) : IsBoundedMonomialSum C (w a) a := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := ha
  obtain ⟨L, hL, e⟩ := existsMonomialDecompositionOfBaseRing K C g hg
  have hw : w (g / h) = w g := by rw [map_div₀, h1, div_one]
  have e2 : g / h = h⁻¹ * g := by rw [div_eq_mul_inv, mul_comm]
  rw [hw, e2]
  exact IsBoundedMonomialSum.mul_left (C.inv_mem_of_valuation_eq_one (DerivationBounds.baseSubalgebra_le_ring C hh) h1) ⟨L, hL, e⟩

theorem isBoundedMonomialSum_of_mem_ring [IsAlgClosed Ω] (hS : ChartHasStandardPresentation k Ω w) (C : ValuationChart w K) (hc : C.c = 0) (z : Ω) (hz : z ∈ C.R) : IsBoundedMonomialSum C (w z) z := by
  obtain ⟨-, θ, G, hStd⟩ := hS K C
  obtain ⟨hGm, hcoef, hG0, hG1, hRc⟩ := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DualDerivationBasis.isStandardEtalePresentation_of_valuationChart C hStd
  set A' : Subalgebra (groundValuationRing k w) Ω := localizationAtCenterSubalgebra w (baseSubalgebra C) with hA'
  set O' : Subring Ω := A'.toSubring with hO'
  set y : Fin 0 → Ω := fun j => j.elim0 with hy
  have hAR : ∀ a ∈ Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord))), a ∈ C.R := fun a ha => by
    rw [← SetLike.mem_coe, hRc]
    exact ⟨a, ha, 1, one_mem _, map_one w, (div_one a).symm⟩
  have hθR : θ ∈ C.R := hAR θ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hO'R : ∀ a ∈ O', a ∈ C.R := fun a ha => (isBoundedMonomialSum_of_mem_center_baseSubalgebra C a ha).mem_ring
  have hbase : ∀ a ∈ insert C.x0 (Set.range C.coord), a ∈ A' := by
    rintro _ (rfl | ⟨(j | j | j), rfl⟩)
    · exact le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))
    · exact le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inl ⟨j, rfl⟩)))
    · exact absurd j.2 (by omega)
    · exact le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
  have hbaseO : ∀ a ∈ Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DualDerivationBasis.StandardEtaleChart.coordSubalgebra C, a ∈ O' := fun a ha => (Algebra.adjoin_le hbase : _ ≤ A') ha
  have hrange : ∀ g ∈ Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord))), g ∈ (evalSubring O' y θ).range := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨Polynomial.X, by simp [evalSubring, hx]⟩
      · exact ⟨Polynomial.C (MvPolynomial.C ⟨x, hbase x hx⟩), by simp [evalSubring]⟩
    | algebraMap r => exact ⟨Polynomial.C (MvPolynomial.C ⟨algebraMap _ _ r, A'.algebraMap_mem r⟩), by simp [evalSubring]⟩
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := O'.subtype) (p := G)
    ((Polynomial.lifts_iff_coeff_lifts G).2 fun n => ⟨⟨G.coeff n, hbaseO _ (hcoef n)⟩, rfl⟩) hGm
  have h1 : ∀ a ∈ O', w a ≤ 1 := fun a ha => C.valuation_le_one (hO'R a ha)
  have hθ1 : w θ ≤ 1 := C.valuation_le_one hθR
  have key : ∀ (M : ℝ≥0) (P : Polynomial (MvPolynomial (Fin 0) O')),
      (∀ j β, w (((P.coeff j).coeff β : O') : Ω) ≤ M) → IsBoundedMonomialSum C M (evalSubring O' y θ P) := by
    intro M P hP
    rw [evalSubring_eq_sum]
    refine IsBoundedMonomialSum.sum _ _ fun j _ => ?_
    rw [mul_comm]
    refine IsBoundedMonomialSum.mul_left (pow_mem hθR j) (IsBoundedMonomialSum.sum _ _ fun β _ => ?_)
    rw [mul_comm]
    exact IsBoundedMonomialSum.mul_left (prod_mem fun l _ => l.elim0) ((isBoundedMonomialSum_of_mem_center_baseSubalgebra C _ ((P.coeff j).coeff β).2).mono (hP j β))
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ : z ∈ localizationAtCenter w (Algebra.adjoin (groundValuationRing k w) (insert θ (insert C.x0 (Set.range C.coord)))) := by
    rw [← hRc]; exact hz
  obtain ⟨N, hN⟩ := hrange g hg
  obtain ⟨S, F, hS1, hSF, hM⟩ := existsUnitMultipleWithBoundedCoefficients_of_existsCoprimeFactorOfSimpleRoot (w := w) existsCoprimeFactorOfSimpleRoot O' 0 y θ (q.map MvPolynomial.C) N h1
    (fun a ha ha1 => inv_mem_centerSubalgebra ha ha1) (fun a ha c hc' => existsResidueRepresentative K C a ha c hc') (fun j => j.elim0) hθ1 (hqm.map _)
    (by rw [evalSubring_map_C, hq]; exact hG0)
    (by rw [Polynomial.derivative_map, evalSubring_map_C, ← Polynomial.derivative_map, hq]; exact hG1)
  have hbd : ∀ j β, w (((F.coeff j).coeff β : O') : Ω) ≤ w g := hM (w g) fun y' Θ' _ hΘ hG' => by
    rw [evalSubring_map_C, hq] at hG'
    have hΘ1 : w Θ' ≤ 1 := by
      have e : Θ' = (Θ' - θ) + θ := by ring
      rw [e]
      exact (w.map_add _ _).trans (max_le hΘ.le hθ1)
    have hiso := RootsNearChartPoints.valuation_eval_sub_eq w (p := G) (fun n => h1 _ (hbaseO _ (hcoef n))) hΘ1 hθ1 hG1 hΘ
    rw [hG', hG0, sub_zero, map_zero, eq_comm, Valuation.zero_iff, sub_eq_zero] at hiso
    rw [hiso, Subsingleton.elim y' y, hN]
  have hSθ : evalSubring O' y θ S ∈ C.R := (key 1 S fun j β => h1 _ ((S.coeff j).coeff β).2).mem_ring
  have hhR : h ∈ C.R := hAR h hh
  have hu : w (evalSubring O' y θ S * h) = 1 := by rw [map_mul, hS1, hh1, one_mul]
  have hu0 : evalSubring O' y θ S * h ≠ 0 := fun e0 => by rw [e0, map_zero] at hu; exact zero_ne_one hu
  have e : g / h = (evalSubring O' y θ S * h)⁻¹ * evalSubring O' y θ F := by
    have hs0 := left_ne_zero_of_mul hu0
    have hh0 := right_ne_zero_of_mul hu0
    rw [← hSF, hN]
    field_simp
  have hw : w (g / h) = w g := by rw [map_div₀, hh1, div_one]
  rw [hw, e]
  exact IsBoundedMonomialSum.mul_left (C.inv_mem_of_valuation_eq_one (mul_mem hSθ hhR) hu) (key _ F hbd)

theorem exists_isToricRefinement_mem_ring [IsAlgClosed Ω] (hS : ChartHasStandardPresentation k Ω w) (hT : ExistsToricRefinement k Ω w) (C : ValuationChart w K) (hc : C.c = 0) {f : Ω} (hf : f ∈ K) (hf1 : w f ≤ 1) :
    ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ f ∈ C'.R := by
  classical
  obtain ⟨B, hB, hBR⟩ := C.aff
  have hBC : ∀ z ∈ B, z ∈ C.R := fun z hz => by
    have : z ∈ (C.R : Set Ω) := by rw [hBR]; exact ⟨z, hz, 1, one_mem _, by simp, by simp⟩
    exact this
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
  by_cases h0 : g = 0 ∨ h = 0
  · obtain ⟨C', hC', -, -⟩ := exists_isToricRefinement_isAdaptedMonomial hT C ∅ (by simp)
    refine ⟨C', hC', ?_⟩
    rcases h0 with rfl | rfl <;> simp
  push Not at h0
  obtain ⟨Lg, hLg, eg⟩ := isBoundedMonomialSum_of_mem_ring hS C hc g (hBC g hg)
  obtain ⟨Lh, hLh, eh⟩ := isBoundedMonomialSum_of_mem_ring hS C hc h (hBC h hh)
  obtain ⟨pg, hpg, hgeg⟩ := exists_mem_valuation_chartMonomialSum_le C Lg (by rw [← eg]; exact h0.1)
  obtain ⟨ph, hph, hgeh⟩ := exists_mem_valuation_chartMonomialSum_le C Lh (by rw [← eh]; exact h0.2)
  rw [← eg] at hgeg
  rw [← eh] at hgeh
  set Ψ : Finset Ω := (Lg.toFinset.image fun p => (chartMonomial C p.1 : Ω)) ∪ (Lh.toFinset.image fun p => (chartMonomial C p.1 : Ω)) with hΨ
  have hΨg : ∀ p ∈ Lg, (chartMonomial C p.1 : Ω) ∈ Ψ := fun p hp =>
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, List.mem_toFinset.2 hp, rfl⟩)
  have hΨh : ∀ p ∈ Lh, (chartMonomial C p.1 : Ω) ∈ Ψ := fun p hp =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, List.mem_toFinset.2 hp, rfl⟩)
  have hmono : ∀ ψ ∈ Ψ, C.IsMonomial ψ := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with hψ | hψ
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hψ
      exact isMonomial_chartMonomial C _ (hLg p (List.mem_toFinset.1 hp)).1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hψ
      exact isMonomial_chartMonomial C _ (hLh p (List.mem_toFinset.1 hp)).1
  obtain ⟨C', hTR, -, hSd⟩ := exists_isToricRefinement_isAdaptedMonomial hT C Ψ hmono
  have hRR : C.R ≤ C'.R := hTR.1.1.1
  have hwg0 : w g ≠ 0 := (w.ne_zero_iff).2 h0.1
  have hwh0 : w h ≠ 0 := (w.ne_zero_iff).2 h0.2
  set μg : Ω := (chartMonomial C pg.1 : Ω) with hμg
  set μh : Ω := (chartMonomial C ph.1 : Ω) with hμh
  have hwμg : w μg = w g := le_antisymm (hLg pg hpg).2 hgeg
  have hwμh : w μh = w h := le_antisymm (hLh ph hph).2 hgeh
  have hμg0 : μg ≠ 0 := (w.ne_zero_iff).1 (by rw [hwμg]; exact hwg0)
  have hμh0 : μh ≠ 0 := (w.ne_zero_iff).1 (by rw [hwμh]; exact hwh0)
  have hUg : g / μg ∈ C'.R := by
    have := chartMonomialSum_div_mem C C'.R hRR μg Lg fun p hp => (hSd _ (hΨg p hp) _ (hΨg pg hpg)).2.1 (by
      rw [map_div₀, hwμg]; exact div_le_one_of_le₀ (hLg p hp).2 zero_le)
    rwa [← eg] at this
  have hUh : h / μh ∈ C'.R := by
    have := chartMonomialSum_div_mem C C'.R hRR μh Lh fun p hp => (hSd _ (hΨh p hp) _ (hΨh ph hph)).2.1 (by
      rw [map_div₀, hwμh]; exact div_le_one_of_le₀ (hLh p hp).2 zero_le)
    rwa [← eh] at this
  have hUh1 : w (h / μh) = 1 := by rw [map_div₀, hwμh, div_self hwh0]
  have hm : μg / μh ∈ C'.R := (hSd _ (hΨg pg hpg) _ (hΨh ph hph)).2.1 (by
    rw [map_div₀, hwμg, hwμh, ← map_div₀]; exact hf1)
  refine ⟨C', hTR, ?_⟩
  have e : g / h = (μg / μh) * ((g / μg) * (h / μh)⁻¹) := by
    field_simp
  rw [e]
  exact mul_mem hm (mul_mem hUg (C'.inv_mem_of_valuation_eq_one hUh hUh1))

theorem exists_isToricRefinement_forall_mem_ring [IsAlgClosed Ω] (hS : ChartHasStandardPresentation k Ω w) (hT : ExistsToricRefinement k Ω w) (C : ValuationChart w K) (hc : C.c = 0) (s : Finset Ω)
    (hs : ∀ f ∈ s, f ∈ K ∧ w f ≤ 1) : ∃ C' : ValuationChart w K, IsToricRefinement C C' ∧ ∀ f ∈ s, f ∈ C'.R := by
  classical
  choose Cs hCs hmem using fun f : s => exists_isToricRefinement_mem_ring hS hT C hc (hs f f.2).1 (hs f f.2).2
  obtain ⟨C', hTC, hle⟩ := HenselizationUnionToric.exists_isToricRefinement_forall_ring_le hT C Cs hCs
  exact ⟨C', hTC, fun f hf => hle ⟨f, hf⟩ (hmem ⟨f, hf⟩)⟩

end BoundedMonomialSums
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
