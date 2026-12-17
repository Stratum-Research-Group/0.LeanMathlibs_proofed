import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CubeChartRadicals
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
universe u

section
variable (k : Type u) [Field k]

theorem CubeGoodOfGood.good_of_mem_spec_cubeChartOfGenerator (hB : SubalgebraSpectrumProperties k) (hGC : ExistsLogChartNearPoint k) (hCS : LogChartSaturatedExtension k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivUnitTimesMonomial : MonomialDivisorUnitTimesMonomial k)
    {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (m : ℕ) (v : Fin m → K')
    (N : Fin m → ℕ) (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (R : Subalgebra k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (g : K) (π' : Desingularization.LogRegularModels.IdealSheaf k K') (hRpt : IsPoint R) (hgR : g ∈ R) (hg0 : g ≠ 0)
    (hπR : π R = Desingularization.LogRegularModels.spanIn R {g}) (hgood : Desingularization.LogRegularModels.IsLogRegular π R) (R' : Subalgebra k K') (hR' : R' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i R g v N))
    (hdom : Desingularization.LogRegularModels.Dominates R' (R.map i)) (hπ' : π' R' = Desingularization.LogRegularModels.spanIn R' {i g}) : Desingularization.LogRegularModels.IsLogRegular π' R' := by
  obtain ⟨C⟩ := hgood
  let π₀ : Desingularization.LogRegularModels.IdealSheaf k K := fun S => Desingularization.LogRegularModels.spanIn S {g}
  let C₀ : Desingularization.LogRegularModels.LogCoordinates R (π₀ R) := logCoordOfRadicalEq C (by rw [hπR])
  have hgMono : g ∈ Desingularization.LogRegularModels.monomials π₀ R := by
    refine ⟨hgR, hg0, fun x hx => ⟨spanIn_subset R (Set.singleton_subset_iff.2 hgR) hx, 1, ?_⟩⟩
    rw [pow_one]; exact hx
  obtain ⟨a, haQ, hu⟩ := hMonomialDivUnitTimesMonomial K π₀ R hRpt C₀ g hgMono
  set u := g / laurentMonomial C₀.e a with hudef
  have hgu : g = u * laurentMonomial C₀.e a := by rw [hudef, div_mul_cancel₀ _ (laurentMonomial_ne_zero _ _)]
  obtain ⟨A, hA, hRA⟩ := hRpt
  obtain ⟨f, hfA, hfU, hT⟩ := hB.spread hRA (T := {g, u}) (Set.toFinite _)
    (by rintro x (rfl | rfl); exacts [hgR, hu.1])
  have hA' := hB.away_chart hA hfA hfU.2.1
  have hRA' : R ∈ Desingularization.LogRegularModels.spec (away A f) := by rw [hA'.2]; exact ⟨hRA, hfU⟩
  obtain ⟨s, hsA', hsU, a₀, hLC⟩ := hGC K π₀ (away A f) R hA'.1 hRA'
    ⟨{g}, Set.finite_singleton g, ⟨Set.singleton_subset_iff.2 (hT (by simp)), fun _ _ => rfl⟩⟩ C₀
  have hA1 := hB.away_chart hA'.1 hsA' hsU.2.1
  have hRA1 : R ∈ Desingularization.LogRegularModels.spec (away (away A f) s) := by rw [hA1.2]; exact ⟨hRA', hsU⟩
  have hA'A1 : away A f ≤ away (away A f) s := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have huA1 : u ∈ away (away A f) s := hA'A1 (hT (by simp))
  have hLCc := hLC
  obtain ⟨-, -, -, -, ⟨hPA, -⟩, -, ha₀Q, -, hrad⟩ := hLCc
  have hQA1 : ∀ q ∈ C₀.Q, laurentMonomial C₀.e q ∈ away (away A f) s :=
    fun q hq => hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
  have hv0 : ∀ b, v b ≠ 0 := fun b => hv.ne_zero b
  have hLC1 := isEtaleLogChart_cubeChartBase hB i v hv hgen hv0 hLC
  let π₂ : Desingularization.LogRegularModels.IdealSheaf k K' := fun S => Desingularization.LogRegularModels.spanIn S {i g}
  obtain ⟨-, hLC3⟩ := hCS K' _ π₂ (cubeChartBase i (away (away A f) s) v) (C₀.r + m) C₀.c C₀.d (extendUnitsByVars i C₀.e v hv0) (prodNatSubmonoid m C₀.Q)
    (cubeChartSubmonoid C₀.Q a N) (i ∘ C₀.y) (i ∘ C₀.W) (Fin.append a₀ 1) hLC1 (prodNatSubmonoid_le_cubeChartSubmonoid _ _ _) (cubeChartSubmonoid_fg C₀.fg a N) (mem_saturation_of_nsmul_mem _)
    (radical_spanIn_map_eq_on_spec_cubeChart hB i v hv0 N hQA1 haQ ha₀Q huA1 hgu hrad)
  have hR'A3 : R' ∈ Desingularization.LogRegularModels.spec (cubeChart i (away (away A f) s) C₀.e v hv0 C₀.Q a N) :=
    mem_spec_cubeChart_of_dominates hB i v hv0 N hRA1 hQA1 haQ hu hgu hLC3.1 hR' hdom
  obtain ⟨C', -⟩ := hCG K' π₂ _ _ _ _ _ _ _ _ _ hLC3 R' hR'A3
  exact ⟨by rw [hπ']; exact C'⟩

theorem cubeGoodOfGood [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hGC : ExistsLogChartNearPoint k) (hCS : LogChartSaturatedExtension k) (hCG : LogChartPointHasLogCoord k)
    (hMonomialDivUnitTimesMonomial : MonomialDivisorUnitTimesMonomial k) : CubeGoodOfGood k := by
  intro K K' _ _ _ _ i ι _ v N R π g π' hQV hRpt hgR hg0 hπR hgood R' hR' hdom hπ'
  classical
  let σ := Fintype.equivFin ι
  have hrv : Set.range (v ∘ σ.symm) = Set.range v := σ.symm.surjective.range_comp v
  have hq : cubeChartOfGenerator i R g v N = cubeChartOfGenerator i R g (v ∘ σ.symm) (N ∘ σ.symm) := by
    unfold cubeChartOfGenerator
    rw [hrv]
    have : Set.range (fun b => i g ^ (N ∘ σ.symm) b / (v ∘ σ.symm) b) = Set.range (fun a => i g ^ N a / v a) :=
      σ.symm.surjective.range_comp (fun a => i g ^ N a / v a)
    rw [this]
  refine good_of_mem_spec_cubeChartOfGenerator k hB hGC hCS hCG hMonomialDivUnitTimesMonomial i _ (v ∘ σ.symm) (N ∘ σ.symm) (hQV.2.1.comp _ σ.symm.injective)
    (by rw [hrv]; exact hQV.2.2) R π g π' hRpt hgR hg0 hπR hgood R' (hq ▸ hR') hdom hπ'
end
end Desingularization.SemistableReduction.BallFamilies
