import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeChartLogChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PowerSeriesCoefficients.HorizontalCubeChartLogChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
universe u

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem CubeOverGoodPointIsGood.good_of_mem_spec_of_dominates_map (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk) (hCS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartBaseChange vk) (hCG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood vk) (hMonomialEqUnitMulTerm : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm vk)
    {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (m : ℕ) (v : Fin m → K')
    (N : Fin m → ℕ) (hv : AlgebraicIndependent i.fieldRange v)
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (R : Subalgebra vk.integer K) (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K) (g : K) (π' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K') (hRpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R) (hgR : g ∈ R) (hg0 : g ≠ 0)
    (hπR : π R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {g}) (hgood : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates π R) (R' : Subalgebra vk.integer K') (hR' : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.cubeChartOfGenerator i R g v N))
    (hdom : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R' (R.map (i.restrictScalars vk.integer))) (hπ' : π' R' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' {i g}) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates π' R' := by
  obtain ⟨C⟩ := hgood
  let π₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K := fun S => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {g}
  let C₀ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (π₀ R) := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.ofRadicalEq C (by rw [hπR])
  have hgMono : g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials π₀ R := by
    refine ⟨hgR, hg0, fun x hx => ⟨Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.span_subset_of_subset R (Set.singleton_subset_iff.2 hgR) hx, 1, ?_⟩⟩
    rw [pow_one]; exact hx
  obtain ⟨a, haQ, ha0, hu⟩ := hMonomialEqUnitMulTerm K π₀ R hRpt C₀ g hgMono
  set u := g / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C₀.e a with hudef
  have hgu : g = u * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C₀.e a := by rw [hudef, div_mul_cancel₀ _ (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.monomialTerm_ne_zero _ ha0)]
  obtain ⟨A, hA, hRA⟩ := hRpt
  obtain ⟨f, hfA, hfU, hT⟩ := hB.spread hRA (T := {g, u}) (Set.toFinite _)
    (by rintro x (rfl | rfl); exacts [hgR, hu.1])
  have hA' := hB.away_chart hA hfA hfU.2.1
  have hRA' : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) := by rw [hA'.2]; exact ⟨hRA, hfU⟩
  obtain ⟨s, hsA', hsU, a₀, hLC⟩ := hGC K π₀ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) R hA'.1 hRA'
    ⟨{g}, Set.finite_singleton g, ⟨Set.singleton_subset_iff.2 (hT (by simp)), fun _ _ => rfl⟩⟩ C₀
  have hA1 := hB.away_chart hA'.1 hsA' hsU.2.1
  have hRA1 : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) s) := by rw [hA1.2]; exact ⟨hRA', hsU⟩
  have hA'A1 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f ≤ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) s := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hgA1 : g ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) s := hA'A1 (hT (by simp))
  have hLCc := hLC
  obtain ⟨-, -, ⟨hPA, -⟩, -, ha₀Q, -, -, hrad⟩ := hLCc
  have hQA1 : ∀ q ∈ C₀.monoid, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C₀.e q ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) s :=
    fun q hq => hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
  have hv0 : ∀ b, v b ≠ 0 := fun b => hv.ne_zero b
  let π₂ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K' := fun S => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {i g}
  by_cases hm : C₀.m = 0
  · obtain ⟨hr, hk⟩ := C₀.hor hm
    have hQ : C₀.monoid = Set.univ := Set.eq_univ_of_forall fun q s => by have := s.2; omega
    have hE : IsEmpty (Fin C₀.r) := by rw [hr]; infer_instance
    have hta : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C₀.e a = algebraMap k K a.1 := by simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm, Finset.univ_eq_empty]
    have hgU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R g := by
      rw [hgu, hta]
      exact ⟨R.mul_mem hu.1 (hk _), mul_ne_zero hu.2.1 ((map_ne_zero _).2 ha0),
        by rw [mul_inv, ← map_inv₀]; exact R.mul_mem hu.2.2 (hk _)⟩
    have hch := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isAffineChart_horizontalCubeChart hB i hA1.1 v hv hgen
    have hR'A : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.horizontalCubeChart i (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) s) v) := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_spec_horizontalCubeChart_of_dominates hB i v N hRA1 hgU hch hR' hdom
    have hLCh := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isLogChart_horizontalCubeChart hB i v hv hgen hr (hQ ▸ hLC) π₂ (by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.monomialTerm_map]
      exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.radical_span_map_eq_of_radical_span_eq hB i (fun x hx => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.map_mem_horizontalCubeChart hx) hgA1 (hQA1 _ ha₀Q) hrad)
    obtain ⟨C', -⟩ := hCG K' π₂ _ _ _ _ _ _ _ _ _ hLCh R' hR'A
    exact ⟨by rw [hπ']; exact C'⟩
  · have hLC3 := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.isLogChart_cubeChart hB i v hv hgen hv0 N (Nat.pos_of_ne_zero hm) hgA1
      (show Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart (fun S => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {g}) _ C₀.e (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk C₀.t) C₀.y C₀.W a₀ from hLC) haQ ha0
    have hR'A3 : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.cubeChart i (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f) s) C₀.e v hv0 (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk C₀.t) a N) :=
      Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.mem_spec_cubeChart_of_dominates hB i v hv0 N hRA1 hQA1 haQ ha0 hu hgu hLC3.1 hR' hdom
    obtain ⟨C', -⟩ := hCG K' π₂ _ _ _ _ _ _ _ _ _ hLC3 R' hR'A3
    exact ⟨by rw [hπ']; exact C'⟩

theorem cubeOverGoodPointIsGood [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk) (hCS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartBaseChange vk) (hCG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood vk)
    (hMonomialEqUnitMulTerm : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm vk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood vk := by
  intro K K' _ _ _ _ i ι _ v N R π g π' hQV hRpt hgR hg0 hπR hgood R' hR' hdom hπ'
  classical
  let σ := Fintype.equivFin ι
  have hrv : Set.range (v ∘ σ.symm) = Set.range v := σ.symm.surjective.range_comp v
  have hq : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.cubeChartOfGenerator i R g v N = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.cubeChartOfGenerator i R g (v ∘ σ.symm) (N ∘ σ.symm) := by
    unfold Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.cubeChartOfGenerator
    rw [hrv]
    have : Set.range (fun b => i g ^ (N ∘ σ.symm) b / (v ∘ σ.symm) b) = Set.range (fun a => i g ^ N a / v a) :=
      σ.symm.surjective.range_comp (fun a => i g ^ N a / v a)
    rw [this]
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.good_of_mem_spec_of_dominates_map vk hB hGC hCS hCG hMonomialEqUnitMulTerm i _ (v ∘ σ.symm) (N ∘ σ.symm) (hQV.2.1.comp _ σ.symm.injective)
    (by rw [hrv]; exact hQV.2.2) R π g π' hRpt hgR hg0 hπR hgood R' (hq ▸ hR') hdom hπ'
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies
