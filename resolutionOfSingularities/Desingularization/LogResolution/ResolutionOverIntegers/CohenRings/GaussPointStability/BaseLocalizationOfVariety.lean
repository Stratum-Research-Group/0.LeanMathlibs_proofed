import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PolynomialChartUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BaseLocalizationOfChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryUnitLocalization
universe w

theorem comapBaseIsLocalizationOfChart_of_varietyProperties (k : Type w) [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) :
    SameWittValue.ComapBaseIsLocalizationOfChart k := by
  intro K K' _ _ _ _ _ _ _ _ p _ κ _ _ red e mt s t φ _ F₀ l X' R' hR' h1 hv A _ hAX hAR
  obtain ⟨I, hI, -, hmono, hopen⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R, hRW, j, hj, hj0, B, hB', hR'B, hdom⟩ := hopen.1 hR'
  obtain ⟨A₀, hA₀, hA₀X, hRs⟩ := id hRW
  have hC : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart A₀ X'.v) :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.isNormalAffineChart_polynomialChart hA₀ X'.indep X'.gen
  have hspW : spec (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart A₀ X'.v) ⊆ prodAffineSpace F₀.X X'.v :=
    fun R₁ h => ⟨A₀, hA₀, hA₀X, h⟩
  have hRn : IsNormal R := (hB.pt ⟨_, hC, hRs⟩).2.1
  obtain ⟨S, -, hSA, -, hS⟩ := hI _ hC hspW
  have hCR : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart A₀ X'.v ≤ R := (hB.spec_iff.1 hRs).2.1
  have hIdealSubsetRing : I R ⊆ R := by
    rw [hS R hRs]
    exact spanIn_subset (hSA.trans hCR)
  obtain ⟨-, y, hyX, hyd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.isLocalSubalgebra_and_exists_dominates_of_mem hB hRW
  have hR'loc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR'B).1
  have hdd : Dominates (comapBase (K := K) R') (comapBase R) := ToricExtensionRegularity.dominates_comapBase hdom
  rw [X'.piEq R' hR'] at h1
  have hex : ∃ f, f ∈ F₀.π y ∧ IsUnitIn R (algebraMap K K' f) := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hsub : (algebraMap K K') '' {f | ∃ R₂ ∈ F₀.X, Dominates (comapBase R') R₂ ∧ f ∈ F₀.π R₂}
        ⊆ nonUnitsIn R' := by
      rintro _ ⟨f, ⟨R₂, hR₂, hd₂, hf⟩, rfl⟩
      have hy2 : R₂ = y :=
        hV.dom_eq F₀.var hR₂ hyX (CubeExtension.isLocalSubalgebra_comapBase hR'loc) hd₂ (ToricExtensionRegularity.dominates_trans hdd hyd)
      subst hy2
      have hfR : algebraMap K K' f ∈ R := hyd.1 (boundaryIdeal_subset_of_mem_space hB hV F₀ hR₂ hf)
      exact hdom.2 ⟨hfR, hno f hf⟩
    have h2 := (Submodule.span_mono hsub) h1
    have h3 : (1 : K') ∈ spanIn R' (nonUnitsIn R') := h2
    rw [hB.nonU_add hR'loc] at h3
    exact h3.2 ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩
  obtain ⟨f, hf, hfu⟩ := hex
  have hvR : ∀ i, IsUnitIn R (X'.v i) := fun i =>
    isUnitIn_of_dominates hdom (hCR (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))) (hv i)
  have hu : IsUnitIn R (algebraMap K K' f * ∏ i, X'.v i) := isUnitIn_mul hfu (isUnitIn_prod hvR)
  have hub : algebraMap K K' f * ∏ i, X'.v i ∈ productBoundaryIdeal F₀.X F₀.π X'.v R :=
    mem_spanIn_of_mem ⟨algebraMap K K' f, mem_spanIn_of_mem ⟨f, ⟨y, hyX, hyd, hf⟩, rfl⟩, rfl⟩
  have h1b : (1 : K') ∈ productBoundaryIdeal F₀.X F₀.π X'.v R := one_mem_spanIn_of_isUnitIn_of_mem hu hub
  have hIm := hmono R hRW
  have hne : ∃ m, m ∈ I R ∩ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π X'.v) R := by
    by_contra hno
    have he : I R ∩ boundaryMonoid (productBoundaryIdeal F₀.X F₀.π X'.v) R = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun m hm => hno ⟨m, hm⟩
    have hj' := hj
    rw [hIm, he] at hj'
    unfold spanIn at hj'
    simp only [Submodule.span_empty, SetLike.mem_coe, Submodule.mem_bot] at hj'
    exact hj0 hj'
  obtain ⟨m, hmI, hmM⟩ := hne
  have hmu : IsUnitIn R m := isUnitIn_of_one_mem_of_mem_boundaryMonoid h1b hmM
  have h1I : (1 : K') ∈ I R := by
    rw [hIm]
    exact one_mem_spanIn_of_isUnitIn_of_mem hmu (mem_spanIn_of_mem ⟨hmI, hmM⟩)
  have hBR' : B ≤ R' := (hB.spec_iff.1 hR'B).2.1
  have hjR : j ∈ R := hIdealSubsetRing hj
  have hjinv : j⁻¹ ∈ R' := by
    apply hBR'
    rw [hB']
    apply le_normalization
    exact Algebra.subset_adjoin (Or.inr ⟨1, h1I, one_div j⟩)
  have hju : IsUnitIn R j := isUnitIn_of_dominates hdom hjR ⟨hdom.1 hjR, hj0, hjinv⟩
  have hCR2 : Algebra.adjoin k ((R : Set K') ∪ (fun g => g / j) '' I R) ≤ R := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hx) ?_)
    rintro _ ⟨g, hg, rfl⟩
    show g / j ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (hIdealSubsetRing hg) hju.2.2
  have hBR : B ≤ R := by
    rw [hB']
    exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.normalization_le_of_isNormal hB hCR2 hRn
  have hR'R : R' ≤ R :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.le_of_mem_spec_of_isUnitIn hB hR'B hBR (fun b hb hbu => isUnitIn_of_dominates hdom (hBR hb) hbu)
  have hEq : R' = R := le_antisymm hR'R hdom.1
  have hA2 : A ≤ comapBase (K := K) R := fun a ha => hEq ▸ hAR a ha
  have hRA : R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart A X'.v) :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.mem_spec_polynomialChart_of_le_comapBase hB hV F₀.var hA₀X hAX hRs hA2
  rw [hEq]
  exact (hB.spec_iff.1 (comapBase_mem_spec_of_mem_spec_polynomialChart hB X'.indep hRA)).2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
