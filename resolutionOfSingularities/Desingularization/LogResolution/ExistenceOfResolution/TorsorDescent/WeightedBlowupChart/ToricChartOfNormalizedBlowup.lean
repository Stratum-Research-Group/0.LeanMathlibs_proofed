import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.NormalizedBlowupToricChart.ToricChartCondition
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.MonomialDivisorCondition
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PolynomialChartAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PolynomialChartEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ProductAffineSpaceNormality
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SpanPowerNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BasicOpenRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BasicOpenRestrictionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BoundaryZariskiCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BoundaryZariskiChartsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialSpans
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialSpansSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PolynomialChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.ToricBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.ToricBlowupChartsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.ToricChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.ToricChartOfNormalizedBlowup
open scoped BigOperators
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.existsToricChartOfNormalizedBlowup_of_divisorOfMonomialEqUnitMulMonomial (k : Type u) [CommRing k] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties k) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k)
    (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hk : ∃ M : Submonoid ℤ, IsLocalization M k) (hP1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.DivisorOfMonomialEqUnitMulMonomial k) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.NormalizedBlowupToricChart.ExistsToricChartOfNormalizedBlowup k := by
  classical
  intro K K' _ _ _ _ _ _ _ _ p F₀ l v G I hp hsnc hind hgen hK hv hI hIinv hmono
  subst hp
  haveI : Fact F₀.p.Prime := ⟨F₀.p_prime⟩
  have hWv : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.isNormalVariety_prodAffineSpace hB hV F₀.var hind hgen
  have hYv : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v) I) := (hN.var hWv hI).1
  refine ⟨hYv, ?_⟩
  intro R' hR'Y h1
  have hR'Y' := hR'Y
  obtain ⟨R₁, hR₁, j, -, -, N₁, -, hR'N₁, hdom₁⟩ := hR'Y'
  obtain ⟨A₁, -, hA₁X, hR₁B⟩ := hR₁
  have hR'loc : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra R' := (hB.spec_iff.1 hR'N₁).1
  have hR₁R' : R₁ ≤ R' := hdom₁.1
  have hA₁R' : A₁ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) R' := fun a ha =>
    hR₁R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.le_of_mem_spec hB hR₁B (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
  have hvR' : ∀ j, v j ∈ R' := fun j =>
    hR₁R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.le_of_mem_spec hB hR₁B (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)))
  obtain ⟨R₀, ⟨hR₀A₁, hdom₀⟩, -⟩ := hB.centre (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLocalSubalgebra_comapBase hR'loc) hA₁R'
  have hR₀X : R₀ ∈ F₀.X := hA₁X hR₀A₁
  have hpullπ : ∀ x ∈ F₀.π R₀, algebraMap K K' x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullToExtension F₀.X F₀.π R' := fun x hx =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.subset_spanIn ⟨x, ⟨R₀, hR₀X, hdom₀, hx⟩, rfl⟩
  have h1R₀ : (1 : K) ∉ F₀.π R₀ := fun h => h1 (by rw [← map_one (algebraMap K K')]; exact hpullπ 1 h)
  obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.exists_boundaryZariskiChart_mem_spec hV hM hk F₀ hsnc hR₀X h1R₀
  have hcR₀ : c.A ≤ R₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.le_of_mem_spec hB hc
  obtain ⟨p₀, hp₀, hp₀U, -, -⟩ := hB.atPrime hcR₀ hc
  set xa : c.A := c.σ (∏ i, c.C.coord i ^ c.C.α i) with hxa
  have hπR₀ : F₀.π R₀ = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R₀ {(xa : K)} := c.pi R₀ hc
  have hxp : xa ∈ p₀ := (hp₀U xa).2 (fun hu => h1R₀ (by rw [hπR₀]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.one_mem_spanIn_of_isUnitIn hu))
  have hxa0 : (xa : K) ≠ 0 := by
    intro h0
    have hpπ := F₀.pπ R₀ hR₀X
    rw [hπR₀, h0] at hpπ
    have : (F₀.p : K) = 0 := by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hpπ
      rw [← hr, smul_zero]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.natCast_prime_ne_zero hk F₀.p_prime this
  have hx0 : algebraMap K K' (xa : K) ≠ 0 := (map_ne_zero _).2 hxa0
  have hBc : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.isNormalAffineChart_polynomialChart c.chart hind hgen
  obtain ⟨Γ, f, hfp, hΓ, hIΓ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.exists_laurentMonomial_generators_on_basicOpen hB hG hP1 F₀ c hind hBc G hK hv I hIinv hmono p₀ hx0 hxp
  have hf0 : (f : K) ≠ 0 := fun h => hfp (by rw [show f = 0 from Subtype.ext h]; exact zero_mem _)
  have hfU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R₀ (f : K) := by
    by_contra h; exact hfp ((hp₀U f).2 h)
  set c' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen c f hf0 with hc'
  have hB'eq : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c'.A v = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) (algebraMap K K' (f : K)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.polynomialChart_restrictBasicOpen c f hf0 v
  have hfB : algebraMap K K' (f : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.algebraMap_mem_polynomialChart c.A v f
  have hf0' : algebraMap K K' (f : K) ≠ 0 := (map_ne_zero _).2 hf0
  obtain ⟨hB'c, hB'spec⟩ := hB.away_chart hBc hfB hf0'
  rw [← hB'eq] at hB'c hB'spec
  have hB'W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c'.A v) ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v := fun R hR => ⟨c'.A, c'.chart, c'.sub, hR⟩
  have hΓB : (Γ : Set K') ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c'.A v := fun γ hγ => by
    rw [hB'eq]; exact Algebra.subset_adjoin (Or.inl (hΓ γ hγ).2.1)
  have hGen : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsGeneratedOn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c'.A v) I (Γ : Set K') := ⟨hΓB, fun R hR => by
    rw [hB'spec] at hR; exact hIΓ R hR.1 hR.2⟩
  have hc'R' : c'.A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) R' := by
    rw [hc', _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen_subalgebra]
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact hdom₀.1 (hcR₀ hx)
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact hdom₀.1 hfU.2.2
  have hB'R' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c'.A v ≤ R' := by
    apply Algebra.adjoin_le
    rintro x (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · exact hc'R' ha
    · exact hvR' j
  obtain ⟨s, hs, hs0, hR'C⟩ := (hN.charts hWv hB'W hGen).1 ⟨hR'Y, hB'R'⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.normalizedBlowupChart_polynomialChart_eq_toricChart] at hR'C
  set E₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.blowupChartMonomials v Γ s with hE₀def
  have hΓ' : ∀ γ ∈ Γ, γ ≠ 0 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial c' v γ := fun γ hγ => by
    obtain ⟨h0, -, z, hz, e⟩ := hΓ γ hγ
    exact ⟨h0, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_restrictBasicOpen_iff c f hf0 v _).2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_iff c v _).2 ⟨z, hz, e⟩)⟩
  have hE₀ : ∀ χ ∈ E₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial c' v χ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_of_mem_blowupChartMonomials c' v Γ hΓ' hs
  have hCb := hN.blc_chart (S := (Γ : Set K')) (s := s) hB'c Γ.finite_toSet
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.normalizedBlowupChart_polynomialChart_eq_toricChart] at hCb
  obtain ⟨hCc, hCinv⟩ := hCb
  have hCG : G.IsHomogeneous (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c'.A (E₀ : Set K')) := hCinv G (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.polynomialChart_isHomogeneous hG c'.A v G hK hv)
    (fun γ hγ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isHomogeneous_of_isLaurentMonomial c' v G hK hv (hΓ' γ hγ).2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isHomogeneous_of_isLaurentMonomial c' v G hK hv (hΓ' s hs).2)
  have hTR : ∀ R'' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c'.A (E₀ : Set K')), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c'.A (E₀ : Set K') ≤ R'' :=
    fun R'' h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.le_of_mem_spec hB h
  have hsubY : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c'.A (E₀ : Set K')) ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.prodAffineSpace F₀.X v) I := by
    intro R hRC
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.normalizedBlowupChart_polynomialChart_eq_toricChart] at hRC
    exact ((hN.charts hWv hB'W hGen).2 ⟨s, hs, hs0, hRC⟩).1
  refine ⟨c', E₀, hE₀, hCc, hCG, hR'C, hsubY, ?_, trivial⟩
  intro R'' hR''
  constructor
  · intro h
    have hle := hTR R'' h
    exact ⟨fun x hx => hle (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.le_normalization hB _ (Algebra.subset_adjoin (Or.inl hx))),
      fun χ hχ => hle (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.le_normalization hB _ (Algebra.subset_adjoin (Or.inr hχ)))⟩
  · rintro ⟨hup, hE⟩
    have hPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsChartPoint R'' := by obtain ⟨A, hA, hRA, -⟩ := hV.pt hYv hR''; exact ⟨A, hA, hRA⟩
    have hnorm : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormal R'' := (hB.pt hPt).2.1
    have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart c'.A (E₀ : Set K') ≤ R'' := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.normalization_le_of_isNormal hB _ hnorm
      apply Algebra.adjoin_le
      rintro x (hx | hx)
      · exact hup hx
      · exact hE x hx
    exact hV.chart_mem hYv hsubY hR'' hle

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.ToricChartOfNormalizedBlowup
