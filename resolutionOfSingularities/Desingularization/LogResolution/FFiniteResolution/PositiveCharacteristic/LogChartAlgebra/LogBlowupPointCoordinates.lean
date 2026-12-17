import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonomialExponents
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.GradedCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogBlowupPoints
universe u

theorem logBlowupPointHasLogCoord (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hN : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties k)
    (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k) (hCS : LogChartSaturatedBaseChange k) (hLogChartTaylorUnique : LogChartTaylorMapExistsUnique k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) :
    LogBlowupPointHasLogCoord k := by
  intro K _ _ π R S hRpt hSpt hπR hπRS hπSR C q n hq hS
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C.bdry
  have hmR : laurentMonomial C.e a₀ ∈ R := laurentMonomial_mem C ha₀Q
  have hrad1 : radicalIn R (π R) = radicalIn R {laurentMonomial C.e a₀} := hrad
  let π₀ : IdealSheaf k K := fun R'' => spanIn R'' {laurentMonomial C.e a₀}
  have hrad0 : radicalIn R (π R) = radicalIn R (π₀ R) := hrad1.trans (radicalIn_spanIn R {laurentMonomial C.e a₀}).symm
  let C₀ : LogCoordinates R (π₀ R) := ofRadicalEq C hrad0
  obtain ⟨A₀, hA₀, hRA₀⟩ := hRpt
  obtain ⟨f, hfA₀, hfU, hmf⟩ :=
    hB.spread hRA₀ (Set.finite_singleton (laurentMonomial C.e a₀)) (Set.singleton_subset_iff.2 hmR)
  have hA₁ := hB.away_chart hA₀ hfA₀ hfU.2.1
  have hRA₁ : R ∈ spec (localizationAway A₀ f) := by rw [hA₁.2]; exact ⟨hRA₀, hfU⟩
  have hGen : IsGeneratedOn (localizationAway A₀ f) π₀ {laurentMonomial C.e a₀} := ⟨hmf, fun _ _ => rfl⟩
  obtain ⟨s, hsA₁, hsU, a₀', hLC⟩ :=
    hGC K π₀ (localizationAway A₀ f) R hA₁.1 hRA₁ ⟨{laurentMonomial C.e a₀}, Set.finite_singleton _, hGen⟩ C₀
  have hA := hB.away_chart hA₁.1 hsA₁ hsU.2.1
  have hRA : R ∈ spec (localizationAway (localizationAway A₀ f) s) := by rw [hA.2]; exact ⟨hRA₁, hsU⟩
  have hAR : localizationAway (localizationAway A₀ f) s ≤ R := le_of_mem_spec hB hRA
  have hLCc := hLC
  obtain ⟨-, -, -, -, -, -, ha₀'Q, -, hradA⟩ := hLCc
  have hm'R : laurentMonomial C.e a₀' ∈ R := laurentMonomial_mem C ha₀'Q
  have hradR : radicalIn R (π R) = radicalIn R {laurentMonomial C.e a₀'} := hrad0.trans (hradA R hRA)
  let M : AddSubmonoid (Fin C.r → ℤ) := C.Q ⊔ AddSubmonoid.closure ((fun i => q i - q 0) '' Set.Iic n)
  have hfin : ((fun i => q i - q 0) '' Set.Iic n).Finite := (Set.finite_Iic n).image _
  have hMfg : M.FG := C.fg.sup ((AddSubmonoid.fg_iff _).2 ⟨_, rfl, hfin⟩)
  have hQQ' : C.Q ≤ saturation M := le_sup_left.trans (le_saturation M)
  have hgen : ∀ i ∈ Set.Iic n, q i - q 0 ∈ saturation M := fun i hi =>
    le_saturation M (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure ⟨i, hi, rfl⟩))
  let π' : IdealSheaf k K := fun _ => {laurentMonomial C.e a₀'}
  obtain ⟨-, hLC'⟩ := hCS K π₀ π' (localizationAway (localizationAway A₀ f) s) C.r C.c C.d C.e C.Q (saturation M) C.y C.W a₀' hLC hQQ'
    (saturation_fg M hMfg) (mem_saturation_of_nsmul_mem_saturation M) (fun _ _ => rfl)
  have hLCc' := hLC'
  obtain ⟨hA'ch, -⟩ := hLCc'
  have hLeAdjoinMonomials : R ≤ Algebra.adjoin k ((R : Set K) ∪ (fun i => laurentMonomial C.e (q i - q 0)) '' Set.Iic n) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hMD : M ≤ monomialExponents C.e (Algebra.adjoin k ((R : Set K) ∪ (fun i => laurentMonomial C.e (q i - q 0)) '' Set.Iic n)) := by
    refine sup_le ?_ ?_
    · intro a ha
      exact mem_monomialExponents_iff.2 (hLeAdjoinMonomials (laurentMonomial_mem C ha))
    · rw [AddSubmonoid.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      exact SetLike.mem_coe.2 (mem_monomialExponents_iff.2 (Algebra.subset_adjoin (Or.inr ⟨i, hi, rfl⟩)))
  have hA'B : Algebra.adjoin k ((localizationAway (localizationAway A₀ f) s : Set K) ∪ {f | ∃ a ∈ saturation M, f = laurentMonomial C.e a}) ≤
      GlobalPresentations.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun i => laurentMonomial C.e (q i - q 0)) '' Set.Iic n)) := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact le_normalization _ (hLeAdjoinMonomials (hAR hx))
    · exact Algebra.subset_adjoin (isIntegral_laurentMonomial_of_mem_saturation hMD ha)
  have hRS : R ≤ S := hLeAdjoinMonomials.trans ((le_normalization _).trans (le_of_mem_spec hB hS))
  have hSA' : S ∈ spec (Algebra.adjoin k ((localizationAway (localizationAway A₀ f) s : Set K) ∪ {f | ∃ a ∈ saturation M, f = laurentMonomial C.e a})) := by
    apply mem_spec_of_mem_spec_normalization hB hA'ch hS hA'B
    intro R' hR'A' hdom
    have hA'R' := le_of_mem_spec hB hR'A'
    have hAA' : localizationAway (localizationAway A₀ f) s ≤
        Algebra.adjoin k ((localizationAway (localizationAway A₀ f) s : Set K) ∪ {f | ∃ a ∈ saturation M, f = laurentMonomial C.e a}) :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hRR' : R ≤ R' := le_of_mem_spec_of_dominates hB hRA (hAA'.trans hA'R') hRS hdom
    apply Algebra.adjoin_le
    rintro x (hx | ⟨i, hi, rfl⟩)
    · exact hRR' hx
    · exact hA'R' (Algebra.subset_adjoin (Or.inr ⟨_, hgen i hi, rfl⟩))
  obtain ⟨C'', φ, -, -, -, -, hT⟩ := hCG K π' _ C.r C.c C.d C.e (saturation M) C.y C.W a₀' hLC' S hSA'
  have hradS : radicalIn S (π' S) = radicalIn S (π S) := (radicalIn_eq_radicalIn_singleton_of_le hRS hπR hπRS hπSR hm'R hradR).symm
  exact ⟨ofRadicalEq C'' hradS, fun τ τ' h1 h2 => hT τ τ' h1 h2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
