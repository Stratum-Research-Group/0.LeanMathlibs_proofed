import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.LogBlowupPointMonomials
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
universe u

theorem logBlowupPointReparametrization (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k)
    (hGC : ExistsLogChartNearPoint k) (hCG : LogChartPointHasLogCoord k) (hCS : LogChartSaturatedExtension k) (hLogChartTaylorExistsUnique : LogChartTaylorExistsUnique k) (hDeformationExtension : Desingularization.SemistableReduction.BallFamilies.DeformationExtensionProperties k) :
    LogBlowupPointReparametrization k := by
  intro K _ _ π R S hRpt hSpt hπR hπRS hπSR C q n hq hS
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C.bdry
  have hmR : laurentMonomial C.e a₀ ∈ R := laurentMonomial_mem C ha₀Q
  have hrad1 : Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {laurentMonomial C.e a₀} := hrad
  let π₀ : Desingularization.LogRegularModels.IdealSheaf k K := fun R'' => Desingularization.LogRegularModels.spanIn R'' {laurentMonomial C.e a₀}
  have hrad0 : Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R (π₀ R) := hrad1.trans (rad_spanIn R {laurentMonomial C.e a₀}).symm
  let C₀ : Desingularization.LogRegularModels.LogCoordinates R (π₀ R) := logCoordOfRadEq C hrad0
  obtain ⟨A₀, hA₀, hRA₀⟩ := hRpt
  obtain ⟨f, hfA₀, hfU, hmf⟩ :=
    hB.spread hRA₀ (Set.finite_singleton (laurentMonomial C.e a₀)) (Set.singleton_subset_iff.2 hmR)
  have hA₁ := hB.away_chart hA₀ hfA₀ hfU.2.1
  have hRA₁ : R ∈ Desingularization.LogRegularModels.spec (away A₀ f) := by rw [hA₁.2]; exact ⟨hRA₀, hfU⟩
  have hGen : IsGeneratedOn (away A₀ f) π₀ {laurentMonomial C.e a₀} := ⟨hmf, fun _ _ => rfl⟩
  obtain ⟨s, hsA₁, hsU, a₀', hLC⟩ :=
    hGC K π₀ (away A₀ f) R hA₁.1 hRA₁ ⟨{laurentMonomial C.e a₀}, Set.finite_singleton _, hGen⟩ C₀
  have hA := hB.away_chart hA₁.1 hsA₁ hsU.2.1
  have hRA : R ∈ Desingularization.LogRegularModels.spec (away (away A₀ f) s) := by rw [hA.2]; exact ⟨hRA₁, hsU⟩
  have hAR : away (away A₀ f) s ≤ R := le_of_mem_spec hB hRA
  have hLCc := hLC
  obtain ⟨-, -, -, -, -, -, ha₀'Q, -, hradA⟩ := hLCc
  have hm'R : laurentMonomial C.e a₀' ∈ R := laurentMonomial_mem C ha₀'Q
  have hradR : Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {laurentMonomial C.e a₀'} := hrad0.trans (hradA R hRA)
  let M : AddSubmonoid (Fin C.r → ℤ) := C.Q ⊔ AddSubmonoid.closure ((fun i => q i - q 0) '' Set.Iic n)
  have hfin : ((fun i => q i - q 0) '' Set.Iic n).Finite := (Set.finite_Iic n).image _
  have hMfg : M.FG := C.fg.sup ((AddSubmonoid.fg_iff _).2 ⟨_, rfl, hfin⟩)
  have hQQ' : C.Q ≤ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation M := le_sup_left.trans (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation M)
  have hgen : ∀ i ∈ Set.Iic n, q i - q 0 ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation M := fun i hi =>
    Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation M (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure ⟨i, hi, rfl⟩))
  let π' : Desingularization.LogRegularModels.IdealSheaf k K := fun _ => {laurentMonomial C.e a₀'}
  obtain ⟨-, hLC'⟩ := hCS K π₀ π' (away (away A₀ f) s) C.r C.c C.d C.e C.Q (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation M) C.y C.W a₀' hLC hQQ'
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation M hMfg) (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem M) (fun _ _ => rfl)
  have hLCc' := hLC'
  obtain ⟨hA'ch, -⟩ := hLCc'
  have hLeAdjoin : R ≤ Algebra.adjoin k ((R : Set K) ∪ (fun i => laurentMonomial C.e (q i - q 0)) '' Set.Iic n) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hMD : M ≤ monomialSubmonoid C.e (Algebra.adjoin k ((R : Set K) ∪ (fun i => laurentMonomial C.e (q i - q 0)) '' Set.Iic n)) := by
    refine sup_le ?_ ?_
    · intro a ha
      exact mem_monomialSubmonoid.2 (hLeAdjoin (laurentMonomial_mem C ha))
    · rw [AddSubmonoid.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      exact SetLike.mem_coe.2 (mem_monomialSubmonoid.2 (Algebra.subset_adjoin (Or.inr ⟨i, hi, rfl⟩)))
  have hA'B : Algebra.adjoin k ((away (away A₀ f) s : Set K) ∪ {f | ∃ a ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation M, f = laurentMonomial C.e a}) ≤
      Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun i => laurentMonomial C.e (q i - q 0)) '' Set.Iic n)) := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact le_normalize _ (hLeAdjoin (hAR hx))
    · exact Algebra.subset_adjoin (isIntegral_laurentMonomial_of_mem_saturation hMD ha)
  have hRS : R ≤ S := hLeAdjoin.trans ((le_normalize _).trans (le_of_mem_spec hB hS))
  have hSA' : S ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k ((away (away A₀ f) s : Set K) ∪ {f | ∃ a ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation M, f = laurentMonomial C.e a})) := by
    apply mem_spec_of_le_normalize hB hA'ch hS hA'B
    intro R' hR'A' hdom
    have hA'R' := le_of_mem_spec hB hR'A'
    have hAA' : away (away A₀ f) s ≤
        Algebra.adjoin k ((away (away A₀ f) s : Set K) ∪ {f | ∃ a ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation M, f = laurentMonomial C.e a}) :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hRR' : R ≤ R' := le_of_mem_spec_of_dominates hB hRA (hAA'.trans hA'R') hRS hdom
    apply Algebra.adjoin_le
    rintro x (hx | ⟨i, hi, rfl⟩)
    · exact hRR' hx
    · exact hA'R' (Algebra.subset_adjoin (Or.inr ⟨_, hgen i hi, rfl⟩))
  obtain ⟨C'', φ, -, -, -, -, hT⟩ := hCG K π' _ C.r C.c C.d C.e (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation M) C.y C.W a₀' hLC' S hSA'
  have hradS : Desingularization.LogRegularModels.radical S (π' S) = Desingularization.LogRegularModels.radical S (π S) := (radical_boundary_eq_radical_singleton_of_le hRS hπR hπRS hπSR hm'R hradR).symm
  exact ⟨logCoordOfRadEq C'' hradS, fun τ τ' h1 h2 => hT τ τ' h1 h2⟩

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
