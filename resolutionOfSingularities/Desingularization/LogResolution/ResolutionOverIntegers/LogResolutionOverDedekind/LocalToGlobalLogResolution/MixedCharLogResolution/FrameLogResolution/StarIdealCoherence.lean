import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StarIdealMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u


section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {πb : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K}

theorem spanIn_singleton_one (R : Subalgebra k K) : spanIn R {1} = R :=
  Set.Subset.antisymm (spanIn_subset_self (Set.singleton_subset_iff.mpr R.one_mem))
    (subset_spanIn_of_isUnitIn_mem (Submodule.subset_span rfl) (NormalAffineChart.isUnitIn_one R))

theorem ne_top_of_two_le_ncard_components {π : IdealSheaf k K} {η : Subalgebra k K} (h : 2 ≤ (components V π η).ncard) : η ≠ ⊤ := by
  rintro rfl
  have hsub : components V π ⊤ ⊆ {⊤} := fun ξ hξ => by
    have := hξ.2.1
    exact Set.mem_singleton_iff.mpr (top_le_iff.mp this)
  have := Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [Set.ncard_singleton] at this
  omega

theorem isOpenSubspace_setOf_not_le_finite (hI : IdealSheafProperties k) (hVar : VarietyProperties k) (hV : IsNormalVariety V) (F : Set (Subalgebra k K)) (hF : F.Finite)
    (hFV : ∀ ρ ∈ F, ρ ∈ V ∧ ρ ≠ ⊤) : IsOpenSubspace {R₁ | R₁ ∈ V ∧ ∀ ρ ∈ F, ¬ R₁ ≤ ρ} V := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    have : {R₁ | R₁ ∈ V ∧ ∀ ρ ∈ (∅ : Set (Subalgebra k K)), ¬ R₁ ≤ ρ} = V := by ext; simp
    rw [this]; exact isOpenSubspace_self hV
  | @insert ρ F _ _ ih =>
    have h1 := (hI.closure hV (hFV ρ (Set.mem_insert _ _)).1 (hFV ρ (Set.mem_insert _ _)).2).2
    have h2 := ih (fun ρ' hρ' => hFV ρ' (Set.mem_insert_of_mem _ hρ'))
    have : {R₁ | R₁ ∈ V ∧ ∀ ρ' ∈ insert ρ F, ¬ R₁ ≤ ρ'} =
        {R₁ | R₁ ∈ V ∧ ¬ R₁ ≤ ρ} ∩ {R₁ | R₁ ∈ V ∧ ∀ ρ' ∈ F, ¬ R₁ ≤ ρ'} := by
      ext R₁; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_inter_iff, forall_eq_or_imp]; tauto
    rw [this]; exact hVar.inter h1 h2

variable {η : Subalgebra k K} {w : components V (πb) η → ℚ}

theorem isUnitIn_of_one_mem {π : IdealSheaf k K} {R : Subalgebra k K} {m : K} (h1 : (1 : K) ∈ π R) (hm : m ∈ boundaryMonoid π R) :
    IsUnitIn R m := by
  obtain ⟨-, n, hn⟩ := hm.2.2 h1
  rw [one_pow] at hn
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hn
  have hg' : (g : K) * m = 1 := hg
  refine ⟨hm.1, hm.2.1, ?_⟩
  have : m⁻¹ = (g : K) := by rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hm.2.1]; exact hg'
  rw [this]; exact g.2

theorem one_notMem_boundaryIdeal_of_le (hL : OrdIsMonoidValuation k) (hGS : StarSubdivisionSetting T πb V η) {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η)
    (hne : (components V (πb) η).Nonempty) : (1 : K) ∉ πb R := by
  obtain ⟨ξ, hξV, hηξ, hc⟩ := hne
  obtain ⟨-, g, hg, hgu, -⟩ := hc
  intro h1
  obtain ⟨m, hm, hu⟩ := (hGS.gen R hR ξ hξV (hRη.trans hηξ)).2 g hg
  have hmR := isUnitIn_of_one_mem h1 hm
  have hle := hRη.trans hηξ
  apply hgu
  have h0 : m ≠ 0 := hmR.2.1
  have : g = (g / m) * m := by field_simp
  rw [this]; exact NormalAffineChart.IsUnitIn.mul hu ⟨hle hmR.1, hmR.2.1, hle hmR.2.2⟩

theorem exists_le_weightedOrderSum_laurentMonomial_nsmul (hL : OrdIsMonoidValuation k) (hI : IdealSheafProperties k) (hGS : StarSubdivisionSetting T πb V η) (hηV : η ∈ V) {R : Subalgebra k K}
    (hR : R ∈ V) (hRη : R ≤ η) {r : ℕ} {e : Fin r → Kˣ} {a : Fin r → ℤ} (hm : laurentMonomial e a ∈ boundaryMonoid (πb) R)
    (hpos : 0 < weightedOrderSum V (πb) η w (laurentMonomial e a)) (N : ℕ) :
    ∃ n : ℕ, (N : ℚ) ≤ weightedOrderSum V (πb) η w (laurentMonomial e (n • a)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((N : ℚ) / weightedOrderSum V (πb) η w (laurentMonomial e a))
  refine ⟨n, ?_⟩
  rw [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_nsmul, weightedOrderSum_pow hL hI hGS hηV hR hRη hm n]
  rwa [div_le_iff₀ hpos] at hn

theorem isCoherentIdeal_starIdeal (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : OrdIsMonoidValuation k)
    (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialUnitLogCoord : MonomialEqUnitMulLogCoordMonomial k) (hGS : StarSubdivisionSetting T πb V η) (hηV : η ∈ V)
    (hηS : IsStratum (πb) η) (hw : ∀ ξ, 0 < w ξ) (hcard : 2 ≤ (components V (πb) η).ncard) (N : ℕ) :
    IsCoherentIdeal V (starIdeal V (πb) η w N) := by
  have hVv := hGS.var
  have hsub := boundaryIdeal_subset hGS
  apply hI.loc
  intro R hR
  by_cases hRη : R ≤ η
  swap
  · obtain ⟨A, hA, hRA, hAsub⟩ := (hI.closure hVv hηV (ne_top_of_two_le_ncard_components hcard)).2.2 R ⟨hR, hRη⟩
    refine ⟨A, {1}, hA, hRA, ⟨Set.singleton_subset_iff.mpr A.one_mem, fun R₁ hR₁ => ?_⟩, 1, rfl, one_ne_zero⟩
    rw [starIdeal_of_not_le (hsub _) (hAsub hR₁).2, spanIn_singleton_one]
  obtain ⟨A, r, c, d, e, Q, y, W, a₀, hch, hAV, hRA, -, hU⟩ := hGS.chartAt R hR hRη
  have hne : (components V πb η).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hEA : monomialsOfWeightGE V πb η w N e Q ⊆ A := by
    rintro x ⟨a, ha, rfl, -⟩; exact laurentMonomial_mem_of_isToricLogChart hch ha
  obtain ⟨T₀, hTE, hTfin, hTspan⟩ := hB.fin_span (hB.chart hch.1).1 hEA
  have hEsub : ∀ R₁ ∈ spec A, monomialsOfWeightGE V πb η w N e Q ⊆ spanIn R₁ T₀ := by
    intro R₁ hR₁ x hx
    have : x ∈ spanIn A T₀ := by rw [hTspan]; exact Submodule.subset_span hx
    exact spanIn_subset_spanIn_of_le (le_of_mem_spec hR₁) T₀ this
  obtain ⟨a₁, ha₁, hpos₁⟩ := exists_weightedOrderSum_laurentMonomial_pos hB hVar hL hI hCG hMonomialUnitLogCoord hGS hηV hw hch hRA hR hRη hne
  obtain ⟨n₁, hn₁⟩ := exists_le_weightedOrderSum_laurentMonomial_nsmul hL hI hGS hηV hR hRη (laurentMonomial_mem_boundaryMonoid_of_isToricLogChart hch hRA (hsub _) ha₁) hpos₁ N
  have hE₁ : laurentMonomial e (n₁ • a₁) ∈ monomialsOfWeightGE V (πb) η w N e Q :=
    ⟨n₁ • a₁, AddSubmonoid.nsmul_mem _ ha₁ n₁, rfl, hn₁⟩
  have hTne : ∃ f ∈ T₀, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hbot : Submodule.span (A) T₀ = ⊥ := Submodule.span_eq_bot.mpr hcon
    have hmem : laurentMonomial e (n₁ • a₁) ∈ spanIn (A) T₀ := by
      rw [hTspan]; exact Submodule.subset_span hE₁
    change laurentMonomial e (n₁ • a₁) ∈ Submodule.span (A) T₀ at hmem
    rw [hbot, Submodule.mem_bot] at hmem
    exact Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero _ _ hmem
  refine ⟨A, T₀, hch.1, hRA, ⟨hTE.trans hEA, fun R₁ hR₁ => ?_⟩, hTne⟩
  by_cases h : R₁ ≤ η
  · rw [starIdeal_eq_spanIn_monomialsOfWeightGE hL hCG hMonomialUnitLogCoord hGS hch hR₁ h N]
    apply Set.Subset.antisymm
    · exact Submodule.span_le.mpr (hEsub R₁ hR₁)
    · exact Submodule.span_mono hTE
  · rw [starIdeal_of_not_le (hsub _) h]
    apply Set.Subset.antisymm
    · obtain ⟨a, ha, hua, hpos⟩ := exists_isUnitIn_weightedOrderSum_pos_of_not_le hL hI hCG hMonomialUnitLogCoord hGS hηV hηS hw hch hAV hRA hRη hU hR₁ h
      obtain ⟨n, hn⟩ := exists_le_weightedOrderSum_laurentMonomial_nsmul hL hI hGS hηV hR hRη (laurentMonomial_mem_boundaryMonoid_of_isToricLogChart hch hRA (hsub _) ha) hpos N
      have hE : laurentMonomial e (n • a) ∈ monomialsOfWeightGE V (πb) η w N e Q :=
        ⟨n • a, AddSubmonoid.nsmul_mem _ ha n, rfl, hn⟩
      have hu : IsUnitIn R₁ (laurentMonomial e (n • a)) := by rw [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_nsmul]; exact isUnitIn_pow hua n
      exact subset_spanIn_of_isUnitIn_mem (hEsub R₁ hR₁ hE) hu
    · exact spanIn_subset_self ((hTE.trans hEA).trans (le_of_mem_spec hR₁))
end


end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
