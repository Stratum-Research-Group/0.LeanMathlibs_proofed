import Desingularization.WeakFactorization.ToricMonomialConditions
import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.PrimeParameters
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.ToricPointMonoids
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity IsLocalRing

universe u

theorem mem_span_prod_of_forall_mem_span {A : Type*} [CommRing A] {ι : Type*} [DecidableEq ι] (z : ι → A)
    (hp : ∀ i, (Ideal.span {z i}).IsPrime) (hd : ∀ i j, i ≠ j → z i ∉ Ideal.span {z j}) (S : Finset ι) (x : A)
    (hx : ∀ i ∈ S, x ∈ Ideal.span {z i}) : x ∈ Ideal.span {∏ i ∈ S, z i} := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | insert a S ha ih =>
    have hxS : x ∈ Ideal.span {∏ i ∈ S, z i} := ih x (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hxS
    have hxa : y * ∏ i ∈ S, z i ∈ Ideal.span {z a} := hx a (Finset.mem_insert_self a S)
    have := hp a
    rcases (hp a).mem_or_mem hxa with hy | hP
    · obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      rw [Finset.prod_insert ha, Ideal.mem_span_singleton']
      exact ⟨w, by ring⟩
    · obtain ⟨i, hi, hzi⟩ := Ideal.IsPrime.prod_mem_iff.mp hP
      exact absurd hzi (hd i a (fun h => ha (h ▸ hi)))

end Desingularization.WeakFactorization.ToricPointMonoids

namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity IsLocalRing

universe u

private theorem linearIndependent_toCotangent_of_span_eq {A : Type*} [CommRing A] [IsRegularLocalRing A] {m : ℕ}
    (z : Fin m → A) (hspan : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal A)
    (hdim : ringKrullDim A = m) (hz : ∀ i, z i ∈ IsLocalRing.maximalIdeal A) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun i => (IsLocalRing.maximalIdeal A).toCotangent ⟨z i, hz i⟩) := by
  classical
  set 𝔪 := IsLocalRing.maximalIdeal A
  have hfin : Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) = m := by
    have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)
    rw [hdim, IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h1
    exact_mod_cast h1
  have htop : Submodule.span A (Set.range fun i => (⟨z i, hz i⟩ : 𝔪)) = ⊤ := by
    apply Submodule.map_injective_of_injective 𝔪.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hspan
  have hspan' := (IsLocalRing.CotangentSpace.span_image_eq_top_iff (R := A)).mpr htop
  rw [← Set.range_comp] at hspan'
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · exact hspan'.ge
  · simpa using hfin.symm

private theorem notMem_span_singleton_of_linearIndependent {A : Type*} [CommRing A] [IsLocalRing A] {m : ℕ}
    (z : Fin m → A) (hz : ∀ i, z i ∈ IsLocalRing.maximalIdeal A)
    (hli : LinearIndependent (IsLocalRing.ResidueField A)
      (fun i => (IsLocalRing.maximalIdeal A).toCotangent ⟨z i, hz i⟩)) :
    ∀ i j, i ≠ j → z i ∉ Ideal.span {z j} := by
  intro i j hij hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  apply hli.notMem_span_image (s := {j}) (x := i) (by simpa using hij)
  rw [Set.image_singleton]
  have e : (⟨z i, hz i⟩ : IsLocalRing.maximalIdeal A) = c • ⟨z j, hz j⟩ :=
    Subtype.ext (by simp [hc])
  have : (IsLocalRing.maximalIdeal A).toCotangent ⟨z i, hz i⟩ =
      c • (IsLocalRing.maximalIdeal A).toCotangent ⟨z j, hz j⟩ := by
    rw [e, map_smul]
  rw [this, ← algebraMap_smul (IsLocalRing.ResidueField A) c]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem principal_radical_of_snc : SncRadicalPrincipal.{u} := by
  intro k K _ _ _ _ π R hpt hsnc
  have : PerfectBaseField k := PerfectBaseField.of_perfectField k
  have : IsLocalRing R := SemistableReduction.BirationalAlgebra.AwaySubalgebras.isLocalRing_of_isLocalSubalgebra
    (SemistableReduction.BirationalAlgebra.Localizations.isLocal_isNormal_essFiniteType_of_isPoint hpt).1
  obtain ⟨hreg, m, z, S, hspan, hdim, hrad⟩ := isRegularLocalRing_and_exists_params_of_snc
    (SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)
    (SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k) π R hpt hsnc
  have hz : ∀ i, z i ∈ IsLocalRing.maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hli := linearIndependent_toCotangent_of_span_eq z hspan hdim hz
  have hprime : ∀ i, (Ideal.span {z i}).IsPrime :=
    LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isPrime_span_singleton z hz hli
  have hdist := notMem_span_singleton_of_linearIndependent z hz hli
  refine ⟨((∏ i ∈ S, z i : R) : K), ?_⟩
  show LogRegularModels.radical R (π R) = _
  rw [hrad]
  ext f
  simp only [LogRegularModels.radical, Set.mem_ofPred_eq, mem_spanIn_singleton]
  constructor
  · rintro ⟨hf, n, r, hr, hfr⟩
    have hmem : (⟨f, hf⟩ : R) ^ n ∈ Ideal.span {∏ i ∈ S, z i} := by
      rw [Ideal.mem_span_singleton']
      exact ⟨⟨r, hr⟩, Subtype.ext (by simpa using hfr.symm)⟩
    have hall : ∀ i ∈ S, (⟨f, hf⟩ : R) ∈ Ideal.span {z i} := by
      intro i hi
      refine (hprime i).mem_of_pow_mem n (Ideal.span_singleton_le_span_singleton.mpr ?_ hmem)
      exact Finset.dvd_prod_of_mem z hi
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
      (ToricPointMonoids.mem_span_prod_of_forall_mem_span z hprime hdist S _ hall)
    exact ⟨c, c.2, by simpa using (congrArg Subtype.val hc).symm⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨R.mul_mem hr (∏ i ∈ S, z i).2, 1, r, hr, by simp⟩

end Desingularization.WeakFactorization
