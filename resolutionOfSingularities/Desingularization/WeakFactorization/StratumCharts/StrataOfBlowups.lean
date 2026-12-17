import Desingularization.WeakFactorization.StratumCharts.NonUnits
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.StratumCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs Desingularization.WeakFactorization.BarycentricBlowups

universe u

noncomputable def orderOneIndices {k K : Type u} [Field k] [Field K] [Algebra k K] (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (C₀ : Set (Subalgebra k K))
    {r : ℕ} (e : Fin r → Kˣ) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter (fun i => ∃ ζ ∈ C₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ζ (e i : K) = 1)

theorem mem_orderOneIndices {k K : Type u} [Field k] [Field K] [Algebra k K] {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {C₀ : Set (Subalgebra k K)}
    {r : ℕ} {e : Fin r → Kˣ} {i : Fin r} : i ∈ orderOneIndices π C₀ e ↔ ∃ ζ ∈ C₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ζ (e i : K) = 1 := by
  classical
  unfold orderOneIndices
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]
include F

theorem exists_component_nonunit_coord {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V) {η : Subalgebra k K}
    (hηV : η ∈ V) {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η) (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback X π₀ R))
    (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) (T : Finset (Fin Cd.r)) (hTc : T.card = (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard)
    (hT : ∀ i, i ∈ T ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn η (Cd.e i : K)) :
    ∀ i ∈ T, ∃ ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ (Cd.e i : K) := by
  classical
  obtain ⟨idx, hinj, hidx⟩ := exists_coordinate_index F hG hR Cd hCd
  have hsub : ∀ ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η, ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R :=
    fun ξ h => ⟨h.1, hRη.trans h.2.1, h.2.2⟩
  let ι : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R := fun ξ => ⟨ξ.1, hsub ξ.1 ξ.2⟩
  have hι : Function.Injective ι := fun x y h => Subtype.ext (by simpa [ι] using congrArg Subtype.val h)
  have : Fintype (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η) := (F.local_toric_structure.fin K X π₀ V hG η hηV).fintype
  have himg : Finset.univ.image (fun ξ => idx (ι ξ)) = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 hi
      rw [hT]
      intro hu
      exact (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.generator_mem_nonUnits (hidx (ι ξ)).2).2 (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.isUnit_of_le ξ.2.2.1 hu)
    · rw [Finset.card_image_of_injective (f := fun ξ => idx (ι ξ)) _ (hinj.comp hι), Finset.card_univ, hTc,
        ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  intro i hi
  rw [← himg] at hi
  obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 hi
  exact ⟨ξ.1, ξ.2, (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.generator_mem_nonUnits (hidx (ι ξ)).2).2⟩

theorem components_of_stratum_blowup_at {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V)
    (hsnc : ∀ R ∈ V, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X π₀) R) {η : Subalgebra k K} (hηV : η ∈ V) (hη : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) η)
    (h2 : 2 ≤ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard) {R : Subalgebra k K} (hR : R ∈ V)
    (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback X π₀ R)) (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) (T : Finset (Fin Cd.r))
    (hcl : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R = _root_.Desingularization.LogRegularModels.spanIn R ((fun i => (Cd.e i : K)) '' (T : Set (Fin Cd.r))))
    {ρ : Subalgebra k K} (hρ : ρ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (hd : _root_.Desingularization.LogRegularModels.Dominates ρ R) (hρs : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ)
    {ξ' : Subalgebra k K} {C₀ : Set (Subalgebra k K)}
    (hC : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ = insert ξ' C₀)
    (hξ' : ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ' (Cd.e i : K) = if i ∈ T then 1 else 0)
    (hco : ∀ ζ ∈ C₀, ∃ i, ∀ c, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (Cd.e c : K) = if c = i then 1 else 0)
    (hinj : ∀ ζ ∈ C₀, ∀ ζ₂ ∈ C₀, ∀ i,
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (Cd.e i : K) = 1 → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ₂ (Cd.e i : K) = 1 → ζ = ζ₂)
    {j : Fin Cd.r} (hjT : j ∈ T) (hj : ∀ ζ ∈ C₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (Cd.e j : K) = 0) :
    ρ ∈ _root_.Desingularization.LogRegularModels.spec (chartAlgebra R Cd.e T j) ∧ j ∉ orderOneIndices (_root_.Desingularization.LogRegularModels.pullback X π₀) C₀ Cd.e ∧
      ∀ x ∈ chartAlgebra R Cd.e T j, (x ∈ _root_.Desingularization.LogRegularModels.nonUnits ρ ↔
        x ∈ chartFaceSet R Cd.e T j (T ∪ orderOneIndices (_root_.Desingularization.LogRegularModels.pullback X π₀) C₀ Cd.e) (orderOneIndices (_root_.Desingularization.LogRegularModels.pullback X π₀) C₀ Cd.e ∩ T)) := by
  classical
  have hV := hG.2.2.1
  have hπ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V (_root_.Desingularization.LogRegularModels.pullback X π₀) := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isIdeal_pull F.coherent_ideals hG
  have hG' := (star_points F hG hsnc hηV hη h2).1
  have he : ∀ i, (Cd.e i : K) ∈ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ := fun i =>
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.mem_mono_of_dominates F.subalgebra_spectrum F.coherent_ideals hG hR (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isLocalSubalgebra_of_mem_normalizedBlowup F.subalgebra_spectrum hρ) hd (coordinate_mem_monomials F hV hπ hR Cd hCd i)
  have hratio : ∀ t ∈ T, (Cd.e t : K) / Cd.e j ∈ ρ := fun t ht =>
    coord_ratio_mem F hG' hρ Cd.e he T hC hξ' hco hjT hj ht
  have hρB := mem_spec_adjoin_ratios F hG hηV h2 hR Cd hCd T hcl hjT hρ hd hratio
  set I := orderOneIndices (_root_.Desingularization.LogRegularModels.pullback X π₀) C₀ Cd.e with hIdef
  have hIset : ((I : Finset (Fin Cd.r)) : Set (Fin Cd.r)) =
      {i | ∃ ζ ∈ C₀, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (Cd.e i : K) = 1} := by
    ext i; simp only [Finset.mem_coe, Set.mem_ofPred_eq, hIdef, mem_orderOneIndices]
  have hjI : j ∉ I := by
    rw [hIdef, mem_orderOneIndices]
    rintro ⟨ζ, hζ, h⟩
    rw [hj ζ hζ] at h
    exact absurd h (by decide)
  have hξ'c : ξ' ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ := by rw [hC]; exact Set.mem_insert _ _
  have heT : ∀ i ∈ T, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ρ (Cd.e i : K) := by
    intro i hi hu
    have := (ord_nonneg_and_eq_zero_iff F hG' hρ (he i) hξ'c).2.2 (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.isUnit_of_le hξ'c.2.1 hu)
    rw [hξ', if_pos hi] at this
    exact absurd this (by decide)
  have hnuS : ∀ i ∈ T ∪ I, (Cd.e i : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits ρ := by
    intro i hi
    refine ⟨(he i).1, ?_⟩
    rcases Finset.mem_union.1 hi with hiT | hiI
    · exact heT i hiT
    · obtain ⟨ζ, hζ, hord⟩ := mem_orderOneIndices.1 (hIdef ▸ hiI)
      exact coord_not_isUnitIn_of_ord_eq_one F hG' hρ Cd.e he T hC hξ' hco hjT hj hζ hord
  have hnuτ : ∀ i ∈ I ∩ T, (Cd.e i : K) / Cd.e j ∈ _root_.Desingularization.LogRegularModels.nonUnits ρ := by
    intro i hi
    obtain ⟨hiI, hiT⟩ := Finset.mem_inter.1 hi
    obtain ⟨ζ, hζ, hord⟩ := mem_orderOneIndices.1 (hIdef ▸ hiI)
    exact ⟨hratio i hiT, coord_ratio_not_isUnitIn F hG' hρ Cd.e he T hC hξ' hco hjT hj hζ hord⟩
  have hrad : ∀ x ∈ _root_.Desingularization.LogRegularModels.nonUnits ρ, x ∈ _root_.Desingularization.LogRegularModels.radical ρ (chartGenerators Cd.e T (I : Set (Fin Cd.r)) j) := by
    intro x hx
    obtain ⟨hxρ, n, hn⟩ := hρs.2 hx
    refine ⟨hxρ, n, ?_⟩
    have hsub : _root_.Desingularization.LogRegularModels.nonUnits ρ ∩ _root_.Desingularization.LogRegularModels.monomials (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ ⊆ _root_.Desingularization.LogRegularModels.spanIn ρ (chartGenerators Cd.e T (I : Set (Fin Cd.r)) j) := by
      intro m hm
      rw [hIset]
      exact monomial_mem_span_chartGenerators F hG' hρ Cd.e he T hC hξ' hco hinj hjT hj hm.2 hm.1.2
    exact (Submodule.span_le.2 hsub) hn
  exact ⟨hρB, hjI, nonUnits_chartAlgebra_iff F (isPoint_of_mem F.normal_variety hV hR) Cd hCd T hjT I hjI hρB hnuS hnuτ hrad⟩

end

theorem strata_of_normalizedBlowup_of_stratum (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.WeakFactorization.BarycentricBlowups.CreatedStrataBlowup k := by
  intro K _ _ X π₀ V η hG hsnc hηV hη h2 ρ hρ R hR hRη hd hρs
  have F := birational_algebra_facts k
  classical
  have hV := hG.2.2.1
  have hπ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V (_root_.Desingularization.LogRegularModels.pullback X π₀) := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isIdeal_pull F.coherent_ideals hG
  obtain ⟨Cd, hCd⟩ := hsnc R hR
  obtain ⟨T, hTc, hcl, hT⟩ := closureIdeal_at F hG hηV hη hR hRη Cd hCd
  obtain ⟨ρV, -, hRρ, -, -, ξ', hξ'V, hcomps, hξ', hco, hinjc, -, j, hjT, hj⟩ :=
    stratum_blowup_chart_data F hG hsnc hηV hη h2 hR hRη hρ hd Cd hCd T hTc hT
  set C₀ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ρV with hC₀def
  have hmeet : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ ∩ V = C₀ := by
    rw [hcomps]
    ext ζ
    constructor
    · rintro ⟨h | h, hV'⟩
      · exact absurd (h ▸ hV') hξ'V
      · exact h
    · intro h
      exact ⟨Set.mem_insert_of_mem _ h, h.1⟩
  obtain ⟨hρB, hjI, hQ⟩ := components_of_stratum_blowup_at F hG hsnc hηV hη h2 hR Cd hCd T hcl hρ hd hρs hcomps hξ' hco hinjc hjT hj
  have hNR := nonUnits_le_span_of_chart F (isPoint_of_mem F.normal_variety hV hR) Cd hCd T hjT _ hjI hd hQ
  have hA : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η ∪ C₀ ⊆ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R := by
    rintro ζ (h | h)
    · exact ⟨h.1, hRη.trans h.2.1, h.2.2⟩
    · exact ⟨h.1, hRρ.trans h.2.1, h.2.2⟩
  have hS : ∀ i ∈ ((T ∪ orderOneIndices (_root_.Desingularization.LogRegularModels.pullback X π₀) C₀ Cd.e : Finset (Fin Cd.r)) : Set (Fin Cd.r)),
      ∃ ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η ∪ C₀, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ (Cd.e i : K) := by
    intro i hi
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hi) with hiT | hiI
    · obtain ⟨ξ, hξ, hu⟩ := exists_component_nonunit_coord F hG hηV hR hRη Cd hCd T hTc hT i hiT
      exact ⟨ξ, Or.inl hξ, hu⟩
    · obtain ⟨ζ, hζ, hord⟩ := mem_orderOneIndices.1 hiI
      refine ⟨ζ, Or.inr hζ, fun hu => ?_⟩
      have hp : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ζ := isPoint_of_mem F.normal_variety hV hζ.1
      have hmζ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.mem_mono_of_le F.coherent_ideals hG hR hζ.1 (hRρ.trans hζ.2.1) (coordinate_mem_monomials F hV hπ hR Cd hCd i)
      have h1 := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.one_mem_mono F.coherent_ideals hG hζ.1
      have := (((F.local_toric_structure.ordF K _ ζ hp hζ.2.2).1 _ hmζ 1 h1).2.2.2).2 hu
      rw [hord] at this
      exact absurd this (by decide)
  obtain ⟨hRs, hRc⟩ := isStratum_and_components_eq_of_face F hG hR Cd hCd _ hA _ hS hNR
  refine ⟨hRs, by rw [hRc, hmeet], ?_⟩
  intro ρ' hρ' hd' hρ's hc'
  have hC' : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ' = insert ξ' C₀ := by rw [hc', hcomps]
  obtain ⟨hρB', -, hQ'⟩ := components_of_stratum_blowup_at F hG hsnc hηV hη h2 hR Cd hCd T hcl hρ' hd' hρ's hC' hξ' hco hinjc hjT hj
  exact (eq_of_nonUnits_chartAlgebra_iff F Cd.e T j _ _ hρB hρB' hQ hQ').symm

end Desingularization.WeakFactorization.StratumCharts
