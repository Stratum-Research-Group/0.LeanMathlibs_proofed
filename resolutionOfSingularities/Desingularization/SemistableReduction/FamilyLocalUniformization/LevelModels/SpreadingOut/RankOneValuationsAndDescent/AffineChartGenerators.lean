import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleDescentFormField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartDefinedOverAdjoin
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.SpreadingOut
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift

theorem exists_finset_subset_mem_adjoin_union {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (U V : Set A) (x : A) (hx : x ∈ Algebra.adjoin R (U ∪ V)) :
    ∃ F : Finset A, (F : Set A) ⊆ U ∧ x ∈ Algebra.adjoin R ((F : Set A) ∪ V) := by
  classical
  have mono : ∀ {F G : Finset A}, F ⊆ G → Algebra.adjoin R ((F : Set A) ∪ V) ≤ Algebra.adjoin R ((G : Set A) ∪ V) :=
    fun h => Algebra.adjoin_mono (Set.union_subset_union_left _ (Finset.coe_subset.mpr h))
  refine Algebra.adjoin_induction (p := fun x _ => ∃ F : Finset A, (F : Set A) ⊆ U ∧ x ∈ Algebra.adjoin R ((F : Set A) ∪ V))
    ?_ ?_ ?_ ?_ hx
  · rintro x (hx | hx)
    · exact ⟨{x}, by simpa using hx, Algebra.subset_adjoin (Or.inl (by simp))⟩
    · exact ⟨∅, by simp, Algebra.subset_adjoin (Or.inr hx)⟩
  · intro r
    exact ⟨∅, by simp, Subalgebra.algebraMap_mem _ r⟩
  · rintro x y _ _ ⟨F, hF, hx⟩ ⟨G, hG, hy⟩
    exact ⟨F ∪ G, by rw [Finset.coe_union]; exact Set.union_subset hF hG,
      add_mem (mono Finset.subset_union_left hx) (mono Finset.subset_union_right hy)⟩
  · rintro x y _ _ ⟨F, hF, hx⟩ ⟨G, hG, hy⟩
    exact ⟨F ∪ G, by rw [Finset.coe_union]; exact Set.union_subset hF hG,
      mul_mem (mono Finset.subset_union_left hx) (mono Finset.subset_union_right hy)⟩

variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_affineChart_isLocalizationAtUnits_adjoin_generatorSet (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (spr : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) (A₀ : Subalgebra g.vE.integer K)
    (s₀ : Finset K) (hs₀ : Algebra.adjoin g.vE.integer (s₀ : Set K) = A₀) (hs₀L : ∀ x ∈ s₀, ∃ y, L.incl y = x)
    (B₀ : Subalgebra kk L.formField) (hB₀c : Desingularization.LogRegularModels.IsAffineChart B₀) (hB₀s : Desingularization.LogRegularModels.spec B₀ ⊆ spr.𝒳) (hB₀m : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A₀) B₀)
    (Fs : Finset L.formField) (hFs : ∀ x ∈ Fs, x ∈ L.comapSubalgebra A₀) :
    ∃ B₁ : Subalgebra kk L.formField, Desingularization.LogRegularModels.IsAffineChart B₁ ∧ Desingularization.LogRegularModels.spec B₁ ⊆ spr.𝒳 ∧ Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A₀) B₁ ∧ (∀ x ∈ Fs, x ∈ B₁) ∧
      (∀ r ∈ B₁, r ∈ Algebra.adjoin kk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.generatorSet L B₁ s₀)) ∧
      (∀ u ∈ B₁, u ≠ 0 → u ∈ L.subfieldIntegers → u⁻¹ ∈ L.subfieldIntegers → ∃ c : kk, c ≠ 0 ∧ ∃ y ∈ B₁, u = algebraMap kk L.formField c + L.formUniformizer * y) ∧
      L.formUniformizer ∈ B₁ := by
  classical
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  let ss : Finset L.formField := s₀.preimage L.incl L.incl.injective.injOn
  have hss : L.incl '' (ss : Set L.formField) = (s₀ : Set K) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Finset.mem_preimage.1 (Finset.mem_coe.1 hy)
    · intro hx
      obtain ⟨y, rfl⟩ := hs₀L x hx
      exact ⟨y, Finset.mem_coe.2 (Finset.mem_preimage.2 hx), rfl⟩
  have hAs : L.comapSubalgebra A₀ = Algebra.adjoin kk (L.subfieldIntegers ∪ (ss : Set L.formField)) := by
    have := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L ss).2
    rwa [hss, hs₀] at this
  obtain ⟨t₀, ht₀⟩ := hB₀c.1
  have hΓ : ∀ b : L.formField, b ∈ t₀ → ∃ F : Finset L.formField, (F : Set L.formField) ⊆ L.subfieldIntegers ∧ b ∈ Algebra.adjoin kk ((F : Set L.formField) ∪ (ss : Set L.formField)) := by
    intro b hb
    apply Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.exists_finset_subset_mem_adjoin_union
    rw [← hAs]
    exact hB₀m.le (ht₀ ▸ Algebra.subset_adjoin hb)
  choose! Γ hΓO hΓb using hΓ
  have hpO : L.formUniformizer ∈ L.subfieldIntegers := ⟨L.ϖ, L.mem, L.lt.le, L.embedding_formUniformizer_eq_uniformizer⟩
  obtain ⟨u, hu, hu0, hu1, hui, hden⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.exists_unit_mul_mem_of_isLocalizationAtUnits hB₀m (Fs ∪ t₀.biUnion Γ ∪ {L.formUniformizer}) (by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact hFs x hx
      · obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.1 hx
        exact Desingularization.SemistableReduction.LevelSubrings.subfieldIntegers_subset_comapSubalgebra L A₀ (hΓO b hb hxb)
    · rw [Finset.mem_singleton.1 hx]; exact Desingularization.SemistableReduction.LevelSubrings.subfieldIntegers_subset_comapSubalgebra L A₀ hpO)
  have hac := hB.away_chart hB₀c hu hu0
  have huiB : u⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away B₀ u := Algebra.subset_adjoin (Or.inr rfl)
  have hin : ∀ x ∈ Fs ∪ t₀.biUnion Γ ∪ {L.formUniformizer}, x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away B₀ u := by
    intro x hx
    have : x = u⁻¹ * (u * x) := by rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    rw [this]; exact mul_mem huiB (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_away _ _ (hden x hx))
  have hsp : Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away B₀ u) ⊆ spr.𝒳 := by
    intro R hR
    rw [hac.2] at hR
    exact hB₀s hR.1
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away B₀ u, hac.1, hsp, hB₀m.away hui,
    fun x hx => hin x (Finset.mem_union_left _ (Finset.mem_union_left _ hx)), ?_, ?_,
    hin _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))⟩
  · intro r hr
    have hle : Desingularization.SemistableReduction.BirationalAlgebra.away B₀ u ≤ Algebra.adjoin kk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.generatorSet L (Desingularization.SemistableReduction.BirationalAlgebra.away B₀ u) s₀) := by
      refine Algebra.adjoin_le ?_
      rintro x (hx | hx)
      · have hx' : x ∈ Algebra.adjoin kk (t₀ : Set L.formField) := by rw [ht₀]; exact hx
        refine (Algebra.adjoin_le ?_ : Algebra.adjoin kk (t₀ : Set L.formField) ≤ _) hx'
        intro b hb
        refine Algebra.adjoin_mono ?_ (hΓb b hb)
        rintro y (hy | hy)
        · exact Or.inl ⟨hΓO b hb hy, hin y (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, hb, hy⟩)))⟩
        · exact Or.inr (Finset.mem_preimage.1 (Finset.mem_coe.1 hy))
      · rw [Set.mem_singleton_iff.1 hx]
        exact Algebra.subset_adjoin (Or.inl ⟨hui, huiB⟩)
    exact hle hr
  · intro w hw hw0 hw1 hwi
    obtain ⟨c, y, hy, hwy⟩ := L.exists_eq_algebraMap_add_formUniformizer_mul hw1
    refine ⟨c, L.residue_ne_zero_of_inv_mem hw0 hwi hy hwy, y, ?_, hwy⟩
    rw [hB.mem_local]
    intro R hR
    by_cases hU : Desingularization.LogRegularModels.IsUnitIn R L.formUniformizer
    · have : y = (w - algebraMap kk L.formField c) * L.formUniformizer⁻¹ := by
        rw [hwy, add_sub_cancel_left, mul_comm L.formUniformizer, mul_assoc, mul_inv_cancel₀ hU.2.1, mul_one]
      rw [this]
      exact mul_mem (sub_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR hw) (R.algebraMap_mem c)) hU.2.2
    · obtain ⟨R₀, -, -, rfl⟩ := spr.vert R (hsp hR) ⟨spr.pin R (hsp hR), hU⟩
      exact Desingularization.SemistableReduction.LevelSubrings.subfieldIntegers_subset_comapSubalgebra L R₀ hy

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift
