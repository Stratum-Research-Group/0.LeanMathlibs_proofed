import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadData
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FGSubalgebraLocalizing
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HorizontalLocalization
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FaithfullyFlatOverForm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FreeBasisExtension
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearDisjointSymm
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {As A' : Subalgebra kk L.formField}

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits.le (h : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L As A') : A' ≤ As := fun a ha =>
  (h a).2 ⟨a, ha, 1, one_mem _, L.one_mem_subfieldIntegers, by rw [inv_one]; exact L.one_mem_subfieldIntegers, by rw [div_one]⟩

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits.inv_mem (h : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L As A') {u : L.formField} (hu : u ∈ A') (hu1 : u ∈ L.subfieldIntegers) (hui : u⁻¹ ∈ L.subfieldIntegers) : u⁻¹ ∈ As :=
  (h _).2 ⟨1, one_mem _, u, hu, hu1, hui, by rw [one_div]⟩

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits.notMem_of_inv_mem (h : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L As A') {q : Ideal As} (hq : q.IsPrime) {u : L.formField} (hu : u ∈ A') (hu0 : u ≠ 0) (hu1 : u ∈ L.subfieldIntegers)
    (hui : u⁻¹ ∈ L.subfieldIntegers) : (⟨u, h.le hu⟩ : As) ∉ q := by
  intro hm
  apply hq.ne_top
  rw [Ideal.eq_top_iff_one]
  have := q.mul_mem_left (⟨u⁻¹, h.inv_mem hu hu1 hui⟩ : As) hm
  convert this using 1
  exact Subtype.ext (by simp [hu0])

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits.localizationAt_eq (h : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L As A') {q : Ideal As} (hq : q.IsPrime) :
    Desingularization.LogRegularModels.localizationAt As q = Desingularization.LogRegularModels.localizationAt A' (q.comap (Subalgebra.inclusion h.le)) := by
  have hq' : (q.comap (Subalgebra.inclusion h.le)).IsPrime := Ideal.comap_isPrime _ _
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · obtain ⟨a, ha, u, hu, hu1, hui, rfl⟩ := (h x).1 hx
      by_cases hu0 : u = 0
      · rw [hu0, div_zero]; exact zero_mem _
      rw [div_eq_mul_inv]
      exact mul_mem (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem _ ha) (Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem (b := (⟨u, hu⟩ : A')) (h.notMem_of_inv_mem hq hu hu0 hu1 hui))
    · obtain ⟨a, ha, u, hu, hu1, hui, hbe⟩ := (h b).1 b.2
      have hb0 : (b : L.formField) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact q.zero_mem)
      have hu0 : u ≠ 0 := fun h0 => hb0 (by rw [hbe, h0, div_zero])
      have hab : a = b * u := by rw [hbe]; field_simp
      have hanq : (⟨a, ha⟩ : A') ∉ q.comap (Subalgebra.inclusion h.le) := by
        intro hm
        have hm' : (⟨a, h.le ha⟩ : As) ∈ q := hm
        have : (⟨a, h.le ha⟩ : As) = b * ⟨u, h.le hu⟩ := Subtype.ext hab
        rw [this] at hm'
        exact (hq.mem_or_mem hm').elim hb (h.notMem_of_inv_mem hq hu hu0 hu1 hui)
      have : (b : L.formField)⁻¹ = u * a⁻¹ := by rw [hbe, inv_div, div_eq_mul_inv]
      show (b : L.formField)⁻¹ ∈ _
      rw [this]
      exact mul_mem (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem _ hu) (Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem (b := (⟨a, ha⟩ : A')) hanq)
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem _ (h.le hx)
    · exact Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem (b := Subalgebra.inclusion h.le b) hb

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits.localizationAt_mem_spec (h : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L As A') {q : Ideal As} (hq : q.IsPrime) : Desingularization.LogRegularModels.localizationAt As q ∈ Desingularization.LogRegularModels.spec A' :=
  ⟨_, Ideal.comap_isPrime _ _, h.localizationAt_eq hq⟩

theorem le_of_mem_spec_subfield {F : Type u} [Field F] [Algebra kk F] {A S : Subalgebra kk F} (hS : S ∈ Desingularization.LogRegularModels.spec A) : A ≤ S := by
  obtain ⟨p, _, rfl⟩ := hS
  exact fun x hx => Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem _ hx

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits.mem_spec_of_subfieldIntegers_subset (h : Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L As A') {S : Subalgebra kk L.formField} (hS : S ∈ Desingularization.LogRegularModels.spec A') (hO : L.subfieldIntegers ⊆ (S : Set L.formField)) :
    S ∈ Desingularization.LogRegularModels.spec As := by
  refine (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk).mid hS h.le ?_
  intro x hx
  obtain ⟨a, ha, u, _, _, hui, rfl⟩ := (h x).1 hx
  rw [div_eq_mul_inv]
  exact mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hS ha) (hO hui)

theorem exists_isPrime_comap_eq (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {A : Subalgebra g.vE.integer K} (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) {q : Ideal (L.comapSubalgebra A)} (hq : q.IsPrime) :
    ∃ p : Ideal A, p.IsPrime ∧ p.comap (L.comapSubalgebraHom A) = q := by
  set I' : Set L.formField := Subtype.val '' (q : Set (L.comapSubalgebra A)) with hI'
  have hspan : Desingularization.LogRegularModels.spanIn (L.comapSubalgebra A) I' = I' := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx' : x ∈ Submodule.span (L.comapSubalgebra A) I' := hx
      clear hx
      induction hx' using Submodule.span_induction with
      | mem x hx => exact hx
      | zero => exact ⟨0, q.zero_mem, rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact ⟨a + b, q.add_mem ha hb, rfl⟩
      | smul r x _ hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨r * a, q.mul_mem_left r ha, rfl⟩
    · exact fun x hx => Submodule.subset_span hx
  have hff := Desingularization.SemistableReduction.LevelSubrings.faithfullyFlatOverForm_of_linearDisjointSymm Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm kk g K L A (Or.inl hch) I' hspan
  have hmap : ∀ x : A, x ∈ q.map (L.comapSubalgebraHom A) → (x : K) ∈ L.spanImage A I' := by
    intro x hx
    have hx' : x ∈ Submodule.span A ((L.comapSubalgebraHom A) '' (q : Set (L.comapSubalgebra A))) := hx
    clear hx
    show (x : K) ∈ Submodule.span A (L.incl '' I')
    induction hx' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact Submodule.subset_span ⟨a, ⟨a, ha, rfl⟩, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx => exact Submodule.smul_mem _ r hx
  have hdisj : Disjoint (q.map (L.comapSubalgebraHom A) : Set A) ((q.primeCompl.map (L.comapSubalgebraHom A) : Submonoid A) : Set A) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨b, hb, rfl⟩
    have h1 : (b : L.formField) ∈ L.comapSet (L.spanImage A I') := hmap _ hx
    rw [hff] at h1
    obtain ⟨b', hb', hbb⟩ := h1
    exact hb (by rw [← Subtype.ext hbb]; exact hb')
  obtain ⟨p, hp, hle, hpd⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
  refine ⟨p, hp, le_antisymm ?_ ?_⟩
  · intro b hb
    by_contra hbq
    exact Set.disjoint_left.1 hpd hb ⟨b, hbq, rfl⟩
  · exact fun b hb => hle (Ideal.mem_map_of_mem _ hb)

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
