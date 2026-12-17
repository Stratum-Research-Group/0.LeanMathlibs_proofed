import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.StratumIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.FunctionFieldFormExistence
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def stratumSpanGenerators (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Set K :=
  (fun y : L.comapSubalgebra R => L.incl (y : L.formField)) '' (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R : Set (L.comapSubalgebra R)) ∪
    {z | ∃ c : g.Eb, g.vE c < 1 ∧ z = algebraMap g.Eb K c}

noncomputable def stratumSpan (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Submodule R K := Submodule.span R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpanGenerators L R)

theorem formUniformizer_mem_nonUnits (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) :
    L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := by
  refine ⟨?_, ?_⟩
  · show L.incl L.formUniformizer ∈ R
    rw [Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_formUniformizer_eq_algebraMap_carrier_uniformizer]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ L.lt.le
  · rintro ⟨-, -, hinv⟩
    have hinv' : (algebraMap g.Eb K L.ϖ)⁻¹ ∈ R := by
      have h : L.incl (L.formUniformizer)⁻¹ ∈ R := hinv
      rwa [map_inv₀, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_formUniformizer_eq_algebraMap_carrier_uniformizer] at h
    obtain ⟨N, e, he, hN⟩ := L.exists_uniformizer_pow_eq_mul
    apply hv.2
    refine ⟨hv.1, (map_ne_zero _).2 g.π_ne, ?_⟩
    have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
    have h2 : algebraMap g.Eb K L.ϖ ^ N = algebraMap g.Eb K g.π * algebraMap g.Eb K e := by
      rw [← map_pow, hN, map_mul]
    have he0 : algebraMap g.Eb K e ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h2
      exact pow_ne_zero N hϖ h2
    have h1 : (algebraMap g.Eb K g.π)⁻¹ = algebraMap g.Eb K e * ((algebraMap g.Eb K L.ϖ)⁻¹) ^ N := by
      rw [inv_pow, h2]
      have hπ0 : algebraMap g.Eb K g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
      field_simp
    rw [h1]
    exact R.mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R e he) (R.pow_mem hinv' N)

theorem formUniformizer_mem_levelStratumIdeal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) :
    (⟨L.formUniformizer, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_nonUnits L hv).1⟩ : L.comapSubalgebra R) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R := by
  refine Ideal.subset_span ⟨⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_nonUnits L hv).1, L.formUniformizer_ne_zero, ?_⟩, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_nonUnits L hv).2⟩
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine ⟨?_, 1, ?_⟩
  · rw [Subalgebra.smul_def]
    exact (L.comapSubalgebra R).mul_mem a.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_nonUnits L hv).1
  · rw [pow_one]
    exact Submodule.smul_mem _ a (Submodule.subset_span rfl)

theorem coe_mem_nonUnits_of_mem_levelStratumIdeal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hP : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) {x : L.comapSubalgebra R}
    (hx : x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R) : (x : L.formField) ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := by
  refine ⟨x.2, fun hu => hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
  have h1 : (⟨(x : L.formField)⁻¹, hu.2.2⟩ : L.comapSubalgebra R) * x = 1 := by
    apply Subtype.ext
    push_cast
    exact inv_mul_cancel₀ hu.2.1
  rw [← h1]
  exact Ideal.mul_mem_left _ _ hx

theorem stratumSpanGenerators_subset_nonunitsIn (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpanGenerators L R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  rintro z (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩)
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_nonunitsIn_of_mem_nonUnits L R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_mem_nonUnits_of_mem_levelStratumIdeal L hP hx)
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonunitsIn_of_valuation_lt_one R hv hc

theorem stratumSpan_subset_nonunitsIn (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelStratumIdealPrime L R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R : Set K) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨M, hM⟩ := hI
  rw [← hM]
  exact Submodule.span_le.2 (hM ▸ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpanGenerators_subset_nonunitsIn L hv hP)

theorem stratumSpanGenerators_subset (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpanGenerators L R ⊆ R := by
  rintro z (⟨x, -, rfl⟩ | ⟨c, hc, rfl⟩)
  · exact x.2
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R c hc.le

theorem stratumSpan_subset (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R : Set K) ⊆ R := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpanGenerators_subset L R hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact R.mul_mem a.2 hx

theorem embedding_mem_stratumIdeal_of_mem_levelStratumIdeal (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {x : L.comapSubalgebra R} (hx : x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelStratumIdeal L R) :
    (⟨L.incl x, x.2⟩ : R) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumIdeal R := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact Ideal.subset_span ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_monomials_iff L R y).2 hy.1, fun hu => hy.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_isUnitIn_embedding L R hu)⟩
  | zero =>
    have h : (⟨L.incl ((0 : L.comapSubalgebra R) : L.formField), (0 : L.comapSubalgebra R).2⟩ : R) = 0 := by ext; simp
    rw [h]
    exact Ideal.zero_mem _
  | add a b _ _ ha hb =>
    have h : (⟨L.incl ((a + b : L.comapSubalgebra R) : L.formField), (a + b).2⟩ : R) = ⟨L.incl a, a.2⟩ + ⟨L.incl b, b.2⟩ := by
      ext; simp
    rw [h]
    exact Ideal.add_mem _ ha hb
  | smul a b _ hb =>
    have h : (⟨L.incl ((a • b : L.comapSubalgebra R) : L.formField), (a • b).2⟩ : R) = ⟨L.incl a, a.2⟩ * ⟨L.incl b, b.2⟩ := by
      ext; simp
    rw [h]
    exact Ideal.mul_mem_left _ _ hb

theorem mem_stratumIdeal_of_mem_stratumSpan (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) {z : K} (hz : z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R)
    (hzR : z ∈ R) : (⟨z, hzR⟩ : R) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumIdeal R := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨y, hy, rfl⟩ | ⟨c, hc, rfl⟩
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_stratumIdeal_of_mem_levelStratumIdeal L R hy
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_stratumIdeal_of_valuation_lt_one R hv hc
  | zero =>
    have h : (⟨(0 : K), hzR⟩ : R) = 0 := rfl
    rw [h]
    exact Ideal.zero_mem _
  | add x y hx' hy' hx hy =>
    have h : (⟨x + y, hzR⟩ : R) = ⟨x, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan_subset L R hx'⟩ + ⟨y, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan_subset L R hy'⟩ := rfl
    rw [h]
    exact Ideal.add_mem _ (hx _) (hy _)
  | smul a x hx' hx =>
    have h : (⟨a • x, hzR⟩ : R) = a * ⟨x, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan_subset L R hx'⟩ := by
      ext; simp [Subalgebra.smul_def]
    rw [h]
    exact Ideal.mul_mem_left _ _ (hx _)

theorem mem_stratumIdeal_iff_mem_stratumSpan (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hOM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialMemStratumSpan L R) (b : R) :
    b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumIdeal R ↔ (b : K) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R := by
  constructor
  · intro hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact hOM x hx.1 hx.2
    | zero => exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R).zero_mem
    | add x y _ _ hx hy => exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R).add_mem hx hy
    | smul a x _ hx =>
      have h : ((a • x : R) : K) = a • (x : K) := by simp [Subalgebra.smul_def]
      rw [h]
      exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumSpan L R).smul_mem a hx
  · intro hb
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_stratumIdeal_of_mem_stratumSpan L R hv hb b.2

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
