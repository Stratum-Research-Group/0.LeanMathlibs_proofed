import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NonunitsInclusion
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def stratumDescentGenerators (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Set K :=
  (fun y : L.restrictSubalgebra R => L.incl (y : L.FormField)) '' (levelStratumIdeal L R : Set (L.restrictSubalgebra R)) ∪
    {z | ∃ c : g.Eb, g.vE c < 1 ∧ z = algebraMap g.Eb K c}

noncomputable def stratumDescentSubmodule (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : Submodule R K := Submodule.span R (stratumDescentGenerators L R)

theorem uniformizerForm_mem_nonunitsIn (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : IsVertical g R) :
    L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) := by
  refine ⟨?_, ?_⟩
  · show L.incl L.uniformizerForm ∈ R
    rw [FunctionFieldForm.inclusion_uniformizerForm_eq_algebraMap]; exact algebraMap_mem_subalgebra_of_valuation_le_one g R _ L.lt.le
  · rintro ⟨-, -, hinv⟩
    have hinv' : (algebraMap g.Eb K L.ϖ)⁻¹ ∈ R := by
      have : L.incl (L.uniformizerForm)⁻¹ ∈ R := hinv
      rwa [map_inv₀, FunctionFieldForm.inclusion_uniformizerForm_eq_algebraMap] at this
    obtain ⟨N, e, he, hN⟩ := L.exists_uniformizer_pow_eq_ground_uniformizer_mul
    apply hv.2
    refine ⟨hv.1, (map_ne_zero _).2 g.π_ne, ?_⟩
    have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
    have h2 : algebraMap g.Eb K L.ϖ ^ N = algebraMap g.Eb K g.π * algebraMap g.Eb K e := by
      rw [← map_pow, hN, map_mul]
    have he0 : algebraMap g.Eb K e ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h2; exact pow_ne_zero N hϖ h2
    have h1 : (algebraMap g.Eb K g.π)⁻¹ = algebraMap g.Eb K e * ((algebraMap g.Eb K L.ϖ)⁻¹) ^ N := by
      rw [inv_pow, h2]
      have hπ0 : algebraMap g.Eb K g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
      field_simp
    rw [h1]
    exact R.mul_mem (algebraMap_mem_subalgebra_of_valuation_le_one g R e he) (R.pow_mem hinv' N)

theorem uniformizerForm_mem_levelStratumIdeal (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : IsVertical g R) :
    (⟨L.uniformizerForm, (uniformizerForm_mem_nonunitsIn L hv).1⟩ : L.restrictSubalgebra R) ∈ levelStratumIdeal L R := by
  refine Ideal.subset_span ⟨⟨(uniformizerForm_mem_nonunitsIn L hv).1, L.uniformizerForm_ne_zero, ?_⟩, (uniformizerForm_mem_nonunitsIn L hv).2⟩
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine ⟨?_, 1, ?_⟩
  · rw [Subalgebra.smul_def]; exact (L.restrictSubalgebra R).mul_mem a.2 (uniformizerForm_mem_nonunitsIn L hv).1
  · rw [pow_one]; exact Submodule.smul_mem _ a (Submodule.subset_span rfl)

theorem mem_nonunitsIn_of_mem_levelStratumIdeal (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hP : LevelStratumIdealIsPrime L R) {x : L.restrictSubalgebra R}
    (hx : x ∈ levelStratumIdeal L R) : (x : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) := by
  refine ⟨x.2, fun hu => hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
  have h1 : (⟨(x : L.FormField)⁻¹, hu.2.2⟩ : L.restrictSubalgebra R) * x = 1 := by
    apply Subtype.ext; push_cast; exact inv_mul_cancel₀ hu.2.1
  rw [← h1]; exact Ideal.mul_mem_left _ _ hx

theorem stratumDescentGenerators_subset_nonunitsIn (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : IsVertical g R) (hP : LevelStratumIdealIsPrime L R) :
    stratumDescentGenerators L R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  rintro z (⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩)
  · exact inclusion_mem_nonunitsIn_of_mem_restrictSubalgebra L R (mem_nonunitsIn_of_mem_levelStratumIdeal L hP hx)
  · exact algebraMap_mem_nonunitsIn_of_isVertical_of_valuation_lt_one R hv hc

theorem stratumDescentSubmodule_subset_nonunitsIn (L : FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hv : IsVertical g R) (hP : LevelStratumIdealIsPrime L R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : (stratumDescentSubmodule L R : Set K) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨M, hM⟩ := hI
  rw [← hM]
  exact Submodule.span_le.2 (hM ▸ stratumDescentGenerators_subset_nonunitsIn L hv hP)

theorem stratumDescentGenerators_subset (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : stratumDescentGenerators L R ⊆ R := by
  rintro z (⟨x, -, rfl⟩ | ⟨c, hc, rfl⟩)
  · exact x.2
  · exact algebraMap_mem_subalgebra_of_valuation_le_one g R c hc.le

theorem stratumDescentSubmodule_subset (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) : (stratumDescentSubmodule L R : Set K) ⊆ R := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact stratumDescentGenerators_subset L R hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

theorem inclusion_mem_stratumIdeal_of_mem_levelStratumIdeal (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {x : L.restrictSubalgebra R} (hx : x ∈ levelStratumIdeal L R) :
    (⟨L.incl x, x.2⟩ : R) ∈ stratumIdeal R := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact Ideal.subset_span ⟨(inclusion_mem_monomials_iff L R y).2 hy.1, fun hu => hy.2 (isUnitIn_restrictSubalgebra_of_isUnitIn_inclusion L R hu)⟩
  | zero =>
    have : (⟨L.incl ((0 : L.restrictSubalgebra R) : L.FormField), (0 : L.restrictSubalgebra R).2⟩ : R) = 0 := by ext; simp
    rw [this]; exact Ideal.zero_mem _
  | add a b _ _ ha hb =>
    have : (⟨L.incl ((a + b : L.restrictSubalgebra R) : L.FormField), (a + b).2⟩ : R) = ⟨L.incl a, a.2⟩ + ⟨L.incl b, b.2⟩ := by ext; simp
    rw [this]; exact Ideal.add_mem _ ha hb
  | smul a b _ hb =>
    have : (⟨L.incl ((a • b : L.restrictSubalgebra R) : L.FormField), (a • b).2⟩ : R) = ⟨L.incl a, a.2⟩ * ⟨L.incl b, b.2⟩ := by ext; simp
    rw [this]; exact Ideal.mul_mem_left _ _ hb

theorem mem_stratumIdeal_of_mem_stratumDescentSubmodule (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hv : IsVertical g R) {z : K} (hz : z ∈ stratumDescentSubmodule L R)
    (hzR : z ∈ R) : (⟨z, hzR⟩ : R) ∈ stratumIdeal R := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨y, hy, rfl⟩ | ⟨c, hc, rfl⟩
    · exact inclusion_mem_stratumIdeal_of_mem_levelStratumIdeal L R hy
    · exact algebraMap_mem_stratumIdeal_of_valuation_lt_one R hv hc
  | zero =>
    have : (⟨(0 : K), hzR⟩ : R) = 0 := rfl
    rw [this]; exact Ideal.zero_mem _
  | add x y hx' hy' hx hy =>
    have : (⟨x + y, hzR⟩ : R) = ⟨x, stratumDescentSubmodule_subset L R hx'⟩ + ⟨y, stratumDescentSubmodule_subset L R hy'⟩ := rfl
    rw [this]; exact Ideal.add_mem _ (hx _) (hy _)
  | smul a x hx' hx =>
    have : (⟨a • x, hzR⟩ : R) = a * ⟨x, stratumDescentSubmodule_subset L R hx'⟩ := by ext; simp [Subalgebra.smul_def]
    rw [this]; exact Ideal.mul_mem_left _ _ (hx _)

theorem mem_stratumIdeal_iff_mem_stratumDescentSubmodule (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hv : IsVertical g R) (hOM : NonUnitMonomialMemSpan L R) (b : R) :
    b ∈ stratumIdeal R ↔ (b : K) ∈ stratumDescentSubmodule L R := by
  constructor
  · intro hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact hOM x hx.1 hx.2
    | zero => exact (stratumDescentSubmodule L R).zero_mem
    | add x y _ _ hx hy => exact (stratumDescentSubmodule L R).add_mem hx hy
    | smul a x _ hx =>
      have : ((a • x : R) : K) = a • (x : K) := by simp [Subalgebra.smul_def]
      rw [this]; exact (stratumDescentSubmodule L R).smul_mem a hx
  · intro hb; exact mem_stratumIdeal_of_mem_stratumDescentSubmodule L R hv hb b.2

end
end Desingularization.SemistableReduction.LevelIdeals
