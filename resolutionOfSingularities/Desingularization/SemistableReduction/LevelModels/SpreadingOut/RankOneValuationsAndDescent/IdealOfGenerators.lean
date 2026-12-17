import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealSheafPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RadicalsOfSpans
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ZeroLocusComplement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ExtendedIdealSupport
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UniformizerPowerMultiples
noncomputable section
namespace Desingularization.SemistableReduction.LevelSubrings.IdealOfGenerators
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mul_mem_span {R : Subalgebra vk.integer K} {X : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R X) : a * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R X :=
  (Submodule.span R X).smul_mem (⟨a, ha⟩ : R) hx

theorem isUnitIn_one (R : Subalgebra vk.integer K) : IsUnitIn R 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem isCoherentIdealSheaf_idealMul {W : ModelSpace vk K} {I J : IdealSheaf vk K} (hI : IsCoherentIdealSheaf W I) (hJ : IsCoherentIdealSheaf W J) : IsCoherentIdealSheaf W (idealMul I J) := by
  intro A hA hAW
  obtain ⟨S₁, f1, s1, ⟨x, hx, hx0⟩, e1⟩ := hI A hA hAW
  obtain ⟨S₂, f2, s2, ⟨y, hy, hy0⟩, e2⟩ := hJ A hA hAW
  exact ⟨S₁ * S₂, f1.mul f2, mul_subset_of_subset s1 s2, ⟨x * y, Set.mul_mem_mul hx hy, mul_ne_zero hx0 hy0⟩,
    fun R hR => idealMul_eq_span_mul (e1 R hR) (e2 R hR)⟩

theorem isHomogeneousIdeal_idealMul {j} {G : TorusGrading vk K j} {W : ModelSpace vk K} {I J : IdealSheaf vk K} (hI : G.IsHomogeneousIdeal W I) (hJ : G.IsHomogeneousIdeal W J) :
    G.IsHomogeneousIdeal W (idealMul I J) := by
  intro A hA hGA hAW
  obtain ⟨S₁, s1, h1, e1⟩ := hI A hA hGA hAW
  obtain ⟨S₂, s2, h2, e2⟩ := hJ A hA hGA hAW
  exact ⟨S₁ * S₂, mul_subset_of_subset s1 s2, isHomogeneous_of_mem_mul G h1 h2, fun R hR => idealMul_eq_span_mul (e1 R hR) (e2 R hR)⟩

theorem mem_of_le_of_isOpenSubspace (hV : VarietyProperties vk) {V W : ModelSpace vk K} (hW : IsSeparatedVariety W) (hVW : IsOpenSubspace V W) {R R' : Subalgebra vk.integer K}
    (hR : R ∈ V) (hR' : R' ∈ W) (hle : R ≤ R') : R' ∈ V := by
  obtain ⟨A, -, hRA, hAV⟩ := hVW.2 R hR
  exact hAV (hV.chart_mem hW (hAV.trans hVW.1) hR' ((le_of_mem_spec hRA).trans hle))

theorem radical_eq_setOf_nonunitsIn_of_one_mem_iff (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) {V W : ModelSpace vk K} (hW : IsSeparatedVariety W)
    {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) (hu : ∀ R ∈ W, (1 : K) ∈ J R ↔ R ∈ V) {R : Subalgebra vk.integer K} (hRW : R ∈ W) :
    radical R (J R) = {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ nonunitsIn R'} := by
  have hat := fun {R} (hR : R ∈ W) => IdealSheaves.exists_finite_span_eq_of_isCoherentIdealSheaf hB hG hV (IdealSheaves.isOpenSubspace_self hV hW) hJ hR
  apply Set.Subset.antisymm
  · rintro f ⟨hfR, n, hn⟩
    refine ⟨hfR, fun R' hR'W hRR' hR'V => ⟨hRR' hfR, fun hU => hR'V ((hu R' hR'W).1 ?_)⟩⟩
    rw [(hat hRW).2.1] at hn
    have h1 : f ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' (J R) := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ hn
    have h2 : (f⁻¹) ^ n * f ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' (J R) := mul_mem_span (pow_mem hU.2.2 n) h1
    rw [← mul_pow, inv_mul_cancel₀ hU.2.1, one_pow] at h2
    rw [IdealSheaves.apply_eq_span_of_le hB hG hV hW hJ hRW hR'W hRR']; exact h2
  · rintro f ⟨hfR, hf⟩
    refine ⟨hfR, ?_⟩
    have hTR : J R ⊆ R := (hat hRW).1
    have hrad : (⟨f, hfR⟩ : R) ∈ (spanIdeal R (J R)).radical := by
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro P ⟨hP1, hP⟩
      have hR'spec : localizationAt R P ∈ spec R := ⟨P, hP, rfl⟩
      obtain ⟨hR'W, hRR'⟩ := (hV.gen hW hRW).1 hR'spec
      by_contra hfP
      have hR'V : localizationAt R P ∈ V := by
        by_contra hnV
        exact (hf _ hR'W hRR' hnV).2 (isUnitIn_localizationAt hfP)
      have h1 := (hu _ hR'W).2 hR'V
      rw [IdealSheaves.apply_eq_span_of_le hB hG hV hW hJ hRW hR'W hRR'] at h1
      obtain ⟨A, -, hA1, -⟩ := hV.pt hW hR'W
      have hloc : IsLocalSubalgebra (localizationAt R P) := (hB.spec_iff.1 hA1).1
      have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (localizationAt R P) (J R) ⊆ nonunitsIn (localizationAt R P) := by
        rw [← hB.nonU_add hloc]
        exact span_subset_span_of_le_of_subset le_rfl fun h hh => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ ⟨hRR' (hTR hh), fun hhU =>
          not_mem_of_isUnitIn_localizationAt hP (c := ⟨h, hTR hh⟩) hhU (hP1 (Ideal.subset_span (show ((⟨h, hTR hh⟩ : R) : K) ∈ J R from hh)))⟩
      exact (hsub h1).2 (isUnitIn_one _)
    obtain ⟨n, hn⟩ := hrad
    exact ⟨n, by simpa using (coe_mem_span_iff_mem_spanIdeal hTR).2 hn⟩

def idealOfGenerators (T : Set K) : IdealSheaf vk K := fun R => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T

theorem isCoherentIdealSheaf_idealOfGenerators (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} {T : Set K} (hTf : T.Finite) (hTA : T ⊆ A) (h0 : ∃ f ∈ T, f ≠ 0) :
    IsCoherentIdealSheaf (spec A) (idealOfGenerators (vk := vk) T) := fun B _ hBA =>
  ⟨T, hTf, fun x hx => hB.mem_local.2 fun R hR => le_of_mem_spec (hBA hR) (hTA hx), h0, fun _ _ => rfl⟩

theorem isHomogeneousIdeal_idealOfGenerators (hB : SpecLocalizationProperties vk) {j} {G : TorusGrading vk K j} {A : Subalgebra vk.integer K} {T : Set K} (hTA : T ⊆ A)
    (hh : ∀ t ∈ T, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G t) : G.IsHomogeneousIdeal (spec A) (idealOfGenerators (vk := vk) T) := fun B _ _ hBA =>
  ⟨T, fun x hx => hB.mem_local.2 fun R hR => le_of_mem_spec (hBA hR) (hTA hx), hh, fun _ _ => rfl⟩

theorem one_mem_extendFrom_idealOfGenerators_iff (hB : SpecLocalizationProperties vk) {V : ModelSpace vk K} {A : Subalgebra vk.integer K} (hA : IsAffineChart A) {T : Set K}
    (hT : ∀ h ∈ T, h ∈ A ∧ spec (away A h) ⊆ V) (hcov : ∀ R' ∈ spec A, R' ∈ V → ∃ h ∈ T, IsUnitIn R' h)
    (R : Subalgebra vk.integer K) :
    (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (spec A) (idealOfGenerators (vk := vk) T) R ↔ ∀ R' ∈ spec A, R ≤ R' → R' ∈ V := by
  constructor
  · rintro ⟨-, h⟩ R' hR'A hle
    have h1 : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' T := h R' hR'A hle
    have hloc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR'A).1
    by_contra hR'V
    have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' T ⊆ nonunitsIn R' := by
      rw [← hB.nonU_add hloc]
      refine span_subset_span_of_le_of_subset le_rfl fun h hh => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ ⟨le_of_mem_spec hR'A (hT h hh).1, fun hhU => hR'V ((hT h hh).2 ?_)⟩
      rw [(hB.away_chart hA (hT h hh).1 hhU.2.1).2]; exact ⟨hR'A, hhU⟩
    exact (hsub h1).2 (isUnitIn_one _)
  · intro h
    refine ⟨one_mem _, fun R' hR'A hle => ?_⟩
    obtain ⟨t, ht, hU⟩ := hcov R' hR'A (h R' hR'A hle)
    have := mul_mem_span hU.2.2 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span R' T ht)
    rwa [inv_mul_cancel₀ hU.2.1] at this

theorem oneIdeal_eq_span_one (R : Subalgebra vk.integer K) : oneIdeal (vk := vk) R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {(1 : K)} := by
  ext x
  constructor
  · intro hx
    have := mul_mem_span (X := {(1 : K)}) hx (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span R _ rfl)
    rwa [mul_one] at this
  · intro hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    show a • (1 : K) ∈ R
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]; exact a.2

theorem one_mem_idealMul_iff (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {I₁ J : IdealSheaf vk K}
    (hI : IsCoherentIdealSheaf W I₁) (hJ : IsCoherentIdealSheaf W J) {R : Subalgebra vk.integer K} (hR : R ∈ W) :
    (1 : K) ∈ idealMul I₁ J R ↔ (1 : K) ∈ I₁ R ∧ (1 : K) ∈ J R := by
  have hI' := IdealSheaves.exists_finite_span_eq_of_isCoherentIdealSheaf hB hG hV (IdealSheaves.isOpenSubspace_self hV hW) hI hR
  have hJ' := IdealSheaves.exists_finite_span_eq_of_isCoherentIdealSheaf hB hG hV (IdealSheaves.isOpenSubspace_self hV hW) hJ hR
  constructor
  · intro h
    constructor
    · rw [← hI'.2.1]
      refine span_subset_span_of_le_of_subset le_rfl ?_ h
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [mul_comm]; exact mul_mem_span (hJ'.1 hb) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ ha)
    · rw [← hJ'.2.1]
      refine span_subset_span_of_le_of_subset le_rfl ?_ h
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_mem_span (hI'.1 ha) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ hb)
  · rintro ⟨h1, h2⟩
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ ⟨1, h1, 1, h2, (mul_one 1).symm⟩

theorem exists_isCoherentIdealSheaf_one_mem_iff_forall (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W)
    (Jf : Subalgebra vk.integer K → IdealSheaf vk K) {s : Set (Subalgebra vk.integer K)} (hs : s.Finite) :
    (∀ A ∈ s, IsCoherentIdealSheaf W (Jf A)) → ∃ J, IsCoherentIdealSheaf W J ∧ (∀ R ∈ W, (1 : K) ∈ J R ↔ ∀ A ∈ s, (1 : K) ∈ Jf A R) ∧
      ∀ {j} (G : TorusGrading vk K j), (∀ A ∈ s, G.IsHomogeneousIdeal W (Jf A)) → G.IsHomogeneousIdeal W J := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro _
    refine ⟨oneIdeal, fun A _ _ => ⟨{1}, Set.finite_singleton _, by simpa using one_mem A, ⟨1, rfl, one_ne_zero⟩,
      fun R _ => oneIdeal_eq_span_one R⟩, fun R _ => ⟨fun _ A hA => absurd hA (Set.notMem_empty A), fun _ => one_mem R⟩,
      fun G _ A _ _ _ => ⟨{1}, by simpa using one_mem A, ?_, fun R _ => oneIdeal_eq_span_one R⟩⟩
    rintro f rfl
    exact ⟨0, G.one⟩
  | @insert A s hA _ ih =>
    intro h
    obtain ⟨J, hJ, hJu, hJG⟩ := ih fun B hB' => h B (Set.mem_insert_of_mem _ hB')
    have hA' := h A (Set.mem_insert _ _)
    refine ⟨idealMul (Jf A) J, isCoherentIdealSheaf_idealMul hA' hJ, fun R hR => ?_, fun G hGs => ?_⟩
    · rw [one_mem_idealMul_iff hB hG hV hW hA' hJ hR, hJu R hR, Set.forall_mem_insert]
    · exact isHomogeneousIdeal_idealMul (hGs A (Set.mem_insert _ _)) (hJG G fun B hB' => hGs B (Set.mem_insert_of_mem _ hB'))

end Desingularization.SemistableReduction.LevelSubrings.IdealOfGenerators
