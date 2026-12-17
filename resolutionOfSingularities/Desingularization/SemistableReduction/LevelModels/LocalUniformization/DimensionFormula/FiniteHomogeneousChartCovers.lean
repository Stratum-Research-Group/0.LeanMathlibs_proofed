import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ExtensionOfIdealSheaves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_common_multiplier_of_finite {ι : Type u} {s : Set ι} (hs : s.Finite) {A : Subalgebra vk.integer K} (Q : ι → K → Prop) (good : K → Prop)
    (hmul : ∀ i t u, u ∈ A → Q i t → Q i (u * t)) (h1 : good 1) (hg : ∀ t u, good t → good u → good (t * u))
    (h : ∀ i ∈ s, ∃ t ∈ A, good t ∧ Q i t) : ∃ t ∈ A, good t ∧ ∀ i ∈ s, Q i t := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_mem _, h1, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨t, htA, hgt, hQ⟩ := ih (fun i hi => h i (Set.mem_insert_of_mem _ hi))
    obtain ⟨u, huA, hgu, hQu⟩ := h a (Set.mem_insert _ _)
    refine ⟨u * t, mul_mem huA htA, hg u t hgu hgt, ?_⟩
    rintro i (rfl | hi)
    · rw [mul_comm]; exact hmul _ _ _ htA hQu
    · exact hmul _ _ _ huA (hQ i hi)

section
variable {V : ModelSpace vk K} {J : IdealSheaf vk K}

theorem exists_finite_affineChart_cover (hB : SpecLocalizationProperties vk) (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) {A : Subalgebra vk.integer K} (hA : IsAffineChart A) :
    ∃ s : Set (Subalgebra vk.integer K), s.Finite ∧ (∀ B ∈ s, IsAffineChart B ∧ A ≤ B ∧ spec B ⊆ V) ∧
      ∀ R' ∈ V, A ≤ R' → ∃ B ∈ s, R' ∈ spec B := by
  have hU := (hVr.above hV hA.1).1
  have hne : ({R ∈ V | A ≤ R} : ModelSpace vk K).Nonempty := ⟨⊤, hVr.top hV, le_top⟩
  obtain ⟨⟨s, hs, -, hsc, hsU⟩, -⟩ := hVr.openVar K _ V hV hU hne
  refine ⟨s, hs, fun B hBs => ?_, fun R' hR' hAR' => ?_⟩
  · have hsub : spec B ⊆ {R ∈ V | A ≤ R} := by
      rw [hsU]; exact Set.subset_biUnion_of_mem (u := fun B => spec B) hBs
    exact ⟨hsc B hBs, fun x hx => hB.mem_local.2 fun R hR => (hsub hR).2 hx, fun R hR => (hsub hR).1⟩
  · have : R' ∈ ({R ∈ V | A ≤ R} : ModelSpace vk K) := ⟨hR', hAR'⟩
    rw [hsU] at this
    simpa using this

theorem exists_finite_homogeneous_affineChart_cover (hB : SpecLocalizationProperties vk) (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) {j} {G : TorusGrading vk K j} (hGV : G.IsCoveredByHomogeneousCharts V)
    {A : Subalgebra vk.integer K} (hA : IsAffineChart A) (hGA : G.IsHomogeneousSubalgebra A) :
    ∃ s : Set (Subalgebra vk.integer K), s.Finite ∧ (∀ B ∈ s, IsAffineChart B ∧ G.IsHomogeneousSubalgebra B ∧ A ≤ B ∧ spec B ⊆ V) ∧
      ∀ R' ∈ V, A ≤ R' → ∃ B ∈ s, R' ∈ spec B := by
  have hU := (hVr.above hV hA.1).1
  have hGU := (hVr.above hV hA.1).2 G hGV hGA
  have hne : ({R ∈ V | A ≤ R} : ModelSpace vk K).Nonempty := ⟨⊤, hVr.top hV, le_top⟩
  have hUv := hVr.openVar K _ V hV hU hne
  obtain ⟨s, hs, hsc, hsU⟩ := hVr.inv_cover hUv hGU
  refine ⟨s, hs, fun B hBs => ?_, fun R' hR' hAR' => ?_⟩
  · have hsub : spec B ⊆ {R ∈ V | A ≤ R} := by
      rw [hsU]; exact Set.subset_biUnion_of_mem (u := fun B => spec B) hBs
    exact ⟨(hsc B hBs).1, (hsc B hBs).2, fun x hx => hB.mem_local.2 fun R hR => (hsub hR).2 hx,
      fun R hR => (hsub hR).1⟩
  · have : R' ∈ ({R ∈ V | A ≤ R} : ModelSpace vk K) := ⟨hR', hAR'⟩
    rw [hsU] at this
    simpa using this

theorem exists_unit_mul_mem_span_of_isLocalizationOf (hB : SpecLocalizationProperties vk) {A B R : Subalgebra vk.integer K} {S : Set K}
    (hAB : A ≤ B) (hBV : spec B ⊆ V) (hS : ∀ R' ∈ spec B, J R' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' S) (hAR : IsLocalizationOf A R) {f : K}
    (hf : ∀ R' ∈ V, R ≤ R' → f ∈ J R') : ∃ t ∈ A, IsUnitIn R t ∧ t * f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B S := by
  by_contra hcon
  push Not at hcon
  let c : Ideal B :=
    { carrier := {x | (x : K) * f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span B S}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : B) : K) * f ∈ Submodule.span B S
        rw [Subalgebra.coe_add, add_mul]; exact (Submodule.span B S).add_mem ha hb
      zero_mem' := by
        show ((0 : B) : K) * f ∈ Submodule.span B S
        rw [ZeroMemClass.coe_zero, zero_mul]; exact (Submodule.span B S).zero_mem
      smul_mem' := fun c x hx => by
        show ((c * x : B) : K) * f ∈ Submodule.span B S
        rw [Subalgebra.coe_mul, mul_assoc]; exact (Submodule.span B S).smul_mem c hx }
  let M : Submonoid B :=
    { carrier := {x | (x : K) ∈ A ∧ IsUnitIn R x}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, isUnitIn_mul ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, isUnitIn_one R⟩ }
  have hdis : Disjoint (c : Set B) M := Set.disjoint_left.2 fun x hxc hxM => hcon x hxM.1 hxM.2 hxc
  obtain ⟨q, hq, hcq, hqM⟩ := Ideal.exists_le_prime_disjoint c M hdis
  have hR'' : localizationAt B q ∈ spec B := ⟨q, hq, rfl⟩
  have hle : R ≤ localizationAt B q := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hAR.2 x hx
    have hbq : (⟨b, hAB hb⟩ : B) ∉ q := fun h => Set.disjoint_left.1 hqM h ⟨hb, hbu⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt B q (hAB ha)) (isUnitIn_localizationAt hbq).2.2
  have hfJ := hf _ (hBV hR'') hle
  rw [hS _ hR''] at hfJ
  obtain ⟨y, hy, hyu, hyf⟩ := (hB.span_loc (hB.spec_iff.1 hR'').2).1 hfJ
  exact not_isUnitIn_localizationAt_of_mem hq (hcq (show (⟨y, hy⟩ : B) ∈ c from hyf)) hyu

theorem extendFrom_subset_span_of_mem_spec (hB : SpecLocalizationProperties vk) (hVr : VarietyProperties vk) (hV : IsSeparatedVariety V) (hJ : IsCoherentIdealSheaf V J) {A R : Subalgebra vk.integer K}
    (hA : IsAffineChart A) (hR : R ∈ spec A) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A) := by
  intro f hf
  obtain ⟨s, hs, hsB, hcov⟩ := exists_finite_affineChart_cover hB hVr hV hA
  have hAR := (hB.spec_iff.1 hR).2
  obtain ⟨a, ha, b, hb, hbu, hfab⟩ := hAR.2 f hf.1
  obtain ⟨t, htA, htu, htQ⟩ := exists_common_multiplier_of_finite hs (A := A)
    (fun B t => ∀ R' ∈ spec B, R' ∈ V → A ≤ R' → t * f ∈ J R') (fun t => IsUnitIn R t)
    (fun B t u hu hQ R' hR' hR'V hle => by
      rw [mul_assoc]; exact idealSheaf_mul_mem hVr hV hJ hR'V (hle hu) (hQ R' hR' hR'V hle))
    (isUnitIn_one R) (fun t u => isUnitIn_mul) (fun B hBs => by
      obtain ⟨hBc, hAB, hBV⟩ := hsB B hBs
      obtain ⟨S, -, -, -, hS⟩ := hJ B hBc hBV
      obtain ⟨t, htA, htu, htf⟩ := exists_unit_mul_mem_span_of_isLocalizationOf hB hAB hBV hS hAR hf.2
      exact ⟨t, htA, htu, fun R' hR' _ _ => by rw [hS R' hR']; exact span_mono_of_le (le_of_mem_spec hR') S htf⟩)
  have hb0 : b ≠ 0 := hbu.2.1
  have e : b * t * f = t * a := by
    rw [hfab, div_eq_mul_inv, show b * t * (a * b⁻¹) = t * a * (b * b⁻¹) by ring, mul_inv_cancel₀ hb0, mul_one]
  have hg : b * t * f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A := by
    refine ⟨e ▸ mul_mem htA ha, fun R' hR' hle => ?_⟩
    obtain ⟨B, hBs, hR'B⟩ := hcov R' hR' hle
    rw [mul_assoc]
    exact idealSheaf_mul_mem hVr hV hJ hR' (hle hb) (htQ B hBs R' hR'B hR' hle)
  have hu := isUnitIn_mul hbu htu
  have e2 : f = (b * t)⁻¹ * (b * t * f) := by rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
  rw [e2]
  exact (Submodule.span R _).smul_mem ⟨_, hu.2.2⟩ (subset_span hg)
end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties
