import Desingularization.SemistableReduction.LogChartAlgebra.CloseUp
namespace Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mem_forall_of_finite {ι : Type u} {s : Set ι} (hs : s.Finite) {A : Subalgebra k K} (Q : ι → K → Prop) (good : K → Prop)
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
variable {V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}

theorem exists_finite_chart_cover (hB : SubalgebraSpectrumProperties k) (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) :
    ∃ s : Set (Subalgebra k K), s.Finite ∧ (∀ B ∈ s, Desingularization.LogRegularModels.IsAffineChart B ∧ A ≤ B ∧ Desingularization.LogRegularModels.spec B ⊆ V) ∧
      ∀ R' ∈ V, A ≤ R' → ∃ B ∈ s, R' ∈ Desingularization.LogRegularModels.spec B := by
  have hU := (hVr.above hV hA.1).1
  have hne : ({R ∈ V | A ≤ R} : Desingularization.LogRegularModels.Model k K).Nonempty := ⟨⊤, hVr.top hV, le_top⟩
  obtain ⟨⟨s, hs, -, hsc, hsU⟩, -⟩ := hVr.openVar K _ V hV hU hne
  refine ⟨s, hs, fun B hBs => ?_, fun R' hR' hAR' => ?_⟩
  · have hsub : Desingularization.LogRegularModels.spec B ⊆ {R ∈ V | A ≤ R} := by
      rw [hsU]; exact Set.subset_biUnion_of_mem (u := fun B => Desingularization.LogRegularModels.spec B) hBs
    exact ⟨hsc B hBs, fun x hx => hB.mem_local.2 fun R hR => (hsub hR).2 hx, fun R hR => (hsub hR).1⟩
  · have : R' ∈ ({R ∈ V | A ≤ R} : Desingularization.LogRegularModels.Model k K) := ⟨hR', hAR'⟩
    rw [hsU] at this
    simpa using this

theorem exists_finite_invariant_chart_cover (hB : SubalgebraSpectrumProperties k) (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} (hGV : G.IsCoveredByInvariantCharts V)
    {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hGA : G.IsInvariant A) :
    ∃ s : Set (Subalgebra k K), s.Finite ∧ (∀ B ∈ s, Desingularization.LogRegularModels.IsAffineChart B ∧ G.IsInvariant B ∧ A ≤ B ∧ Desingularization.LogRegularModels.spec B ⊆ V) ∧
      ∀ R' ∈ V, A ≤ R' → ∃ B ∈ s, R' ∈ Desingularization.LogRegularModels.spec B := by
  have hU := (hVr.above hV hA.1).1
  have hGU := (hVr.above hV hA.1).2 G hGV hGA
  have hne : ({R ∈ V | A ≤ R} : Desingularization.LogRegularModels.Model k K).Nonempty := ⟨⊤, hVr.top hV, le_top⟩
  have hUv := hVr.openVar K _ V hV hU hne
  obtain ⟨s, hs, hsc, hsU⟩ := hVr.inv_cover hUv hGU
  refine ⟨s, hs, fun B hBs => ?_, fun R' hR' hAR' => ?_⟩
  · have hsub : Desingularization.LogRegularModels.spec B ⊆ {R ∈ V | A ≤ R} := by
      rw [hsU]; exact Set.subset_biUnion_of_mem (u := fun B => Desingularization.LogRegularModels.spec B) hBs
    exact ⟨(hsc B hBs).1, (hsc B hBs).2, fun x hx => hB.mem_local.2 fun R hR => (hsub hR).2 hx,
      fun R hR => (hsub hR).1⟩
  · have : R' ∈ ({R ∈ V | A ≤ R} : Desingularization.LogRegularModels.Model k K) := ⟨hR', hAR'⟩
    rw [hsU] at this
    simpa using this

theorem exists_isUnit_mul_mem_spanIn (hB : SubalgebraSpectrumProperties k) {A B R : Subalgebra k K} {S : Set K}
    (hAB : A ≤ B) (hBV : Desingularization.LogRegularModels.spec B ⊆ V) (hS : ∀ R' ∈ Desingularization.LogRegularModels.spec B, J R' = Desingularization.LogRegularModels.spanIn R' S) (hAR : IsLocalizationOf A R) {f : K}
    (hf : ∀ R' ∈ V, R ≤ R' → f ∈ J R') : ∃ t ∈ A, Desingularization.LogRegularModels.IsUnitIn R t ∧ t * f ∈ Desingularization.LogRegularModels.spanIn B S := by
  by_contra hcon
  push Not at hcon
  let c : Ideal B :=
    { carrier := {x | (x : K) * f ∈ Desingularization.LogRegularModels.spanIn B S}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : B) : K) * f ∈ span B S
        rw [Subalgebra.coe_add, add_mul]; exact (span B S).add_mem ha hb
      zero_mem' := by
        show ((0 : B) : K) * f ∈ span B S
        rw [ZeroMemClass.coe_zero, zero_mul]; exact (span B S).zero_mem
      smul_mem' := fun c x hx => by
        show ((c * x : B) : K) * f ∈ span B S
        rw [Subalgebra.coe_mul, mul_assoc]; exact (span B S).smul_mem c hx }
  let M : Submonoid B :=
    { carrier := {x | (x : K) ∈ A ∧ Desingularization.LogRegularModels.IsUnitIn R x}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, isU_mul ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, isU_one R⟩ }
  have hdis : Disjoint (c : Set B) M := Set.disjoint_left.2 fun x hxc hxM => hcon x hxM.1 hxM.2 hxc
  obtain ⟨q, hq, hcq, hqM⟩ := Ideal.exists_le_prime_disjoint c M hdis
  have hR'' : Desingularization.LogRegularModels.localizationAt B q ∈ Desingularization.LogRegularModels.spec B := ⟨q, hq, rfl⟩
  have hle : R ≤ Desingularization.LogRegularModels.localizationAt B q := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hAR.2 x hx
    have hbq : (⟨b, hAB hb⟩ : B) ∉ q := fun h => Set.disjoint_left.1 hqM h ⟨hb, hbu⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt B q (hAB ha)) (isUnitIn_localizationAt hbq).2.2
  have hfJ := hf _ (hBV hR'') hle
  rw [hS _ hR''] at hfJ
  obtain ⟨y, hy, hyu, hyf⟩ := (hB.span_loc (hB.spec_iff.1 hR'').2).1 hfJ
  exact not_isUnitIn_localizationAt_of_mem_prime hq (hcq (show (⟨y, hy⟩ : B) ∈ c from hyf)) hyu

theorem closure_subset_spanIn_closure_of_mem_spec (hB : SubalgebraSpectrumProperties k) (hVr : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) {A R : Subalgebra k K}
    (hA : Desingularization.LogRegularModels.IsAffineChart A) (hR : R ∈ Desingularization.LogRegularModels.spec A) : Desingularization.LogRegularModels.extendByClosure V J R ⊆ Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.extendByClosure V J A) := by
  intro f hf
  obtain ⟨s, hs, hsB, hcov⟩ := exists_finite_chart_cover hB hVr hV hA
  have hAR := (hB.spec_iff.1 hR).2
  obtain ⟨a, ha, b, hb, hbu, hfab⟩ := hAR.2 f hf.1
  obtain ⟨t, htA, htu, htQ⟩ := exists_mem_forall_of_finite hs (A := A)
    (fun B t => ∀ R' ∈ Desingularization.LogRegularModels.spec B, R' ∈ V → A ≤ R' → t * f ∈ J R') (fun t => Desingularization.LogRegularModels.IsUnitIn R t)
    (fun B t u hu hQ R' hR' hR'V hle => by
      rw [mul_assoc]; exact mul_mem_ideal hVr hV hJ hR'V (hle hu) (hQ R' hR' hR'V hle))
    (isU_one R) (fun t u => isU_mul) (fun B hBs => by
      obtain ⟨hBc, hAB, hBV⟩ := hsB B hBs
      obtain ⟨S, -, -, -, hS⟩ := hJ B hBc hBV
      obtain ⟨t, htA, htu, htf⟩ := exists_isUnit_mul_mem_spanIn hB hAB hBV hS hAR hf.2
      exact ⟨t, htA, htu, fun R' hR' _ _ => by rw [hS R' hR']; exact spanIn_mono (le_of_mem_spec hR') S htf⟩)
  have hb0 : b ≠ 0 := hbu.2.1
  have e : b * t * f = t * a := by
    rw [hfab, div_eq_mul_inv, show b * t * (a * b⁻¹) = t * a * (b * b⁻¹) by ring, mul_inv_cancel₀ hb0, mul_one]
  have hg : b * t * f ∈ Desingularization.LogRegularModels.extendByClosure V J A := by
    refine ⟨e ▸ mul_mem htA ha, fun R' hR' hle => ?_⟩
    obtain ⟨B, hBs, hR'B⟩ := hcov R' hR' hle
    rw [mul_assoc]
    exact mul_mem_ideal hVr hV hJ hR' (hle hb) (htQ B hBs R' hR'B hR' hle)
  have hu := isU_mul hbu htu
  have e2 : f = (b * t)⁻¹ * (b * t * f) := by rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
  rw [e2]
  exact (span R _).smul_mem ⟨_, hu.2.2⟩ (subset_span hg)
end
end Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties
