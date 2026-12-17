import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricFormOfSubalgebraChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
  Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (SubalgebraToricChart ExistsToricChartOfPrincipal ToricChartBaseChange ToricChartMonomialProperties)
universe u

theorem localToricFormOfNormalizedBlowupChart_of_toricChart {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p₀ : ℕ} [Fact p₀.Prime] {κ : Type u} [Field κ]
    [CharP κ p₀] {red : Λ →+* κ} {ee mt : ℕ} {sb : Fin ee → Λ} {t : Fin mt → Λ} {ph : Λ →+* Λ}
    (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p₀ κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ) (hM : ToricChartMonomialProperties Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocalToricForm.LocalToricFormOfNormalizedBlowupChart Λ t := by
  have : IsNoetherianRing Λ := hW.noeth
  have hB : ChartAxioms Λ := chartAxioms_of_isNoetherianRing Λ
  intro K _ _ _ p π₁ π' B₀ R₁ G m₁ j R' hp hpu hpπ htπ hprin₁ hpt hgood hM1 hm₁ hj hj0 hR' hdom hπ'
  obtain rfl : p = p₀ := LocalToricForm.eq_residueChar_of_prime_of_not_isUnit hW hp hpu
  have hne : (m₁ ∩ boundaryMonoid π₁ R₁).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    rw [hm₁, hem] at hj
    have : j ∈ (Submodule.span R₁ (∅ : Set K) : Set K) := hj
    rw [Submodule.span_empty] at this
    exact hj0 ((Submodule.mem_bot _).1 this)
  obtain ⟨m₀, hm₀⟩ := hne
  by_cases h1 : (1 : K) ∈ π₁ R₁
  · exact isLocalToricForm_blowupChart_of_one_mem hB hpt hM1 hm₁ hj hR' hj0 hdom hπ' h1 hm₀
  have hπR : π₁ R₁ ⊆ R₁ := fun x hx => (hm₀.2.2.2 hx).1
  obtain ⟨g, hg⟩ := hprin₁
  have hgR : g ∈ R₁ := hπR (by rw [hg]; exact Submodule.subset_span rfl)
  have hgn : ¬ IsUnitIn R₁ g := fun hu => h1 (by rw [hg]; exact LocalToricForm.one_mem_spanIn_of_isUnitIn hu)
  have hpg : (p : K) ∈ spanIn R₁ {g} := by rw [← hg]; exact hpπ
  have htg : ∀ i, algebraMap Λ K (t i) ∈ spanIn R₁ {g} := fun i => by rw [← hg]; exact htπ i
  obtain ⟨C⟩ := hgood
  rw [hg] at C
  obtain ⟨A, hA, hRA, α, ⟨T⟩, hgα⟩ := CubeMonomialCharts.exists_subalgebraToricChart_span_eq_unitMonomial hW hE hpu hpt hgR hpg htg C hgn
  let π₀ : IdealSheaf Λ K := fun R => spanIn R {g}
  have hπ01 : π₀ R₁ = π₁ R₁ := hg.symm
  have hloc : IsLocalizationOf A R₁ := (hB.spec_iff.1 hRA).2
  have hmem : ∀ q ∈ C.Q, unitMonomial C.e q ∈ A := fun q hq => T.emem q hq
  have hmemR : ∀ q ∈ C.Q, unitMonomial C.e q ∈ R₁ := fun q hq => hloc.1 (hmem q hq)
  have hπ₁α : π₁ R₁ = spanIn R₁ {unitMonomial C.e α} := hg.trans hgα
  have hMono : boundaryMonoid π₁ R₁ = boundaryMonoid π₀ R₁ := by unfold boundaryMonoid; rw [hπ01]
  have := isNoetherianRing_of_isChartPoint hB hpt
  obtain ⟨F, hFS, hFeq⟩ := exists_finset_spanIn_eq (R' := R₁) (S := m₁ ∩ boundaryMonoid π₁ R₁) (fun x hx => hx.2.1)
  have hm₁F : m₁ = spanIn R₁ (F : Set K) := hm₁.trans hFeq
  have hNR := RadiusTorsor.le_of_mem_spec hR'
  have hR'loc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR').1
  have hRR' := hdom.1
  have hfj : ∀ f ∈ m₁, f / j ∈ R' := fun f hf =>
    hNR (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hspan1 : ∀ x ∈ spanIn R₁ (F : Set K), x / j ∈ spanIn R' ((fun f => f / j) '' (F : Set K)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [zero_div]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have : (c • x) / j = (⟨(c : K), hRR' c.2⟩ : R') • (x / j) := by
        show (c : K) * x / j = (c : K) * (x / j); ring
      rw [this]; exact Submodule.smul_mem _ _ hx
  have hone : (1 : K) ∈ spanIn R' ((fun f => f / j) '' (F : Set K)) := by
    have := hspan1 j (hm₁F ▸ hj); rwa [div_self hj0] at this
  obtain ⟨fi, hfiF, hfiU⟩ : ∃ fi ∈ (F : Set K), IsUnitIn R' (fi / j) := by
    by_contra hcon
    push Not at hcon
    have hsub : (fun f => f / j) '' (F : Set K) ⊆ nonUnitsIn R' := by
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨hfj f (hFS hf).1, hcon f hf⟩
    have h1N : (1 : K) ∈ nonUnitsIn R' := by
      rw [← hB.nonU_add hR'loc]
      exact (Submodule.span_mono hsub) hone
    exact h1N.2 (isUnitIn_one R')
  have hdec' : ∀ f : K, ∃ q : Fin C.r → ℤ, ∃ u : K,
      f ∈ (F : Set K) → (q ∈ C.Q ∧ IsUnitIn R₁ u ∧ f = u * unitMonomial C.e q) := by
    intro f
    by_cases hf : f ∈ (F : Set K)
    · have hfM : f ∈ boundaryMonoid π₀ R₁ := hMono ▸ (hFS hf).2
      obtain ⟨q, hq, u, hu, he⟩ := C.mono f hfM.1 hfM.2.1 hfM.2.2
      exact ⟨q, u, fun _ => ⟨hq, hu, he⟩⟩
    · exact ⟨0, 1, fun h => absurd h hf⟩
  choose qf uf hqf using hdec'
  obtain ⟨hq₀, hu₀, hfi⟩ := hqf fi hfiF
  have hfi0 : fi ≠ 0 := fun h => hfiU.2.1 (by rw [h, zero_div])
  set q₀ := qf fi with hq₀def
  set Γ : Set (Fin C.r → ℤ) := qf '' (F : Set K) with hΓ
  set X : Set K := (fun x => x / unitMonomial C.e q₀) '' (unitMonomial C.e '' Γ) with hX
  set D := Algebra.adjoin Λ ((R₁ : Set K) ∪ X) with hD
  have hXD : X ⊆ D := fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hR₁D : (R₁ : Set K) ⊆ D := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have he₀ : unitMonomial C.e q₀ ≠ 0 := Units.ne_zero _
  have hFD : ∀ f ∈ (F : Set K), f / fi ∈ D := by
    intro f hf
    obtain ⟨hq, hu, hfe⟩ := hqf f hf
    rw [div_eq_div_mul_div_of_eq_mul hfe hfi hu₀.2.1 he₀]
    exact D.mul_mem (hR₁D (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.isUnitIn_div hu hu₀).1) (hXD ⟨_, ⟨qf f, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)
  have hmD : ∀ f ∈ m₁, f / fi ∈ D := by
    intro f hf
    rw [hm₁F] at hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hFD x hx
    | zero => rw [zero_div]; exact D.zero_mem
    | add x y _ _ hx hy => rw [add_div]; exact D.add_mem hx hy
    | smul c x _ hx =>
      show (c : K) * x / fi ∈ D
      rw [mul_div_assoc]; exact D.mul_mem (hR₁D c.2) hx
  have hwD : j / fi ∈ D := hmD j hj
  have hwU : IsUnitIn R' (j / fi) := by have := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.isUnitIn_inv hfiU; rwa [inv_div] at this
  have hDR : D ≤ R' := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hRR' hx) ?_)
    rintro _ ⟨_, ⟨γ, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨hq, hu, hfe⟩ := hqf f hf
    show unitMonomial C.e (qf f) / unitMonomial C.e q₀ ∈ R'
    rw [div_cofactors_eq_mul_div_mul_div hfe hfi hu.2.1 hu₀.2.1 he₀ hj0 hfi0]
    exact R'.mul_mem (R'.mul_mem (hfj f (hFS hf).1) hwU.1) (hRR' (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.isUnitIn_div hu₀ hu).1)
  have hY : ∀ y ∈ (R₁ : Set K) ∪ (fun f => f / j) '' m₁, ∃ d ∈ D, IsUnitIn R' d ∧ d * y ∈ D := by
    rintro y (hy | ⟨f, hf, rfl⟩)
    · exact ⟨1, D.one_mem, isUnitIn_one R', by rw [one_mul]; exact hR₁D hy⟩
    · refine ⟨j / fi, hwD, hwU, ?_⟩
      have : j / fi * (f / j) = f / fi := by field_simp
      rw [this]; exact hmD f hf
  have hR'D : R' ∈ spec (normalization D) := mem_spec_normalization_of_isUnitIn_mul_mem hB hR' hDR (exists_unit_mul_mem_of_mem_adjoin hY)
  have hR'D' := mem_spec_normalization_adjoin_of_isLocalizationOf hB hloc X hR'D
  set Q'' := AddSubmonoid.closure ((C.Q : Set (Fin C.r → ℤ)) ∪ (fun g => g - q₀) '' Γ) with hQ''
  have hQQ'' : C.Q ≤ Q'' := fun x hx => AddSubmonoid.subset_closure (Or.inl hx)
  have hQM : C.Q ≤ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'' := hQQ''.trans (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation Q'')
  have hΓf : Γ.Finite := F.finite_toSet.image _
  have hMfg : (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'').FG := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation Q'' (fg_closure_union_of_finite C.fg (hΓf.image _))
  set A' := Algebra.adjoin Λ (((A : Subalgebra Λ K) : Set K) ∪ {f | ∃ a ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'', f = unitMonomial C.e a})
    with hA'
  obtain ⟨-, hT', hnorm⟩ := hToricBaseChange p κ red ee mt sb t ph hW K A C.Q C.e α hpu hA T 0 K (Fin.elim0 : Fin 0 → Kˣ)
    (algebraicIndependent_empty_type)
    (by
      rw [eq_top_iff]; intro x _
      simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin K (Set.range fun i : Fin 0 =>
        ((Fin.elim0 i : Kˣ) : K))) x)
    (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'') ⟨hMfg, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem _, closure_eq_top_of_le C.gen hQM⟩ (fun x hx => by rw [fin_append_zero]; exact hQM hx)
    (by rw [fin_append_zero]; exact isInterior_of_le C.gen hQM T.αint.1 T.αint.2)
    C.e (by rw [fin_append_zero, units_map_algebraMap_self]) A' (by rw [coe_mapToExtensionField_self]; rfl)
  rw [fin_append_zero] at hT'
  obtain ⟨T'⟩ := hT'
  have hA'eq := hnorm Q'' (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation Q'') (fun x hx => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.1 hx)
  rw [coe_mapToExtensionField_self] at hA'eq
  have hA'eq2 : A' = normalization (Algebra.adjoin Λ (((A : Subalgebra Λ K) : Set K) ∪ X)) := by
    rw [hA'eq, hX, adjoin_union_div_unitMonomial_eq hmem Γ q₀]
    rfl
  have hSA' : R' ∈ spec A' := by rw [hA'eq2]; exact hR'D'
  have hπ'α : π' R' = spanIn R' {unitMonomial C.e α} := by rw [hπ', hπ₁α, spanIn_spanIn_of_le hRR']
  have hloc2 : IsLocalToricForm R₁ (Set.range fun i => (C.e i : K)) π' R' :=
    LocalToricForm.isLocalToricForm_of_subalgebraToricChart hM hW hpu T' hA' hloc.1 hSA' hπ'α
  exact isLocalToricFormTrans Λ K π₁ π' B₀ R₁ R' G _ hRR' (fun x hx => isUnitIn_of_le hRR' hx) hM1
    (exists_isUnitIn_mul_laurentMonomial_of_unit hmemR C.gen T.αint hπ₁α hM1) hloc2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
