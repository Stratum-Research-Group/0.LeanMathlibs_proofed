import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.RadiusTorsorToricCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorChartLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.WeightIdealMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadiusTorsorToroidal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.NormalizedBlowupLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.WeightIdealMonomiality
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LocalToricForm
universe u

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ}
  {ee mt : ℕ} {sb : Fin ee → k} {t : Fin mt → k} {ph : k →+* k}

theorem isLocalToricForm_of_dominates_normalizedBlowup (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal k) (hToricBaseChange : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange k)
    (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k) (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k))
    (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π₁ π' : IdealSheaf k K) (B₀ R₁ : Subalgebra k K) (G m₁ : Set K) (j : K)
    (R' : Subalgebra k K) (hpπ : (p : K) ∈ π₁ R₁) (htπ : ∀ i, algebraMap k K (t i) ∈ π₁ R₁) (hprin₁ : ∃ g, π₁ R₁ = spanIn R₁ {g})
    (hpt : IsChartPoint R₁) (hgood : IsLogRegular π₁ R₁) (hM1 : IsLocalToricForm B₀ G π₁ R₁) (hm₁ : m₁ = spanIn R₁ (m₁ ∩ boundaryMonoid π₁ R₁)) (hj : j ∈ m₁)
    (hj0 : j ≠ 0) (hR' : R' ∈ spec (normalization (Algebra.adjoin k ((R₁ : Set K) ∪ (fun f => f / j) '' m₁))))
    (hdom : Dominates R' R₁) (hπ' : π' R' = spanIn R' (π₁ R₁)) : IsLocalToricForm B₀ G π' R' := by
  have := hW0.isNoetherianRing_of_frobeniusLiftBase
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
  obtain ⟨A₀, hA₀, hRA₀⟩ := hpt
  obtain ⟨P₀, hP₀, hR₁eq⟩ := id hRA₀
  have hgR' : g ∈ localizationAt A₀ P₀ := hR₁eq ▸ hgR
  obtain ⟨a, b, hb, hgab⟩ := (LaurentAdjoin.mem_localizationAt_iff hP₀).1 hgR'
  have hpR : (p : K) ∈ spanIn R₁ {g} := hg ▸ hpπ
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hpR
  have hcR' : (c : K) ∈ localizationAt A₀ P₀ := hR₁eq ▸ c.2
  obtain ⟨a', b', hb', hcab⟩ := (LaurentAdjoin.mem_localizationAt_iff hP₀).1 hcR'
  have hbU : IsUnitIn R₁ b := hR₁eq ▸ LaurentAdjoin.isUnitIn_localizationAt_of_not_mem hb
  have hb'U : IsUnitIn R₁ b' := hR₁eq ▸ LaurentAdjoin.isUnitIn_localizationAt_of_not_mem hb'
  have hs₀A : (b : K) * b' ∈ A₀ := A₀.mul_mem b.2 b'.2
  have hs₀U : IsUnitIn R₁ ((b : K) * b') := isUnitIn_mul hbU hb'U
  obtain ⟨hA, hspecA⟩ := hB.away_chart hA₀ hs₀A hs₀U.2.1
  have hR₁A : R₁ ∈ spec (away A₀ ((b : K) * b')) := by rw [hspecA]; exact ⟨hRA₀, hs₀U⟩
  set A := away A₀ ((b : K) * b') with hAdef
  set π₀ : IdealSheaf k K := fun R => spanIn R {(a : K)} with hπ₀
  have hπ01 : π₀ R₁ = π₁ R₁ := by
    rw [hg]
    show spanIn R₁ {(a : K)} = _
    exact spanIn_singleton_eq_of_eq_unit_mul hbU (by rw [hgab]; field_simp [hbU.2.1])
  have hpA : ∀ R'' ∈ spec A, (p : K) ∈ π₀ R'' := by
    intro R'' hR''
    have hAR := RadiusTorsor.le_of_mem_spec hR''
    have ht : (a' : K) * ((b : K) * b')⁻¹ ∈ A :=
      A.mul_mem (Algebra.subset_adjoin (Or.inl a'.2)) (Algebra.subset_adjoin (Or.inr rfl))
    refine Submodule.mem_span_singleton.2 ⟨⟨_, hAR ht⟩, ?_⟩
    show (a' : K) * ((b : K) * b')⁻¹ * a = p
    rw [← hc]
    show _ = (c : K) * g
    rw [hcab, hgab]
    have := hbU.2.1; have := hb'U.2.1
    field_simp
  have hGen : IsGeneratedOn A π₀ {(a : K)} :=
    ⟨Set.singleton_subset_iff.2 (Algebra.subset_adjoin (Or.inl a.2)), fun _ _ => rfl⟩
  have h1₀ : (1 : K) ∉ π₀ R₁ := by rw [hπ01]; exact h1
  obtain ⟨C⟩ := hgood
  rw [← hπ01] at C
  obtain ⟨s, hsA, hsU, α, ⟨T⟩, hsp0⟩ :=
    exists_away_subalgebraToricChart_of_principal hB hE hW0 hpu hA hR₁A ((hB.spec_iff.1 hR₁A).2.1 (hGen.1 rfl)) (P := π₀ R₁) rfl (hpA R₁ hR₁A)
      (fun i => by rw [hπ01]; exact htπ i) h1₀ C
  obtain ⟨hA₁, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRs : R₁ ∈ spec (away A s) := by rw [hspec]; exact ⟨hR₁A, hsU⟩
  have hloc : IsLocalizationOf (away A s) R₁ := (hB.spec_iff.1 hRs).2
  have hmem : ∀ q ∈ C.Q, unitMonomial C.e q ∈ away A s := fun q hq => T.emem q hq
  have hmemR : ∀ q ∈ C.Q, unitMonomial C.e q ∈ R₁ := fun q hq => hloc.1 (hmem q hq)
  have hπα : π₀ R₁ = spanIn R₁ {unitMonomial C.e α} := hsp0
  have hπ₁α : π₁ R₁ = spanIn R₁ {unitMonomial C.e α} := hπ01 ▸ hπα
  have hMono : boundaryMonoid π₁ R₁ = boundaryMonoid π₀ R₁ := by unfold boundaryMonoid; rw [hπ01]
  have := isNoetherianRing_of_isChartPoint hB ⟨A₀, hA₀, hRA₀⟩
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
  set D := Algebra.adjoin k ((R₁ : Set K) ∪ X) with hD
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
  set A' := Algebra.adjoin k (((away A s : Subalgebra k K) : Set K) ∪ {f | ∃ a ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'', f = unitMonomial C.e a})
    with hA'
  obtain ⟨-, hT', hnorm⟩ := hToricBaseChange p κ red ee mt sb t ph hW0 K (away A s) C.Q C.e α hpu hA₁ T 0 K (Fin.elim0 : Fin 0 → Kˣ)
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
  have hA'eq2 : A' = normalization (Algebra.adjoin k (((away A s : Subalgebra k K) : Set K) ∪ X)) := by
    rw [hA'eq, hX, adjoin_union_div_unitMonomial_eq hmem Γ q₀]
    rfl
  have hSA' : R' ∈ spec A' := by rw [hA'eq2]; exact hR'D'
  have hπ'α : π' R' = spanIn R' {unitMonomial C.e α} := by rw [hπ', hπ₁α, spanIn_spanIn_of_le hRR']
  have hloc2 : IsLocalToricForm R₁ (Set.range fun i => (C.e i : K)) π' R' :=
    isLocalToricForm_of_subalgebraToricChart hM hW0 hpu T' hA' hloc.1 hSA' hπ'α
  exact isLocalToricFormTrans k K π₁ π' B₀ R₁ R' G _ hRR' (fun x hx => isUnitIn_of_le hRR' hx) hM1
    (exists_isUnitIn_mul_laurentMonomial_of_unit hmemR C.gen T.αint hπ₁α hM1) hloc2

end

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionNormalizedBlowup
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart

theorem torsorBlowupHasLocalToricForm_of_toricChart (k : Type u) [CommRing k] [IsLocalRing k] (hN : NormalizedBlowupProperties k) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal k)
    (hToricBaseChange : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange k) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsLogRegular k) (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorBlowupHasLocalToricForm k := by
  intro p _ κ _ _ red ee mt sb t ph hW0 hpu K K' _ _ _ _ _ _ _ _ j F W Vt Nn Dd r T F' mp hS R' hR' h1
  have := hW0.isDomain; have := hW0.isNoetherianRing_of_frobeniusLiftBase
  have hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k := chartAxioms_of_isNoetherianRing k
  have hGr : GradingProperties k := gradingProperties_of_chartAxioms (k := k) hB
  have hVr : VarietyProperties k := varietyProperties_of_gradingProperties (k := k) hB hGr
  have hI : IdealSheafProperties k := idealSheafProperties_of_varietyProperties (k := k) hB hGr hVr
  have hKr : KrullDomainProperty k := krullDomainProperty_of_chartAxioms k hB
  obtain ⟨hW, hVt, hne, hinv, hgood, hr, hTH, hisT, hmpI, hmpInv, hmpM⟩ := hS
  obtain ⟨htr, hadj, hX, hπ', -, -, -, -⟩ := hisT
  obtain ⟨hNI, hDI, hNinv, hDinv, hND, hMono⟩ := hTH
  have hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F.toEquivariantBoundaryVariety W Vt Nn Dd r := ⟨hW, hVt, hne, hinv, hr, hNI, hDI, hNinv, hDinv, hND, hMono⟩
  obtain ⟨R₁, hR₁X, jj, hjj, hj0, N, hN', hspec, hdom⟩ := hR'
  have hR₁T : R₁ ∈ radiusTorsorOfIdeals F.G Vt Nn Dd r T := hX ▸ hR₁X
  obtain ⟨A, m₁, m₂, hTD, hR₁A⟩ := id hR₁T
  have hRA : comapBase R₁ ∈ spec A :=
    radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty k hB hKr K j F.toEquivariantBoundaryVariety W Vt Nn Dd r hH K' T htr hadj R₁ hR₁T A m₁ m₂ hTD hR₁A
  set R := comapBase (K := K) R₁ with hRdef
  have hRV : R ∈ Vt := hTD.2.2.1 hRA
  obtain ⟨J, ⟨hJ, -, -⟩, hWeq⟩ := hW
  have hWv : IsNormalVariety W := by rw [hWeq]; exact (hN.var F.var hJ).1
  have hV'v : IsNormalVariety Vt := hVr.openVar K Vt W hWv hVt hne
  have hOver : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver Vt F.X := fun R₂ hR₂ => by
    have h := hVt.1 hR₂
    rw [hWeq] at h
    obtain ⟨R₃, hR₃, -, -, -, -, -, -, hd⟩ := h
    exact ⟨R₃, hR₃, hd⟩
  obtain ⟨⟨C0⟩, g, hg⟩ := hgood R hRV
  have C : LogCoordinates R (spanIn R {g}) := hg ▸ C0
  have hgR : g ∈ R := by
    have h1 : g ∈ pullback F.X F.π R := by
      rw [hg]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart.mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, (one_mul g).symm⟩
    refine ToricExtensionRegularity.spanIn_subset_self ?_ h1
    rintro f ⟨R₀, hR₀, hd, hf⟩
    exact hd.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart.idealSheaf_subset_of_isCoherentIdeal F.var F.idl hR₀ hf)
  have hpg : (p : K) ∈ spanIn R {g} := by
    rw [← hg]
    obtain ⟨R₀, hR₀, hd₀⟩ := hOver R hRV
    exact Submodule.subset_span ⟨R₀, hR₀, hd₀, by have h := F.pπ R₀ hR₀; rwa [F.pe] at h⟩
  have htg : ∀ i, algebraMap k K (t i) ∈ spanIn R {g} := fun i => by
    rw [← hg]
    obtain ⟨R₀, hR₀, hd₀⟩ := hOver R hRV
    exact Submodule.subset_span ⟨R₀, hR₀, hd₀, F.algebraMap_mem_boundaryIdeal R₀ hR₀ i⟩
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  obtain ⟨⟨n₁, hn₁, hN₁⟩, ⟨n₂, hn₂, hD₂⟩⟩ := hMono R hRV
  obtain ⟨hNm, hDm⟩ := hTD.2.2.2.2.2.2.2 R hRA
  have key : ∀ {m n : K}, m ∈ A → n ∈ boundaryMonoid (pullback F.X F.π) R → spanIn R {m} = spanIn R {n} →
      m ≠ 0 ∧ spanIn R {g} ⊆ radicalIn R {m} := by
    intro m n hmA hn hmn
    refine ⟨fun h0 => ?_, fun x hx => ?_⟩
    · have : n ∈ spanIn R {m} := by
        rw [hmn]; exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨1, R.one_mem, (one_mul n).symm⟩
      obtain ⟨c, -, hc⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 this
      exact hn.2.1 (by rw [hc, h0, mul_zero])
    · rw [← hg] at hx
      have := hn.2.2 hx
      unfold radicalIn at this ⊢; rw [hmn]; exact this
  obtain ⟨hm₁0, hm₁g⟩ := key hTD.2.2.2.1 hn₁ (hNm.symm.trans hN₁)
  obtain ⟨hm₂0, hm₂g⟩ := key hTD.2.2.2.2.1 hn₂ (hDm.symm.trans hD₂)
  have hdomR : Dominates (comapBase R₁) R := ⟨le_rfl, fun _ h => h⟩
  have hπV : IsCoherentIdeal Vt (pullback F.X F.π) := (hI.pull_idl F.var (LocalToricChart.isOpenSubspace_self hVr hV'v) hOver F.idl).1
  obtain ⟨S, -, hSA, -, hS⟩ := hπV A hTD.1 hTD.2.2.1
  have hupA : mapToExtensionField (K' := K') A ≤ R₁ := Subalgebra.map_le.2 hAR
  have hpu' := ExtensionFieldIdeal.pullToExtension_eq_spanIn_image hB hVr hV'v hTD.2.2.1 hS (hB.spec_iff.1 hR₁A).1 hupA
  have hSg : spanIn R S = spanIn R {g} := (hS R hRA).symm.trans hg
  have hRR' : ∀ x ∈ R, algebraMap K K' x ∈ R₁ := fun x hx => hx
  have heq : pullToExtension Vt (pullback F.X F.π) R₁ = spanIn R₁ {algebraMap K K' g} := by
    rw [hpu']
    apply Set.Subset.antisymm
    · have := spanIn_image_subset_of_subset hRR' (S := S) (S' := {g}) hSg.le
      rwa [Set.image_singleton] at this
    · have := spanIn_image_subset_of_subset hRR' (S := {g}) (S' := S) hSg.ge
      rwa [Set.image_singleton] at this
  have hπ₁ : pullback F'.X F'.π R₁ = spanIn R₁ {algebraMap K K' g} := by
    rw [hI.pull_self F'.var F'.idl hR₁X, hπ' R₁ hR₁X, heq]
  have hlocR' : IsLocalSubalgebra R' := (hB.spec_iff.1 hspec).1
  have hπ₁R' : pullback F'.X F'.π R' = spanIn R' (pullback F'.X F'.π R₁) := by
    rw [hI.pull_at F'.var hR₁X hlocR' hdom, hI.pull_self F'.var F'.idl hR₁X]
  have hgn : ¬ IsUnitIn R g := by
    intro hgU
    apply h1
    rw [hπ₁R', hπ₁]
    have hg1 : algebraMap K K' g ∈ spanIn R' (spanIn R₁ {algebraMap K K' g}) :=
      Submodule.subset_span ((MinimalExponents.mem_spanIn_singleton_iff (R := R₁)).2 ⟨1, R₁.one_mem, (one_mul _).symm⟩)
    have hmem : algebraMap K K' g⁻¹ ∈ R' := hdom.1 (show algebraMap K K' g⁻¹ ∈ R₁ from hgU.2.2)
    have h2 := Submodule.smul_mem (Submodule.span R' (spanIn R₁ {algebraMap K K' g})) (⟨_, hmem⟩ : R') hg1
    rw [Submonoid.smul_def, smul_eq_mul] at h2
    have h3 : algebraMap K K' g⁻¹ * algebraMap K K' g = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hgU.2.1, map_one]
    rw [h3] at h2
    exact h2
  obtain ⟨hpt₁, ⟨C₁⟩, hML₁⟩ := isLocalToricForm_radiusTorsorChart hB hE hToricBaseChange hG hM hW0 hpu hRA hTD.1 hgR hpg htg C hgn (hAR hTD.2.2.2.1) hm₁0 hm₁g
    (hAR hTD.2.2.2.2.1) hm₂0 hm₂g hr htr hadj hR₁A hdomR hg hπ₁
  obtain ⟨rp, hrpR, hpr⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 hpg
  have hpR₁ : (p : K') ∈ pullback F'.X F'.π R₁ := by
    rw [hπ₁]
    exact (MinimalExponents.mem_spanIn_singleton_iff (R := R₁)).2 ⟨algebraMap K K' rp, hrpR,
      by rw [← map_mul, ← hpr, map_natCast]⟩
  have htR₁ : ∀ i, algebraMap k K' (t i) ∈ pullback F'.X F'.π R₁ := fun i => by
    obtain ⟨rt, hrtR, hrt⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 (htg i)
    rw [hπ₁]
    exact (MinimalExponents.mem_spanIn_singleton_iff (R := R₁)).2 ⟨algebraMap K K' rt, hrtR,
      by rw [← map_mul, ← hrt, ← IsScalarTower.algebraMap_apply]⟩
  have hmpR₁ : mp R₁ = spanIn R₁ (mp R₁ ∩ boundaryMonoid (pullback F'.X F'.π) R₁) := by
    have := hmpM R₁ hR₁X
    have hM' : boundaryMonoid (pullback F'.X F'.π) R₁ = boundaryMonoid F'.π R₁ := by
      unfold boundaryMonoid; rw [hI.pull_self F'.var F'.idl hR₁X]
    rw [hM']; exact this
  have hgood₁ : IsLogRegular (pullback F'.X F'.π) R₁ := by
    unfold IsLogRegular; rw [hπ₁]; exact ⟨C₁⟩
  have hML := isLocalToricForm_of_dominates_normalizedBlowup hB hE hToricBaseChange hM hW0 hpu K' (pullback F'.X F'.π) (pullback F'.X F'.π)
    (R.map (IsScalarTower.toAlgHom k K K')) R₁ (algebraMap K K' '' boundaryMonoid (pullback F.X F.π) R ∪ {T}) (mp R₁) jj R'
    hpR₁ htR₁ ⟨_, hπ₁⟩ hpt₁ hgood₁ hML₁ hmpR₁ hjj hj0 (hN' ▸ hspec) hdom hπ₁R'
  have hTR₁ : T ∈ R₁ := by
    obtain ⟨c, hcR, hc⟩ : ∃ c ∈ R, m₁ = c * m₂ := by
      have h1' : m₁ ∈ Nn R := by
        rw [hNm]; exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨1, R.one_mem, (one_mul _).symm⟩
      have h2 := hND R hRV h1'
      rw [hDm] at h2
      exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 h2
    have hc0 : c ≠ 0 := fun h0 => hm₁0 (by rw [hc, h0, zero_mul])
    have hle := (hB.spec_iff.1 hR₁A).2.1
    have hu : algebraMap K K' (m₂ / m₁) * T ^ r ∈ R₁ :=
      hle (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inl rfl))))
    have hcR₁ : algebraMap K K' c ∈ R₁ := hcR
    have hTr : T ^ r ∈ R₁ := by
      have e1 : T ^ r = (algebraMap K K' (m₂ / m₁) * T ^ r) * algebraMap K K' c := by
        have h2' : algebraMap K K' m₂ ≠ 0 := by simpa using hm₂0
        have hc' : algebraMap K K' c ≠ 0 := by simpa using hc0
        rw [hc, map_div₀, map_mul]
        field_simp
      rw [e1]; exact R₁.mul_mem hu hcR₁
    have hint : IsIntegral R₁ (T ^ r) := isIntegral_algebraMap (R := R₁) (A := K') (x := ⟨T ^ r, hTr⟩)
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.mem_of_isIntegral_of_mem_spec_normalization hR₁A T (IsIntegral.of_pow hr hint)
  refine ⟨R, hRV, fun x hx => hdom.1 ?_, hdom.1 hTR₁, hML⟩
  obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
  exact hy

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LocalToricForm
