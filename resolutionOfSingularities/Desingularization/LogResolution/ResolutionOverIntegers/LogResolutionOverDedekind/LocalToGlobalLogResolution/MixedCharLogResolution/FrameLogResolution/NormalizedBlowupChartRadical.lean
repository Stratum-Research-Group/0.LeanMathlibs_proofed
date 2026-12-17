import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StarSubdivisionDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryCompatibleChartAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryMonoidPersistence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryComponentValuation
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RadicalBoundaryBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_subset_nonUnitsIn (hB : ChartAxioms k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {S : Set K} (hS : ∀ s ∈ S, s ∈ nonUnitsIn R) :
    spanIn R S ⊆ nonUnitsIn R := by
  intro x hx
  have h : x ∈ spanIn R (nonUnitsIn R) := Submodule.span_mono (fun s hs => hS s hs) hx
  rwa [hB.nonU_add hR] at h

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem z hz => exact h hz
  | zero => exact R.zero_mem
  | add z w _ _ hz hw => exact R.add_mem hz hw
  | smul a z _ hz => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hz

theorem radicalIn_boundaryIdealWithDivisors_normalizedBlowupChart (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    {X : PointSpace k K} {π₀ : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {V : PointSpace k K}
    (hX : IsNormalVariety X) (hV : IsNormalVariety V) (hOv : LiesOver V X) (hπV : IsCoherentIdeal V (pullback X π₀))
    {η : Subalgebra k K} (hηV : η ∈ V) (h1η : (1 : K) ∉ pullback X π₀ η) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J)
    (hJoff : ∀ R ∈ V, ¬ R ≤ η → (1 : K) ∈ J R)
    {A : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAV : spec A ⊆ V) {g : K} (hgA : g ∈ A)
    (hrad : ∀ R ∈ spec A, radicalIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π₀) D R) = radicalIn R {g})
    {r : ℕ} (e : Fin r → Kˣ) {Γ : Set (Fin r → ℤ)} (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ)) {j : Fin r → ℤ} (hj : j ∈ Γ)
    {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ spec (normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j))) :
    radicalIn R₁ (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π₀) D R₁) = radicalIn R₁ {g} := by
  set B := normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j) with hBdef
  have hAB : A ≤ B := NormalizedBlowupProperties.le_normalizedBlowupChart A _ _
  have hBle : ∀ {R'}, R' ∈ spec B → B ≤ R' := fun h => (hB.spec_iff.1 h).2.1
  have hAle : ∀ {R'}, R' ∈ spec A → A ≤ R' := fun h => (hB.spec_iff.1 h).2.1
  have hcen : ∀ R' ∈ spec B, ∃ R'' ∈ spec A, Dominates R' R'' := by
    intro R' hR'
    obtain ⟨R'', ⟨h1, h2⟩, -⟩ := hB.centre (hB.spec_iff.1 hR').1 (hAB.trans (hBle hR'))
    exact ⟨R'', h1, h2⟩
  obtain ⟨Sπ, -, hSπA, -, hSπ⟩ := hπV A hA hAV
  have hpullB : ∀ R' ∈ spec B, pullback X π₀ R' = spanIn R' Sπ := by
    intro R' hR'
    obtain ⟨R'', hR'', hd⟩ := hcen R' hR'
    obtain ⟨RX, hRX, hdX⟩ := hOv R'' (hAV hR'')
    have h1 := hI.pull_at (J := π₀) hX hRX (hB.spec_iff.1 hR'').1 hdX
    have h2 := hI.pull_at (J := π₀) hX hRX (hB.spec_iff.1 hR').1 ⟨hdX.1.trans hd.1, hdX.2.trans hd.2⟩
    rw [h2, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogBlowupSequence.spanIn_spanIn_of_le hd.1 (π₀ RX), ← h1, hSπ R'' hR'',
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogBlowupSequence.spanIn_spanIn_of_le hd.1]
  have hspecN : ∀ R' ∈ spec B, R' ∈ normalizedBlowup V J := fun R' hR' =>
    ((hN.charts hV hAV hGen).mpr ⟨laurentMonomial e j, ⟨j, hj, rfl⟩, Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e j, hR'⟩).1
  have hjA : laurentMonomial e j ∈ A := hGen.1 ⟨j, hj, rfl⟩
  have hBR₁ := hBle hR₁
  apply Set.Subset.antisymm
  · have hgen : {f | ∃ a ∈ pullback X π₀ R₁, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R₁, f = a * b} ⊆ radicalIn R₁ {g} := by
      rintro f ⟨a, ha, b, hb, rfl⟩
      have haR₁ : a ∈ R₁ := by
        rw [hpullB R₁ hR₁] at ha
        exact spanIn_subset (fun s hs => hBR₁ (hAB (hSπA hs))) ha
      refine mem_radicalIn_singleton_of_forall_mem_spec (R₁.mul_mem haR₁ hb.1) (hBR₁ (hAB hgA)) (fun R₂ hR₂ hgN => ?_)
      have hR₂B : R₂ ∈ spec B := hB.trans hR₁ hR₂
      have hR₁R₂ : R₁ ≤ R₂ := (hB.spec_iff.1 hR₂).2.1
      have hBR₂ := hBle hR₂B
      have haR₂ : a ∈ pullback X π₀ R₂ := by
        rw [hpullB R₂ hR₂B]; rw [hpullB R₁ hR₁] at ha
        exact spanIn_mono hR₁R₂ subset_rfl ha
      have hbR₂ : b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R₂ := by
        first
          | exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IDall_mono hR₁R₂ hb
          | exact allDivisorsIdeal_mono hR₁R₂ hb
      by_cases hu : IsUnitIn R₂ (laurentMonomial e j)
      · obtain ⟨-, hR₂A⟩ := LogChartCombinatorics.mem_spec_of_mem_normalizedBlowup_of_isUnitIn hB hVar hN hV hJ hAV hGen hj (hspecN R₂ hR₂B) (hAB.trans hBR₂) hu
        have hmem : a * b ∈ radicalIn R₂ (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π₀) D R₂) :=
          ⟨R₂.mul_mem (hR₁R₂ haR₁) (hR₁R₂ hb.1), 1, by
            rw [pow_one]; exact Submodule.subset_span (Submodule.subset_span ⟨a, haR₂, b, hbR₂, rfl⟩)⟩
        rw [hrad R₂ hR₂A] at hmem
        exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.radicalIn_singleton_subset_nonUnitsIn hgN hmem
      · have haN : a ∈ nonUnitsIn R₂ := by
          by_cases hs : ∃ s ∈ Sπ, IsUnitIn R₂ s
          · exfalso
            obtain ⟨s, hs, hsu⟩ := hs
            obtain ⟨R'', hR'', hd⟩ := hcen R₂ hR₂B
            have hAR'' := hAle hR''
            have hsu'' : IsUnitIn R'' s := isUnitIn_of_dominates hd (hAR'' (hSπA hs)) hsu
            have hJ1 : (1 : K) ∉ J R'' := by
              intro h1
              rw [hGen.2 R'' hR''] at h1
              have hex : ∃ x ∈ laurentMonomial e '' Γ, IsUnitIn R'' x := by
                by_contra hn
                push Not at hn
                exact (spanIn_subset_nonUnitsIn hB (hB.spec_iff.1 hR'').1 (fun x hx => ⟨hAR'' (hGen.1 hx), hn x hx⟩) h1).2
                  ⟨R''.one_mem, one_ne_zero, by rw [inv_one]; exact R''.one_mem⟩
              obtain ⟨_, ⟨γ, hγ, rfl⟩, hγu⟩ := hex
              have hq : laurentMonomial e γ / laurentMonomial e j ∈ R₂ := hBR₂ (NormalizedBlowupProperties.div_mem_normalizedBlowupChart A (laurentMonomial e j) ⟨γ, hγ, rfl⟩)
              have hN2 : laurentMonomial e j * (laurentMonomial e γ / laurentMonomial e j) ∈ nonUnitsIn R₂ :=
                mul_mem_nonUnitsIn ⟨hBR₂ (hAB hjA), hu⟩ hq
              rw [mul_div_cancel₀ _ (Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e j)] at hN2
              exact hN2.2 ⟨hd.1 hγu.1, hγu.2.1, hd.1 hγu.2.2⟩
            have hle : R'' ≤ η := by
              by_contra hn; exact hJ1 (hJoff R'' (hAV hR'') hn)
            have hηA : η ∈ spec A := hVar.chart_mem hV hAV hηV (hAR''.trans hle)
            apply h1η
            rw [hSπ η hηA]
            have h11 : s⁻¹ * s = 1 := inv_mul_cancel₀ hsu''.2.1
            rw [← h11]
            have hsm := Submodule.smul_mem (Submodule.span η Sπ) (⟨s⁻¹, hle hsu''.2.2⟩ : η)
              (Submodule.subset_span hs)
            rw [Subalgebra.smul_def] at hsm
            exact hsm
          · push Not at hs
            rw [hpullB R₂ hR₂B] at haR₂
            exact spanIn_subset_nonUnitsIn hB (hB.spec_iff.1 hR₂).1 (fun s hs' => ⟨hBR₂ (hAB (hSπA hs')), hs s hs'⟩) haR₂
        exact mul_mem_nonUnitsIn haN hbR₂.1
    intro f hf
    obtain ⟨hfR, n, hn⟩ := hf
    exact mem_radicalIn_of_pow_mem hfR (spanIn_subset_radicalIn_singleton (X := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π₀) D R₁) (spanIn_subset_radicalIn_singleton hgen) hn)
  · obtain ⟨RA, hRA, hd⟩ := hcen R₁ hR₁
    have hARA := hAle hRA
    have hsub : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π₀) D RA ⊆ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π₀) D R₁ := by
      refine spanIn_mono hd.1 ?_
      rintro x ⟨a, ha, b, hb, rfl⟩
      have hb' : b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R₁ := by
        first
          | exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IDall_mono hd.1 hb
          | exact allDivisorsIdeal_mono hd.1 hb
      refine ⟨a, ?_, b, hb', rfl⟩
      rw [hpullB R₁ hR₁]; rw [hSπ RA hRA] at ha; exact spanIn_mono hd.1 subset_rfl ha
    have e1 : spanIn RA (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π₀) D RA) = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π₀) D RA :=
      spanIn_spanIn RA _
    have e2 : spanIn R₁ (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π₀) D R₁) = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π₀) D R₁ :=
      spanIn_spanIn R₁ _
    have hgr : g ∈ radicalIn R₁ (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π₀) D R₁) := by
      have h1 : g ∈ radicalIn RA (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π₀) D RA) := by
        rw [hrad RA hRA]
        exact ⟨hARA hgA, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
      obtain ⟨-, m', hm⟩ := h1
      refine ⟨hBR₁ (hAB hgA), m', ?_⟩
      rw [e1] at hm; rw [e2]; exact hsub hm
    intro f hf
    obtain ⟨hfR, n, hn⟩ := hf
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
    obtain ⟨-, m', hm⟩ := hgr
    refine ⟨hfR, n * m', ?_⟩
    have e3 : f ^ (n * m') = c ^ m' • g ^ m' := by
      rw [pow_mul, ← hc, smul_pow]
    rw [e3]
    exact Submodule.smul_mem _ _ hm
end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RadicalBoundaryBlowupChart
