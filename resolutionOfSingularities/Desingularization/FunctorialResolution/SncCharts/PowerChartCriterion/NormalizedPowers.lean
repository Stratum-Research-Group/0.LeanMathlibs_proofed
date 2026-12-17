import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosureIdeal
import Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.FramePowers
import Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.IdealPowers
import Desingularization.FunctorialResolution.SncCharts.ChartTransfer.RingEquivalences
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.SncBlowups.BlowupIdentification
import Desingularization.SemistableReduction.SncBlowups.NormalizedBlowupChart
namespace Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.NormalizedPowers
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

variable {k K : Type u} [Field k] [_root_.Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.pullback_eq_ideal_of_mem_normalizedBlowup {jj : ℕ} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K jj} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {T : K} (hπ : ∀ R, F.π R = _root_.Desingularization.LogRegularModels.spanIn R {T})
    {R' : Subalgebra k K} (hR : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X J) : _root_.Desingularization.LogRegularModels.pullback F.X F.π R' = _root_.Desingularization.LogRegularModels.spanIn R' {T} := by
  refine Set.Subset.antisymm ?_ ?_
  · have h : Submodule.span R' {f | ∃ R₀ ∈ F.X, _root_.Desingularization.LogRegularModels.Dominates R' R₀ ∧ f ∈ F.π R₀} ≤ Submodule.span R' {T} := by
      rw [Submodule.span_le]
      rintro f ⟨R₀, -, hd, hf⟩
      rw [hπ] at hf
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
      exact Submodule.mem_span_singleton.2 ⟨⟨a, hd.1 a.2⟩, rfl⟩
    exact h
  · obtain ⟨R, hRX, -, -, -, -, -, -, hdom⟩ := hR
    exact Submodule.span_mono (Set.singleton_subset_iff.2
      ⟨R, hRX, hdom, by rw [hπ]; exact Submodule.subset_span (Set.mem_singleton T)⟩)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.radicalIn_idealOfSet (R : Subalgebra k K) (S : Set K) : _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.radical R S := by
  unfold _root_.Desingularization.LogRegularModels.radical _root_.Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.mem_radical_span_singleton_iff (R : Subalgebra k K) (a x : R) :
    x ∈ (Ideal.span {a}).radical ↔ (x : K) ∈ _root_.Desingularization.LogRegularModels.radical R {(a : K)} := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
    refine ⟨x.2, n, Submodule.mem_span_singleton.2 ⟨c, ?_⟩⟩
    have := congrArg (fun z : R => (z : K)) hc
    rw [Subalgebra.smul_def, smul_eq_mul]
    simpa using this
  · rintro ⟨-, n, hn⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
    refine ⟨n, Ideal.mem_span_singleton'.2 ⟨c, Subtype.ext ?_⟩⟩
    rw [Subalgebra.smul_def, smul_eq_mul] at hc
    simpa using hc

theorem _root_.Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.simpleNormalCrossing_span_of_snc (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) [IsLocalRing R] (hpt : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) (hs : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R) {T : K}
    (hT : T ∈ R) (hπR : π R = _root_.Desingularization.LogRegularModels.spanIn R {T}) : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R (Ideal.span {(⟨T, hT⟩ : R)}) Fin.elim0 := by
  obtain ⟨hreg, m, z, S, hspan, hdim, hrad⟩ := ((_root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters k) K π R hpt).1 hs
  refine ⟨by haveI := hreg; infer_instance, m, z, hspan, hdim, S, fun l => l.elim0, ?_, fun l => l.elim0,
    fun l => l.elim0⟩
  ext x
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.mem_radical_span_singleton_iff, _root_.Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.mem_radical_span_singleton_iff]
  show (x : K) ∈ _root_.Desingularization.LogRegularModels.radical R {T} ↔ _
  rw [← _root_.Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.radicalIn_idealOfSet, ← hπR, hrad]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.hasNormalCrossingsOnBlowup_integralClosure_pow_of_chart {jj : ℕ} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K jj} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hsnc : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R) {T : K} (hπ : ∀ R, F.π R = _root_.Desingularization.LogRegularModels.spanIn R {T})
    {A : Subalgebra k K} (hA : _root_.Desingularization.LogRegularModels.IsAffineChart A) (hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ F.X)
    {S : Set K} (hSf : S.Finite) (hSA : S ⊆ A) (hgen : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, J R = _root_.Desingularization.LogRegularModels.spanIn R S) {d : ℕ} (hd : 0 < d)
    (hNP : ∀ a ∈ S, a ≠ 0 → _root_.Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S a = Algebra.adjoin k ((A : Set K) ∪
      (fun f => f / a ^ d) '' _root_.Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K))) (hTA : T ∈ A) :
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) (⟨T, hTA⟩ : A) := by
  intro j hj Q _
  by_cases h0 : (j : K) = 0
  · have hj0 : j = 0 := Subtype.ext h0
    have : Subsingleton (Localization.Away j) :=
      IsLocalization.subsingleton (M := Submonoid.powers j) ⟨1, by show j ^ 1 = 0; rw [pow_one, hj0]⟩
    have : Subsingleton (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim (a : Localization.Away j) b)⟩
    exact absurd (Subsingleton.elim (⊤ : Ideal (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart _ j)) Q.asIdeal) (Q.2.ne_top ∘ Eq.symm)
  have hicl : _root_.Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K) ⊆ A := fun x hx =>
    ((_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k).sub hA.2.2 (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.span_pow_subset hSA d) hx).1
  have hX : {x | ∃ a ∈ _root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d), x = (a : K) / (j : K)} =
      (fun h => 1 * h / (j : K)) '' _root_.Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K) := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.mem_integralClosure_idealOfSet_pow_iff hSA d a).1 ha, by show 1 * (a : K) / (j : K) = (a : K) / (j : K); rw [one_mul]⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨h, hicl hh⟩, (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.mem_integralClosure_idealOfSet_pow_iff hSA d ⟨h, hicl hh⟩).2 hh, by show 1 * h / (j : K) = h / (j : K); rw [one_mul]⟩
  let e := _root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartEquiv (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) h0
  let Q' : Ideal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j) :=
    Q.asIdeal.comap (e.symm : _root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A _ j →+* _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart _ j)
  have hQ' : Q'.IsPrime := Ideal.comap_isPrime _ _
  have hle : _root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j ≤ _root_.Desingularization.LogRegularModels.localizationAt (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A _ j) Q' := fun _ hx =>
    Algebra.subset_adjoin (Or.inl hx)
  let _ : Algebra (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j) (_root_.Desingularization.LogRegularModels.localizationAt (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A _ j) Q') :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsLocalization.AtPrime (_root_.Desingularization.LogRegularModels.localizationAt (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A _ j) Q') Q' := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationAtPrime_localizationAt hQ' hle
  have hT1 : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (_root_.Desingularization.LogRegularModels.localizationAt (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j) Q') := _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hQ'
  have hT2 : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf (Algebra.adjoin k ((A : Set K) ∪
      (fun h => 1 * h / (j : K)) '' _root_.Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)))
      (_root_.Desingularization.LogRegularModels.localizationAt (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j) Q') := by
    rw [← hX]; exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationOf_localizationAt hQ'
  obtain ⟨a, haS, ha0, hTa, -⟩ := _root_.Desingularization.SemistableReduction.SingularLocusIdeals.blowupIdentification (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k) A A
    (_root_.Desingularization.LogRegularModels.localizationAt (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j) Q') S 1 j d le_rfl hSf hSA hd one_ne_zero h0 hNP
    (fun h hh => by rw [one_mul]; exact hicl hh) (by rw [div_one]; exact (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.mem_integralClosure_idealOfSet_pow_iff hSA d j).1 hj) hT1 hT2
  have hnbl := (((_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).charts F.var hAX ⟨hSA, hgen⟩).2 ⟨a, haS, ha0, hTa⟩).1
  have hPt : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (_root_.Desingularization.LogRegularModels.localizationAt (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j) Q') :=
    ⟨_root_.Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S a, ((_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).blc_chart hA hSf).1, hTa⟩
  have : IsLocalRing (_root_.Desingularization.LogRegularModels.localizationAt (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j) Q') :=
    (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).loc_iff.1 hT1
  have hTch : T ∈ _root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j := Algebra.subset_adjoin (Or.inl hTA)
  have hTR : T ∈ _root_.Desingularization.LogRegularModels.localizationAt (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j) Q' := hle hTch
  have H := _root_.Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.simpleNormalCrossing_span_of_snc (_root_.Desingularization.LogRegularModels.pullback F.X F.π) _ hPt (hsnc _ hnbl) hTR (_root_.Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.pullback_eq_ideal_of_mem_normalizedBlowup hπ hnbl)
  have HM : Q'.primeCompl.map e.symm.toMonoidHom = Q.asIdeal.primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Q', Ideal.mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      exact ⟨e x, by simpa using hx, by simp⟩
  let φ := IsLocalization.ringEquivOfRingEquiv (_root_.Desingularization.LogRegularModels.localizationAt (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j) Q')
    (Localization.AtPrime Q.asIdeal) e.symm HM
  refine _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_ringEquiv φ _ _ ?_ H
  have e1 : (⟨T, hTR⟩ : _root_.Desingularization.LogRegularModels.localizationAt (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j) Q') =
      algebraMap (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.blowupChartSubalgebra A (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j) _ ⟨T, hTch⟩ := rfl
  have e2 : e.symm ⟨T, hTch⟩ = algebraMap A (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet A S ^ d)) j) ⟨T, hTA⟩ := by
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.awayLift_algebraMap h0 (⟨T, hTA⟩ : A)).symm
  rw [e1, IsLocalization.ringEquivOfRingEquiv_eq, e2]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.exists_regular_and_normalCrossings_integralClosure_pow {jj : ℕ} (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K jj) {ι : Type} [Finite ι] (Ach : ι → Subalgebra k K)
    (hch : ∀ i, _root_.Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ _root_.Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal F.X J)
    (hsnc : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R) {T : K} (hπ : ∀ R, F.π R = _root_.Desingularization.LogRegularModels.spanIn R {T})
    (hT : ∀ i, T ∈ Ach i) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ d : ℕ, 1 ≤ d → ∀ i,
      _root_.Desingularization.FunctorialResolution.FormalTubes.RegularOverParameter (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal
        (Ideal.span {a : Ach i | (a : K) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i)} ^ (d * e))) (⟨T, hT i⟩ : Ach i) ∧
      _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal
        (Ideal.span {a : Ach i | (a : K) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i)} ^ (d * e))) (⟨T, hT i⟩ : Ach i) := by
  have hex : ∀ i, ∃ (S : Set K) (d₀ : ℕ), S.Finite ∧ S ⊆ Ach i ∧ (∀ R ∈ _root_.Desingularization.LogRegularModels.spec (Ach i), J R = _root_.Desingularization.LogRegularModels.spanIn R S) ∧
      ∀ d ≥ d₀, ∀ a ∈ S, a ≠ 0 → _root_.Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ach i) S a = Algebra.adjoin k (((Ach i) : Set K) ∪ (fun f => f / a ^ d) ''
        _root_.Desingularization.LogRegularModels.integralClosureIdeal (Ach i) ((Submodule.span (Ach i) S ^ d : Submodule (Ach i) K) : Set K)) := by
    intro i
    obtain ⟨S, hSf, hSA, -, hS⟩ := hJ (Ach i) (hch i).1 (hch i).2
    obtain ⟨d₀, hd₀⟩ := _root_.Desingularization.SemistableReduction.SingularLocusIdeals.normalizedBlowupChartEqAdjoinPow (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k) (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k) (Ach i) S
      (hch i).1 hSf hSA
    exact ⟨S, d₀, hSf, hSA, hS, hd₀⟩
  choose S d₀ hSf hSA hS hd₀ using hex
  haveI := Fintype.ofFinite ι
  refine ⟨max 1 (Finset.univ.sup d₀), le_max_left _ _, fun d hd i => ?_⟩
  have hde : d₀ i ≤ d * max 1 (Finset.univ.sup d₀) :=
    ((Finset.le_sup (f := d₀) (Finset.mem_univ i)).trans (le_max_right _ _)).trans (Nat.le_mul_of_pos_left _ hd)
  have hpos : 0 < d * max 1 (Finset.univ.sup d₀) := Nat.mul_pos hd (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hsec : Ideal.span {a : Ach i | (a : K) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i)} = _root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.idealOfSet (Ach i) (S i) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      intro a ha
      have h1 : (a : K) ∈ _root_.Desingularization.LogRegularModels.spanIn (Ach i) (S i) :=
        (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).span_local.2 fun R hR => by rw [← hS i R hR]; exact ha.2 R hR
      have h2 : (a : K) ∈ Submodule.span (Ach i) (S i) ^ 1 := by rw [pow_one]; exact h1
      obtain ⟨y, hy, e⟩ := (_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.mem_span_pow_iff (hSA i) 1 _).1 h2
      rw [pow_one] at hy
      rw [show a = y from Subtype.ext e.symm]
      exact hy
    · apply Ideal.span_mono
      intro a ha
      exact ⟨a.2, fun R hR => by rw [hS i R hR]; exact Submodule.subset_span ha⟩
  rw [hsec]
  exact ⟨_root_.Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.regular_over_chart hsnc (hch i).1 (hch i).2 (hSf i) (hSA i) (hS i) hpos (hd₀ i _ hde) _,
    _root_.Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.hasNormalCrossingsOnBlowup_integralClosure_pow_of_chart hsnc hπ (hch i).1 (hch i).2 (hSf i) (hSA i) (hS i) hpos (hd₀ i _ hde) (hT i)⟩

end

end Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.NormalizedPowers
