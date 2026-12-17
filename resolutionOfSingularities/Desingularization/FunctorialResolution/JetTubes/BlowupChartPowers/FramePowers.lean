import Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.IdealPowers
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.SncBlowups.NormalizedBlowupChart
import Desingularization.SemistableReduction.SncBlowups.BlowupIdentification
import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem regular_over_chart {jj : ℕ} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K jj} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hsnc : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R) {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ F.X)
    {S : Set K} (hSf : S.Finite) (hSA : S ⊆ A) (hgen : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, J R = _root_.Desingularization.LogRegularModels.spanIn R S) {d : ℕ} (hd : 0 < d)
    (hNP : ∀ a ∈ S, a ≠ 0 → Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S a = Algebra.adjoin k ((A : Set K) ∪
      (fun f => f / a ^ d) '' _root_.Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K))) (t : A) :
    RegularOverParameter (Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (idealOfSet A S ^ d)) t := by
  classical
  have hSSP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hICP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  intro j hj Q hQ
  by_cases hj0 : (j : K) = 0
  · exfalso
    have hj0' : j = 0 := Subtype.ext hj0
    have : Subsingleton (Localization.Away j) :=
      IsLocalization.subsingleton (M := Submonoid.powers j) ⟨1, by simp [hj0']⟩
    apply Q.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, Subsingleton.elim (1 : _) 0]
    exact Q.asIdeal.zero_mem
  let I := Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (idealOfSet A S ^ d)
  set B := blowupChartSubalgebra A I j with hB
  let e := blowupChartEquiv I hj0
  set q : Ideal B := Q.asIdeal.comap (e.symm : B →+* blowupChart I j) with hq
  have hqP : q.IsPrime := Ideal.comap_isPrime _ _
  set T := _root_.Desingularization.LogRegularModels.localizationAt B q with hT
  have hBT : B ≤ T := Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.le_localizationAt B q
  let _ : Algebra B T := (Subalgebra.inclusion hBT).toRingHom.toAlgebra
  have : IsLocalization.AtPrime T q := Localizations.isLocalizationAtPrime_localizationAt hqP hBT
  have hTspec : T ∈ _root_.Desingularization.LogRegularModels.spec B := ⟨q, hqP, rfl⟩
  have hTloc := hSSP.spec_iff.1 hTspec
  have hI'A : ∀ h ∈ _root_.Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K), h ∈ A :=
    fun h hh => (IntegralClosureProperties.integralClosure_subset_radical_of_isNormal hSSP hA.2.2 (span_pow_subset hSA d) hh).1
  have hset : (fun h => 1 * h / (j : K)) '' _root_.Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)
      = {x | ∃ a ∈ I, x = (a : K) / (j : K)} := by
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨h, hI'A h hh⟩, (mem_integralClosure_idealOfSet_pow_iff hSA d _).2 hh, by simp⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, (mem_integralClosure_idealOfSet_pow_iff hSA d a).1 ha, by simp⟩
  have hloc : IsLocalizationOf (Algebra.adjoin k ((A : Set K) ∪ (fun h => 1 * h / (j : K)) '' _root_.Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K))) T := by
    rw [hset]; exact hTloc.2
  obtain ⟨a, haS, ha0, haT, -⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.blowupIdentification (k := k) hSSP hICP A A T S 1 (j : K) d le_rfl hSf hSA hd one_ne_zero hj0 hNP
    (fun h hh => by simpa using hI'A h hh) (by simpa using (mem_integralClosure_idealOfSet_pow_iff hSA d j).1 hj) hTloc.1 hloc
  have hTnb := (NormalizedBlowupChartDescription.mem_normalizedBlowup_of_mem_spec_chart hSSP hAX hgen haS ha0 haT).1
  have hsncT := hsnc T hTnb
  have : IsLocalRing T := hSSP.loc_iff.1 hTloc.1
  have hpt : IsPoint T :=
    ⟨normalizedBlowupChart A S a, ((ChartProperties.normalizedBlowupChartDescription k).blc_chart hA hSf).1, haT⟩
  have : IsRegularLocalRing T :=
    (LogCharts.SncRegularity.isRegularLocalRing_and_exists_params_of_snc hSSP (LogCharts.LogChartProperties.dimensionFormulaAtPoint k) _ T hpt hsncT).1
  exact isRegularLocalRing_of_ringEquiv e Q.asIdeal T

theorem powers_snc_of_frame {jj : ℕ} (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K jj) {ι : Type} [Finite ι] (Ach : ι → Subalgebra k K)
    (hch : ∀ i, Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ _root_.Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal F.X J)
    (hsnc : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ i (t : Ach i), RegularOverParameter (Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal
      (Ideal.span {a : Ach i | (a : K) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i)} ^ d)) t := by
  classical
  have hSSP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hICP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  have hS : ∀ i, ∃ S : Set K, S.Finite ∧ S ⊆ (Ach i : Set K) ∧ (∃ f ∈ S, f ≠ 0) ∧
      ∀ R ∈ _root_.Desingularization.LogRegularModels.spec (Ach i), J R = _root_.Desingularization.LogRegularModels.spanIn R S :=
    fun i => hJ (Ach i) (hch i).1 (hch i).2
  choose S hSf hSA hSne hgen using hS
  have hd : ∀ i, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ a ∈ S i, a ≠ 0 →
      Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Ach i) (S i) a = Algebra.adjoin k (((Ach i) : Set K) ∪
        (fun f => f / a ^ d) '' _root_.Desingularization.LogRegularModels.integralClosureIdeal (Ach i) ((Submodule.span (Ach i) (S i) ^ d : Submodule (Ach i) K) : Set K)) :=
    fun i => Desingularization.SemistableReduction.SingularLocusIdeals.normalizedBlowupChartEqAdjoinPow (k := k) hSSP hICP (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k) (Ach i) (S i) (hch i).1 (hSf i) (hSA i)
  choose d₀ hd₀ using hd
  have := Fintype.ofFinite ι
  refine ⟨1 + ∑ i, d₀ i, Nat.le_add_right 1 _, fun i t => ?_⟩
  have hdi : 1 + ∑ i, d₀ i ≥ d₀ i :=
    le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hset : {a : Ach i | (a : K) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i)} =
      ((idealOfSet (Ach i) (S i) : Ideal (Ach i)) : Set (Ach i)) := by
    ext a
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨-, ha⟩
      have h1 : (a : K) ∈ _root_.Desingularization.LogRegularModels.spanIn (Ach i) (S i) :=
        hSSP.span_local.2 (fun R hR => by rw [← hgen i R hR]; exact ha R hR)
      obtain ⟨y, hy, hya⟩ := (mem_span_pow_iff (hSA i) 1 (a : K)).1 (by rw [pow_one]; exact h1)
      rw [pow_one] at hy
      exact (Subtype.ext hya : y = a) ▸ hy
    · intro ha
      refine ⟨a.2, fun R hR => ?_⟩
      rw [hgen i R hR]
      have h1 : (a : K) ∈ _root_.Desingularization.LogRegularModels.spanIn (Ach i) (S i) := by
        have h2 := (mem_span_pow_iff (hSA i) 1 (a : K)).2 ⟨a, by rw [pow_one]; exact ha, rfl⟩
        rw [pow_one] at h2
        exact h2
      exact hSSP.span_local.1 h1 R hR
  rw [hset, Ideal.span_eq]
  exact regular_over_chart (F := F) hsnc (hch i).1 (hch i).2 (hSf i) (hSA i) (hgen i) (by omega)
    (fun a ha ha0 => hd₀ i _ hdi a ha ha0) t

end Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers
