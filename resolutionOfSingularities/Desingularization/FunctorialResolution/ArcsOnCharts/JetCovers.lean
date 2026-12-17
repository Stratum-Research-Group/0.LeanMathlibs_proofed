import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.ArcsOnCharts.CoherenceOfNorms
import Desingularization.FunctorialResolution.EquivariantResolution.TorusReduction.TorusReduction
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdeals
import Desingularization.Statements
import Desingularization.CommutativeAlgebra.FarkasWeyl
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatumSupplement
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogChartsAndTaylorMapsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparationSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ArcsOnCharts

open Desingularization.SemistableReduction.BallPresentations

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem jc_exists_div_of_mem_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime)
    {x : K} (hx : x ∈ Desingularization.LogRegularModels.localizationAt A p) :
    ∃ a s : A, s ∉ p ∧ x = (a : K) / (s : K) := by
  have hs0 : ∀ s : A, s ∉ p → (s : K) ≠ 0 := by
    intro s hs h
    apply hs
    have : s = 0 := Subtype.ext (by simpa using h)
    rw [this]
    exact p.zero_mem
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
  unfold Desingularization.LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r =>
    exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨a', s', hs', rfl⟩ := hy
    refine ⟨a * s' + a' * s, s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
    rw [div_add_div _ _ (hs0 s hs) (hs0 s' hs')]
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨a', s', hs', rfl⟩ := hy
    refine ⟨a * a', s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
    push_cast
    rw [div_mul_div_comm]

private theorem jc_smul_mem_span {A : Subalgebra k K} {S : Set K} (c : A) {z : K}
    (hz : z ∈ Submodule.span A S) : (c : K) * z ∈ Submodule.span A S := by
  have := (Submodule.span A S).smul_mem c hz
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

private theorem jc_exists_mul_mem_span {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {S : Set K}
    {x : K} (hx : x ∈ Submodule.span (Desingularization.LogRegularModels.localizationAt A p) S) :
    ∃ b : A, b ∉ p ∧ (b : K) * x ∈ Submodule.span A S := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, h1, by simpa using Submodule.subset_span hx⟩
  | zero => exact ⟨1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, hbx⟩ := hx
    obtain ⟨b', hb', hby⟩ := hy
    refine ⟨b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    have e : ((b * b' : A) : K) * (x + y) = (b' : K) * ((b : K) * x) + (b : K) * ((b' : K) * y) := by
      push_cast
      ring
    rw [e]
    exact Submodule.add_mem _ (jc_smul_mem_span b' hbx) (jc_smul_mem_span b hby)
  | smul r x _ hx =>
    obtain ⟨b, hb, hbx⟩ := hx
    obtain ⟨a, s, hs, hr⟩ := jc_exists_div_of_mem_localizationAt hp r.2
    have hs0 : (s : K) ≠ 0 := by
      intro h
      apply hs
      have : s = 0 := Subtype.ext (by simpa using h)
      rw [this]
      exact p.zero_mem
    refine ⟨s * b, fun h => (hp.mem_or_mem h).elim hs hb, ?_⟩
    have e : ((s * b : A) : K) * (r • x) = (a : K) * ((b : K) * x) := by
      rw [Subalgebra.smul_def, smul_eq_mul, hr]
      push_cast
      calc (s : K) * b * (a / s * x) = a * (b * x) * ((s : K) / s) := by ring
        _ = a * (b * x) := by rw [div_self hs0, mul_one]
    rw [e]
    exact jc_smul_mem_span a hbx

private theorem jc_mem_span_of_le {A R : Subalgebra k K} (hAR : ∀ x ∈ A, x ∈ R) {S : Set K} {x : K}
    (hx : x ∈ Submodule.span A S) : x ∈ Submodule.span R S := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have := (Submodule.span R S).smul_mem (⟨c, hAR c c.2⟩ : R) hx
    rw [Subalgebra.smul_def] at this ⊢
    exact this

private theorem jc_le_of_mem_spec {A R : Subalgebra k K}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) : ∀ x ∈ A, x ∈ R := by
  unfold Desingularization.LogRegularModels.spec at hR
  obtain ⟨p, -, rfl⟩ := hR
  intro x hx
  unfold Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem jc_exists_uniform_pow {A : Subalgebra k K} {t : K} (ht : t ∈ A) {S : Set K}
    (hloc : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, ∃ n : ℕ,
      t ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    ∃ N : ℕ, t ^ N ∈ Submodule.span A S := by
  let I : Ideal A :=
    { carrier := {u | ∃ n : ℕ, (u : K) * t ^ n ∈ Submodule.span A S}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro u v ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have e : ((u + v : A) : K) * t ^ (n + m) =
            ((⟨t, ht⟩ ^ m : A) : K) * ((u : K) * t ^ n) + ((⟨t, ht⟩ ^ n : A) : K) * ((v : K) * t ^ m) := by
          push_cast
          ring
        rw [e]
        exact Submodule.add_mem _ (jc_smul_mem_span _ hn) (jc_smul_mem_span _ hm)
      smul_mem' := by
        rintro c u ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have e : ((c • u : A) : K) * t ^ n = (c : K) * ((u : K) * t ^ n) := by
          rw [smul_eq_mul]
          push_cast
          ring
        rw [e]
        exact jc_smul_mem_span c hn }
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
    have hR : Desingularization.LogRegularModels.localizationAt A M ∈
        _root_.Desingularization.LogRegularModels.spec A := by
      unfold Desingularization.LogRegularModels.spec
      exact ⟨M, hM.isPrime, rfl⟩
    obtain ⟨n, hn⟩ := hloc _ hR
    unfold Desingularization.LogRegularModels.spanIn at hn
    obtain ⟨b, hb, hbx⟩ := jc_exists_mul_mem_span hM.isPrime hn
    exact hb (hIM (show b ∈ I from ⟨n, hbx⟩))
  have h1 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
  obtain ⟨N, hN⟩ := h1
  exact ⟨N, by simpa using hN⟩

theorem exists_uniform_power_mem_span (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) {t : K} (ht : t ∈ A)
    {S : Set K} (hloc : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, ∃ n : ℕ, t ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    ∃ N : ℕ, ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, t ^ N ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  obtain ⟨N, hN⟩ := jc_exists_uniform_pow ht hloc
  refine ⟨N, fun R hR => ?_⟩
  unfold Desingularization.LogRegularModels.spanIn
  exact jc_mem_span_of_le (jc_le_of_mem_spec hR) hN

theorem exists_parameter_pow_mem {j : ℕ} (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j) {ι : Type} [Fintype ι] (A : ι → Subalgebra k K)
    (hA : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ _root_.Desingularization.LogRegularModels.spec (A i) ⊆ F.X) (hcov : ∀ R ∈ F.X, ∃ i, R ∈ _root_.Desingularization.LogRegularModels.spec (A i)) (T : K)
    (hπ : ∀ R, F.π R = _root_.Desingularization.LogRegularModels.spanIn R {T}) (hTA : ∀ i, T ∈ A i) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hJ : F.IsAdmissibleIdeal F.X J) :
    ∃ k₀ : ℕ, ∀ R ∈ F.X, T ^ k₀ ∈ J R := by
  classical
  unfold Desingularization.LogRegularModels.TorusInvariantPair.IsAdmissibleIdeal at hJ
  obtain ⟨hcoh, -, hcos⟩ := hJ
  have key : ∀ i, ∃ N : ℕ, ∀ M, N ≤ M → ∀ R ∈ _root_.Desingularization.LogRegularModels.spec (A i),
      T ^ M ∈ J R := by
    intro i
    obtain ⟨S, -, -, -, hJS⟩ := hcoh (A i) (hA i).1 (hA i).2
    have hloc : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec (A i), ∃ n : ℕ,
        T ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
      intro R hR
      have hRX : R ∈ F.X := (hA i).2 hR
      have hTR : T ∈ Desingularization.LogRegularModels.pullback F.X F.π R := by
        unfold Desingularization.LogRegularModels.pullback Desingularization.LogRegularModels.spanIn
        refine Submodule.subset_span ⟨R, hRX, ⟨le_rfl, subset_rfl⟩, ?_⟩
        rw [hπ R]
        unfold Desingularization.LogRegularModels.spanIn
        exact Submodule.subset_span (Set.mem_singleton T)
      obtain ⟨-, n, hn⟩ := hcos R hRX hTR
      refine ⟨n, ?_⟩
      rw [hJS R hR] at hn
      unfold Desingularization.LogRegularModels.spanIn at hn ⊢
      rwa [Submodule.span_eq] at hn
    obtain ⟨N, hN⟩ := jc_exists_uniform_pow (hTA i) hloc
    refine ⟨N, fun M hM R hR => ?_⟩
    rw [hJS R hR]
    unfold Desingularization.LogRegularModels.spanIn
    apply jc_mem_span_of_le (jc_le_of_mem_spec hR)
    have e : T ^ M = ((⟨T, hTA i⟩ ^ (M - N) : A i) : K) * T ^ N := by
      push_cast
      rw [← pow_add, Nat.sub_add_cancel hM]
    rw [e]
    exact jc_smul_mem_span _ hN
  choose N hN using key
  refine ⟨∑ i, N i, fun R hR => ?_⟩
  obtain ⟨i, hi⟩ := hcov R hR
  exact hN i _ (Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i)) R hi

end

end Desingularization.FunctorialResolution.ArcsOnCharts

namespace Desingularization.FunctorialResolution

theorem jet_cover_exists : JetCoverExists.{u} := by
  unfold JetCoverExists
  intro k _ _ _ p _ _ A K _ _ _ _ Q q m _ S T6 hρ hT hE
  try unfold JetTubes.JetSetup.EquivariantResolutionData at hE
  obtain ⟨F, ι, x1, Ach, Λ, x2, ci, cj, hh, h1, h2, h3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hE
  have aff : ∀ i, Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧
      _root_.Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X := fun i => ⟨(a1 i).1, (a1 i).2.2⟩
  obtain ⟨J, hJ⟩ := EquivariantResolution.equivariant_resolution k p S.AmbientFunctionField _ _ _ _ F ι Ach Λ
    ci cj hh (S.ambientCoordinate (Sum.inr (Sum.inl ()))) h1 h2 h3 a1 a2 a3 a4 a5 a6 a7
  have hR : S.EquivariantResolvingIdeal (JetTubes.extendedGammaData S.ρ hρ S.M)
      (JetTubes.extendedCoaction S.ρ hρ S.M) F Ach ci cj hh J := hJ
  have hadm : F.IsAdmissibleIdeal F.X J := hJ.1
  have hcoh : Desingularization.LogRegularModels.IsCoherentIdeal F.X J := by
    unfold Desingularization.LogRegularModels.TorusInvariantPair.IsAdmissibleIdeal at hadm
    exact hadm.1
  obtain ⟨k₀, hk₀⟩ := ArcsOnCharts.exists_parameter_pow_mem F Ach aff a2 _ a4
    (fun i => a8 i (Sum.inr (Sum.inl ()))) J hadm
  obtain ⟨d, hd, hlift⟩ := a10.2.2 J k₀ hR hk₀
  have hl : FormalTubes.TubeChartLiftCondition S T6 Ach J k₀ d := hlift.1
  have hi : FormalTubes.TubeChartIdealCondition S T6 Ach J k₀ d := by
    unfold FormalTubes.TubeChartIdealOfLift at hT
    exact hT k A K Q q m S T6 ι Ach J k₀ d hl
  refine ⟨F, ι, Λ, x1, x2, Ach, ci, cj, hh, J, k₀, d, ?_, a4, a10.2.1⟩
  unfold JetCoverConditions
  exact ⟨h1, h2, aff, a2, a8, hR, hk₀, hd, hl, hi,
    fun hco => ArcsOnCharts.norms_coherent_of_cover S F Ach aff hco a9 J hcoh⟩

end Desingularization.FunctorialResolution
