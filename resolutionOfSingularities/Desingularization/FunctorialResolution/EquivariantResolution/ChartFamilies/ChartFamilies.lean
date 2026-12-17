import Desingularization.Functorial.FormalGroupActions.FormalGroupActions
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.ResolutionInPositiveCharacteristic
import Desingularization.SemistableReduction.StableCharts.StableChartsInAllAmbients
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.SncBlowups.StarredIdeal
import Desingularization.SemistableReduction.SeriesFamilies.RadicalSpanMonotonicity
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureCoeffs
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
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.StablePresentations
open MvPowerSeries

universe u

namespace Desingularization.FunctorialResolution.EquivariantResolution.ChartFamilies

open Desingularization.SemistableReduction.BallPresentations

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isReparam_X (R : Subalgebra k K) (N : ℕ) :
    _root_.Desingularization.SemistableReduction.BallPresentations.IsReparametrization R (fun i : Fin N => (X i : MvPowerSeries (Fin N) K)) := by
  unfold _root_.Desingularization.SemistableReduction.BallPresentations.IsReparametrization
  refine ⟨fun i => ⟨?_, constantCoeff_X i⟩, rfl, ?_⟩
  · intro d
    rw [coeff_X]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  · have h1 : (Matrix.of fun i l : Fin N => coeff (Finsupp.single (Fin.cast rfl l) 1)
        (X i : MvPowerSeries (Fin N) K)) = 1 := by
      ext i l
      simp [coeff_X, Matrix.one_apply, Finsupp.single_left_inj one_ne_zero, eq_comm]
    rw [h1, Matrix.det_one]
    exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

noncomputable def constantFamily {V : _root_.Desingularization.LogRegularModels.Model k K} {ι : Type} [Fintype ι] (A : ι → Subalgebra k K)
    (hA : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ _root_.Desingularization.LogRegularModels.spec (A i) ⊆ V) (hcov : ∀ R ∈ V, ∃ i, R ∈ _root_.Desingularization.LogRegularModels.spec (A i))
    (q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) (hq : q.IsGroupLaw ∧ ∀ i, q.IsAlgebraicOn (A i)) : _root_.Desingularization.SemistableReduction.BallPresentations.PresentationFamily V where
  ι := ι
  fin := inferInstance
  A := A
  p := fun _ => q
  chart := fun i => ⟨(hA i).1, (hA i).2, hq.2 i, hq.1⟩
  cover := hcov
  compat := fun _ _ R _ => ⟨rfl, fun m => X m, isReparam_X R q.N, fun f => by
    show q.τ f = subst (X : Fin q.N → MvPowerSeries (Fin q.N) K) (q.τ f)
    rw [subst_self]; rfl⟩

theorem eq_of_mem_constantFamily_at {V : _root_.Desingularization.LogRegularModels.Model k K} {ι : Type} [Fintype ι] {A : ι → Subalgebra k K}
    {hA : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ _root_.Desingularization.LogRegularModels.spec (A i) ⊆ V} {hcov : ∀ R ∈ V, ∃ i, R ∈ _root_.Desingularization.LogRegularModels.spec (A i)}
    {q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K} {hq : q.IsGroupLaw ∧ ∀ i, q.IsAlgebraicOn (A i)} {R : Subalgebra k K} {p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K}
    (h : p ∈ (constantFamily A hA hcov q hq).presentationsAt R) : p = q := by
  obtain ⟨i, rfl, -⟩ := h
  rfl

theorem mem_constantFamily_at {V : _root_.Desingularization.LogRegularModels.Model k K} {ι : Type} [Fintype ι] {A : ι → Subalgebra k K}
    {hA : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ _root_.Desingularization.LogRegularModels.spec (A i) ⊆ V} {hcov : ∀ R ∈ V, ∃ i, R ∈ _root_.Desingularization.LogRegularModels.spec (A i)}
    {q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K} {hq : q.IsGroupLaw ∧ ∀ i, q.IsAlgebraicOn (A i)} {R : Subalgebra k K} (hR : R ∈ V) :
    q ∈ (constantFamily A hA hcov q hq).presentationsAt R := by
  obtain ⟨i, hi⟩ := hcov R hR
  simp only [PresentationFamily.presentationsAt, Set.mem_ofPred_eq]
  exact ⟨i, rfl, R, hi,
    _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties.dominates_refl R⟩

theorem eq_of_forall₂_constantFamily {V : _root_.Desingularization.LogRegularModels.Model k K} {ι : Type} [Fintype ι] {A : ι → Subalgebra k K}
    {hA : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ _root_.Desingularization.LogRegularModels.spec (A i) ⊆ V} {hcov : ∀ R ∈ V, ∃ i, R ∈ _root_.Desingularization.LogRegularModels.spec (A i)}
    {R : Subalgebra k K} (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)) (H : ∀ q ∈ l, q.IsGroupLaw ∧ ∀ i, q.IsAlgebraicOn (A i)) (l' : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K))
    (h : List.Forall₂ (fun (m : _root_.Desingularization.SemistableReduction.BallPresentations.PresentationFamily V) p => p ∈ m.presentationsAt R) (l.pmap (constantFamily A hA hcov) H) l') : l' = l := by
  induction l generalizing l' with
  | nil =>
    simp only [List.pmap, List.forall₂_nil_left_iff] at h
    exact h
  | cons a l ih =>
    rcases l' with _ | ⟨b, l'⟩
    · simp [List.pmap] at h
    · simp only [List.pmap, List.forall₂_cons] at h
      rw [eq_of_mem_constantFamily_at h.1,
        ih (fun q hq => H q (List.mem_cons_of_mem _ hq)) l' h.2]

theorem keeps_of_mem_spec (hKp : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k) {ι : Type} {A : ι → Subalgebra k K} {q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K}
    (hq : ∀ i, q.IsAlgebraicOn (A i)) {R : Subalgebra k K} {i : ι} (hi : R ∈ _root_.Desingularization.LogRegularModels.spec (A i)) : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs q.τ R := by
  obtain ⟨p, hp, rfl⟩ := hi
  exact hKp.kloc q.τ q.id0 (hKp.kalg (hq i)).1
    (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalizationOf_localizationAt hp)

theorem coefIn_span_of_fixed (hKp : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k) {q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K} {R : Subalgebra k K} {T : K}
    (hK : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs q.τ R) (hqT : q.τ T = C T) :
    ∀ f ∈ _root_.Desingularization.LogRegularModels.spanIn R {T}, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (_root_.Desingularization.LogRegularModels.spanIn R {T}) (q.τ f) := by
  intro f hf
  refine hKp.kspan q.τ hK ?_ f hf
  intro g hg d
  rw [Set.mem_singleton_iff.mp hg, hqT, coeff_C]
  split_ifs
  · exact Submodule.subset_span (Set.mem_singleton T)
  · exact (Submodule.span _ _).zero_mem

theorem pull_eq_span_of_principal {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {T : K} (hπ : ∀ R, π R = _root_.Desingularization.LogRegularModels.spanIn R {T}) {R : Subalgebra k K}
    (hR : R ∈ X) : _root_.Desingularization.LogRegularModels.pullback X π R = _root_.Desingularization.LogRegularModels.spanIn R {T} := by
  have key : Submodule.span R {f | ∃ R' ∈ X, _root_.Desingularization.LogRegularModels.Dominates R R' ∧ f ∈ π R'} =
      Submodule.span R {T} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro f ⟨R', -, ⟨hle, -⟩, hf⟩
      rw [hπ R'] at hf
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
      exact Submodule.mem_span_singleton.mpr ⟨⟨a, hle a.2⟩, by simp [Subalgebra.smul_def]⟩
    · apply Submodule.span_mono
      intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      refine ⟨R, hR,
        _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties.dominates_refl R, ?_⟩
      rw [hπ R]
      exact Submodule.subset_span (Set.mem_singleton T)
  show _root_.Desingularization.LogRegularModels.spanIn R _ = _root_.Desingularization.LogRegularModels.spanIn R {T}
  unfold _root_.Desingularization.LogRegularModels.spanIn
  rw [key]

private theorem commutes_mono {R R' : Subalgebra k K} (hRR' : R ≤ R')
    {p q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K}
    (h : _root_.Desingularization.SemistableReduction.BallPresentations.Commutes R p q) :
    _root_.Desingularization.SemistableReduction.BallPresentations.Commutes R' p q := by
  unfold _root_.Desingularization.SemistableReduction.BallPresentations.Commutes at h ⊢
  obtain ⟨g, h1, h2, h3⟩ := h
  refine ⟨g, fun i => ⟨?_, (h1 i).2⟩, h2, h3⟩
  intro d
  exact hRR' ((h1 i).1 d)

private theorem spanIn_subset_integralClosureIdeal (R : Subalgebra k K) (I : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R I ⊆ _root_.Desingularization.LogRegularModels.integralClosureIdeal R I := by
  intro f hf
  unfold _root_.Desingularization.LogRegularModels.integralClosureIdeal
  refine Set.mem_ofPred.mpr ⟨1, fun i => if i = 1 then -f else 0, one_pos, fun i => ?_, ?_⟩
  · show (if i = 1 then -f else 0) ∈ _
    split_ifs with h
    · subst h
      rw [pow_one]
      exact neg_mem hf
    · exact zero_mem _
  · simp

theorem exists_presentationChain {j} (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K j) {ι : Type} [Fintype ι] (A : ι → Subalgebra k K)
    (hA : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ _root_.Desingularization.LogRegularModels.spec (A i) ⊆ F.X) (hcov : ∀ R ∈ F.X, ∃ i, R ∈ _root_.Desingularization.LogRegularModels.spec (A i)) (T : K)
    (hπ : ∀ R, F.π R = _root_.Desingularization.LogRegularModels.spanIn R {T}) (tor : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) (htor : _root_.Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation F.G tor) (blk later : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K))
    (hKp : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k) (hIc : Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k)
    (hq : ∀ q ∈ blk ++ later, q.T = 0 ∧ q.IsGroupLaw ∧ (∀ i, q.IsAlgebraicOn (A i)) ∧ q.τ T = C T ∧ _root_.Desingularization.SemistableReduction.BallPresentations.Commutes ⊥ tor q)
    (habs : ∀ p ∈ tor :: blk, _root_.Desingularization.SemistableReduction.BallPresentations.WordAbsorbs (tor :: blk) p)
    (hlat : later.Pairwise (_root_.Desingularization.SemistableReduction.BallPresentations.Commutes ⊥)) (hbl : ∀ q ∈ blk, ∀ q' ∈ later, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes ⊥ q q') :
    ∃ c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X, c.tor = tor ∧ (∀ m ∈ c.M, ∀ R, ∀ p ∈ m.presentationsAt R, p ∈ blk ++ later) ∧
      ∀ q ∈ blk ++ later, ∀ R ∈ F.X, ∃ m ∈ c.M, q ∈ m.presentationsAt R := by
  have HG : ∀ q ∈ blk ++ later, q.IsGroupLaw ∧ ∀ i, q.IsAlgebraicOn (A i) :=
    fun q h => ⟨(hq q h).2.1, (hq q h).2.2.1⟩
  have H1 : ∀ q ∈ blk, q.IsGroupLaw ∧ ∀ i, q.IsAlgebraicOn (A i) :=
    fun q h => HG q (List.mem_append_left _ h)
  have H2 : ∀ q ∈ later, q.IsGroupLaw ∧ ∀ i, q.IsAlgebraicOn (A i) :=
    fun q h => HG q (List.mem_append_right _ h)
  have memM : ∀ m ∈ blk.pmap (constantFamily A hA hcov) H1 ++ later.pmap (constantFamily A hA hcov) H2,
      ∃ q, ∃ hqm : q ∈ blk ++ later, m = constantFamily A hA hcov q (HG q hqm) := by
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨q, hqm, rfl⟩ := List.mem_pmap.mp hm
      exact ⟨q, List.mem_append_left _ hqm, rfl⟩
    · obtain ⟨q, hqm, rfl⟩ := List.mem_pmap.mp hm
      exact ⟨q, List.mem_append_right _ hqm, rfl⟩
  have hlen : (blk.pmap (constantFamily A hA hcov) H1).length = blk.length := List.length_pmap
  refine ⟨_root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain.mk
    tor htor (blk.pmap (constantFamily A hA hcov) H1 ++ later.pmap (constantFamily A hA hcov) H2)
    ?πst ?rad ?commT blk.length ?ble ?comm ?commB ?abs ?unit, rfl, ?inM, ?hasM⟩
  case πst =>
    intro m hm R hR p hp f hf
    obtain ⟨q, hqm, rfl⟩ := memM m hm
    rw [eq_of_mem_constantFamily_at hp]
    rw [pull_eq_span_of_principal hπ hR] at hf ⊢
    obtain ⟨i, hi⟩ := hcov R hR
    have hK := keeps_of_mem_spec hKp (fun i => (hq q hqm).2.2.1 i) hi
    have hc := coefIn_span_of_fixed hKp hK (hq q hqm).2.2.2.1 f hf
    intro d
    exact spanIn_subset_integralClosureIdeal R _ (Submodule.subset_span (hc d))
  case rad =>
    intro m hm i
    obtain ⟨q, hqm, rfl⟩ := memM m hm
    exact Or.inl (hq q hqm).1
  case commT =>
    intro m hm R hR p hp
    obtain ⟨q, hqm, rfl⟩ := memM m hm
    rw [eq_of_mem_constantFamily_at hp]
    exact commutes_mono bot_le (hq q hqm).2.2.2.2
  case ble =>
    simp
  case comm =>
    show List.Pairwise _ (List.drop blk.length _)
    rw [List.drop_left' hlen, List.pairwise_pmap]
    refine hlat.imp ?_
    intro a b hab ha hb R hR p hp p' hp'
    rw [eq_of_mem_constantFamily_at hp, eq_of_mem_constantFamily_at hp']
    exact commutes_mono bot_le hab
  case commB =>
    show ∀ m ∈ List.take blk.length _, ∀ m' ∈ List.drop blk.length _, _
    rw [List.take_left' hlen, List.drop_left' hlen]
    intro m hm m' hm' R hR p hp p' hp'
    obtain ⟨q, hqm, rfl⟩ := List.mem_pmap.mp hm
    obtain ⟨q', hqm', rfl⟩ := List.mem_pmap.mp hm'
    rw [eq_of_mem_constantFamily_at hp, eq_of_mem_constantFamily_at hp']
    exact commutes_mono bot_le (hbl q hqm q' hqm')
  case abs =>
    intro _ R hR l' hl' p hp
    rw [List.take_left' hlen] at hl'
    rw [eq_of_forall₂_constantFamily blk H1 l' hl'] at hp ⊢
    exact habs p hp
  case unit =>
    intro m hm R hR p hp hu
    obtain ⟨q, hqm, rfl⟩ := memM m hm
    rw [eq_of_mem_constantFamily_at hp] at hu
    obtain ⟨-, hne, -⟩ := hu
    exact (hne (hq q hqm).1).elim
  case inM =>
    intro m hm R p hp
    obtain ⟨q, hqm, rfl⟩ := memM m hm
    rw [eq_of_mem_constantFamily_at hp]
    exact hqm
  case hasM =>
    intro q hqm R hR
    rcases List.mem_append.mp hqm with h | h
    · exact ⟨constantFamily A hA hcov q (H1 q h),
        List.mem_append_left _ (List.mem_pmap_of_mem h), mem_constantFamily_at hR⟩
    · exact ⟨constantFamily A hA hcov q (H2 q h),
        List.mem_append_right _ (List.mem_pmap_of_mem h), mem_constantFamily_at hR⟩

end

end Desingularization.FunctorialResolution.EquivariantResolution.ChartFamilies
