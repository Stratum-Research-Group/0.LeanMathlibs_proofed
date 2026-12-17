import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosureIdeal
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover.FrameVariables
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.BaseChangeOfCharts
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.IdealMembershipFromNormBounds
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.IteratedLocalizations
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.NormBoundIdeals
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.RegularityOverChartCovers
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.SupremumNorms
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.ValuativeBounds
import Desingularization.FunctorialResolution.SncCharts.ChartTransfer.RingEquivalences
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.SncCharts.SmoothBaseChange.SmoothBaseChange
namespace Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.OpenCoverLocality
universe u

section

noncomputable section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.simpleNormalCrossing_atPrime_of_away {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (u : R) [IsLocalization.Away u A]
    (P : Ideal A) [P.IsPrime] (Q1 : Ideal R) [Q1.IsPrime] (h1 : P.comap (algebraMap R A) = Q1) (x : R)
    (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime P) (Ideal.span {algebraMap A (Localization.AtPrime P) (algebraMap R A x)})
      Fin.elim0) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q1) (Ideal.span {algebraMap R (Localization.AtPrime Q1) x}) Fin.elim0 := by
  subst h1
  have e1 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers u)
    (Localization.AtPrime P) P
  let E := IsLocalization.algEquiv (P.comap (algebraMap R A)).primeCompl
    (Localization.AtPrime (P.comap (algebraMap R A))) (Localization.AtPrime P)
  refine _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_ringEquiv E.symm.toRingEquiv _ _ ?_ h
  show E.symm _ = _
  rw [AlgEquiv.symm_apply_eq, ← IsScalarTower.algebraMap_apply]
  exact (E.commutes x).symm

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.hasNormalCrossingsOnBlowup_of_cover {B : Type u} [CommRing B] (J : Ideal B) (T : B) {n : ℕ} (s : Fin n → B)
    (hcov : Ideal.span (Set.range s) ⊔ Ideal.span {T} = ⊤)
    (h : ∀ m, _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup (J.map (algebraMap B (Localization.Away (s m))))
      (algebraMap B (Localization.Away (s m)) T)) : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup J T := by
  intro j hj Q hTQ
  set q := Q.asIdeal.comap (algebraMap B (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j))
  have hTq : T ∈ q := hTQ
  obtain ⟨m, hm⟩ : ∃ m, s m ∉ q := by
    by_contra hcon
    push Not at hcon
    have : Ideal.span (Set.range s) ⊔ Ideal.span {T} ≤ q :=
      sup_le (Ideal.span_le.2 (by rintro _ ⟨m, rfl⟩; exact hcon m)) (Ideal.span_le.2 (by simpa using hTq))
    rw [hcov] at this
    exact (Ideal.comap_ne_top _ Q.2.ne_top) (top_le_iff.1 this)
  letI := _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.awayAwayAlgebra j (s m)
  haveI := _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.isScalarTower_away_away j (s m)
  letI := _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.blowupChartAwayAlgebra J j (s m)
  haveI := _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.isLocalization_blowupChart_away J j (s m)
  have disj : Disjoint (Submonoid.powers (algebraMap B (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) (s m)) : Set (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j)) Q.asIdeal :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hm
  have hQ' : (Q.asIdeal.map (algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap B (Localization.Away (s m))))
      (algebraMap B (Localization.Away (s m)) j)))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ _ Q.asIdeal Q.2 disj
  have hcomap := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (algebraMap B (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) (s m)))
    (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap B (Localization.Away (s m)))) (algebraMap B (Localization.Away (s m)) j)) Q.2 disj
  have e : algebraMap (Localization.Away (s m)) (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap B (Localization.Away (s m))))
      (algebraMap B (Localization.Away (s m)) j)) (algebraMap B (Localization.Away (s m)) T) =
      algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap B (Localization.Away (s m))))
        (algebraMap B (Localization.Away (s m)) j)) (algebraMap B (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) T) := by
    apply Subtype.ext
    rw [_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.blowupChartAwayAlgebra_val, _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.chartMap_algebraMap, Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply]
  have hT' : algebraMap (Localization.Away (s m)) (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap B (Localization.Away (s m))))
      (algebraMap B (Localization.Away (s m)) j)) (algebraMap B (Localization.Away (s m)) T) ∈
      Q.asIdeal.map (algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap B (Localization.Away (s m))))
        (algebraMap B (Localization.Away (s m)) j))) := by
    rw [e]; exact Ideal.mem_map_of_mem _ hTQ
  have hsnc := h m (algebraMap B (Localization.Away (s m)) j) (Ideal.mem_map_of_mem _ hj) ⟨_, hQ'⟩ hT'
  rw [e] at hsnc
  exact _root_.Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.simpleNormalCrossing_atPrime_of_away (algebraMap B (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) (s m)) _ Q.asIdeal hcomap _ hsnc

variable {k KY : Type u} [Field k] [Field KY] [Algebra k KY] {ι V : Type} {Ach : ι → Subalgebra k KY}
  {co : V → KY} {hco : ∀ i v, co v ∈ Ach i} {vT : V} {B : Type u} [CommRing B] [Algebra k B] {T : B}
  [IsDomain B] [IsIntegrallyClosed B]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.regular_and_normalCrossings_blowupIdeal_of_coherent [PerfectField k] (C : _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover Ach co hco vT B T) (hT0 : T ≠ 0)
    (hft : ∀ i, Algebra.FiniteType k (Ach i)) (I : ∀ i, Ideal (Ach i)) (d' k₀ : ℕ)
    (hTk : ∀ i, (⟨co vT, hco i vT⟩ : Ach i) ^ k₀ ∈ I i)
    (hCoh : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (i i' : ι) (y : Ach i →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
      (y' : Ach i' →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), (∀ v, y ⟨_, hco i v⟩ = y' ⟨_, hco i' v⟩) → 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (y ⟨_, hco i vT⟩) →
      _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (y ⟨_, hco i vT⟩) < 1 → _root_.Desingularization.FunctorialResolution.setNorm y (I i : Set (Ach i)) = _root_.Desingularization.FunctorialResolution.setNorm y' (I i' : Set (Ach i')))
    (hPow : ∀ i, _root_.Desingularization.FunctorialResolution.FormalTubes.RegularOverParameter (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.integralClosurePowIdeal I d' i) (⟨co vT, hco i vT⟩ : Ach i))
    (hSnc : ∀ i, _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.integralClosurePowIdeal I d' i) (⟨co vT, hco i vT⟩ : Ach i)) :
    _root_.Desingularization.FunctorialResolution.FormalTubes.RegularOverParameter (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.normBoundIdeal C I d') T ∧ _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.normBoundIdeal C I d') T := by
  refine ⟨_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.regularOver_of_cover _ T C.denominator C.span_eq_top fun m => ?_, _root_.Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.hasNormalCrossingsOnBlowup_of_cover _ T C.denominator C.span_eq_top fun m => ?_⟩
  · rw [_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.map_normBoundIdeal_eq C hT0 hft I d' k₀ hTk hCoh m]
    letI : Algebra (Ach (C.chartIndex m)) (Localization.Away (C.denominator m)) := (C.chartMap m).toRingHom.toAlgebra
    haveI : IsScalarTower k (Ach (C.chartIndex m)) (Localization.Away (C.denominator m)) :=
      IsScalarTower.of_algebraMap_eq (fun c => ((C.chartMap m).commutes c).symm)
    haveI : Algebra.Smooth (Ach (C.chartIndex m)) (Localization.Away (C.denominator m)) := C.smooth m
    haveI := hft (C.chartIndex m)
    have h := _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.regularOver_of_smooth (k := k) (A := Ach (C.chartIndex m)) (B := Localization.Away (C.denominator m)) (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.integralClosurePowIdeal I d' (C.chartIndex m))
      _ (hPow (C.chartIndex m))
    have hT : algebraMap (Ach (C.chartIndex m)) (Localization.Away (C.denominator m)) ⟨co vT, hco (C.chartIndex m) vT⟩ =
        algebraMap B (Localization.Away (C.denominator m)) T := C.chartMap_parameter m
    rw [hT] at h
    exact h
  · rw [_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.map_normBoundIdeal_eq C hT0 hft I d' k₀ hTk hCoh m]
    letI : Algebra (Ach (C.chartIndex m)) (Localization.Away (C.denominator m)) := (C.chartMap m).toRingHom.toAlgebra
    haveI : Algebra.Smooth (Ach (C.chartIndex m)) (Localization.Away (C.denominator m)) := C.smooth m
    haveI := hft (C.chartIndex m)
    haveI : IsNoetherianRing (Ach (C.chartIndex m)) := Algebra.FiniteType.isNoetherianRing k _
    have h := _root_.Desingularization.FunctorialResolution.SncCharts.SmoothBaseChange.hasNormalCrossingsOnBlowup_map_of_smooth (A := Ach (C.chartIndex m)) (B := Localization.Away (C.denominator m))
      (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.integralClosurePowIdeal I d' (C.chartIndex m)) _ (hSnc (C.chartIndex m))
    have hT : algebraMap (Ach (C.chartIndex m)) (Localization.Away (C.denominator m)) ⟨co vT, hco (C.chartIndex m) vT⟩ =
        algebraMap B (Localization.Away (C.denominator m)) T := C.chartMap_parameter m
    rw [hT] at h
    exact h

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.chartValue_mul (C : _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover Ach co hco vT B T) (I : ∀ i, Ideal (Ach i)) (d e : ℕ) {κ : Type u} [Field κ]
    [Algebra k κ] (ξ : B →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (m : Fin C.size) (hm : IsUnit (ξ (C.denominator m))) :
    _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.chartNormBound C I (d * e) ξ m hm = _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.chartNormBound C I d ξ m hm ^ e := by
  unfold _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.chartNormBound _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.integralClosurePowIdeal
  rw [_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.supNorm_integralClosure, _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.supNorm_pow, _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.supNorm_integralClosure, _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.supNorm_pow, pow_mul]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.pow_mem_blowupIdeal (C : _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover Ach co hco vT B T) (I : ∀ i, Ideal (Ach i)) (d e : ℕ) (JB' : Ideal B)
    (hfun : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ ξ : B →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ, 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (ξ T) →
      _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (ξ T) < 1 → ∀ m (hm : IsUnit (ξ (C.denominator m))), _root_.Desingularization.FunctorialResolution.setNorm ξ (JB' : Set B) = _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.chartNormBound C I d ξ m hm)
    (x : B) (hx : x ∈ JB') : x ^ e ∈ _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.normBoundIdeal C I (d * e) := by
  intro κ _ _ hκ ξ h0 h1 m hm
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.chartValue_mul, _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.norm_eval_pow, ← hfun κ hκ ξ h0 h1 m hm]
  exact pow_le_pow_left₀ (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnNorm.hahnNorm_nonneg _) (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.le_supNorm ξ hx) e

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.blowupIdeal_le_integralClosure_pow [Algebra.FiniteType k B] (C : _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover Ach co hco vT B T) (hT0 : T ≠ 0)
    (I : ∀ i, Ideal (Ach i)) (d e k₀ : ℕ) (JB' : Ideal B) (hJ : T ^ (k₀ * d) ∈ JB')
    (hfun : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ ξ : B →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ, 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (ξ T) →
      _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (ξ T) < 1 → ∀ m (hm : IsUnit (ξ (C.denominator m))), _root_.Desingularization.FunctorialResolution.setNorm ξ (JB' : Set B) = _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.chartNormBound C I d ξ m hm) :
    _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.normBoundIdeal C I (d * e) ≤ _root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (JB' ^ e) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  intro x hx
  refine _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.mem_of_valuative_bound (k := k) T (_root_.Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (JB' ^ e)) (mem_nonZeroDivisors_of_ne_zero hT0)
    (m := k₀ * d * e) ?_ (fun y hy => _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.integralClosure_integralClosureIdeal_subset _ hy) x ?_
  · rw [pow_mul]
    exact _root_.Desingularization.FunctorialResolution.IntegralClosurePowers.le_integralClosureIdeal _ (Ideal.pow_mem_pow hJ e)
  · intro κ _ _ hκ ξ h0 h1
    obtain ⟨m, hm⟩ := _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.exists_isUnit_of_cover C.denominator T C.span_eq_top ξ h1
    rw [_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.supNorm_integralClosure, _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.supNorm_pow, hfun κ hκ ξ h0 h1 m hm, ← _root_.Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.chartValue_mul]
    exact hx κ hκ ξ h0 h1 m hm

end

end

end Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.OpenCoverLocality
