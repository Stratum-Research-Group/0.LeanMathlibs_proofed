import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussNormBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBoundedProduct
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalMonomialGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.MonomialBoundPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.StratumLocalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
universe u

variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {ee mt : ℕ} {sb : Fin ee → k} {tb : Fin mt → k} {ph : k →+* k}

theorem residueChar_eq (hD : FrobeniusLiftBase k p κ red sb tb ph) {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j) :
    F.p = p := by
  by_contra hne
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes F.p_prime Fact.out).2 hne)
  refine (IsLocalRing.maximalIdeal.isMaximal k).ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have h1 : (1 : k) = (a : k) * F.p + (b : k) * p := by
    exact_mod_cast (congrArg (Int.cast : ℤ → k) hab).symm
  rw [h1]
  exact add_mem (Ideal.mul_mem_left _ _ F.p_nonunit) (Ideal.mul_mem_left _ _ hD.p_mem_maximalIdeal)

theorem existsPointRealizingMonomialBound_of_frobeniusLiftBase (hD : FrobeniusLiftBase k p κ red sb tb ph) (hFN : FiniteNormalization k) (hE : LogRegularToricCharts.ExistsToricChartOfPrincipal k)
    (hMoF : LogRegularToricCharts.ToricChartMonomialProperties k) (hGaF : LogRegularToricCharts.ToricChartGaussNormSupermultiplicative k) : ExistsPointRealizingMonomialBound k tb := by
  intro K _ _ _ j F hsc W R w hW hRW hgood hprin hwL hwR
  have := hD.isDomain
  have := hD.noeth
  have := hD.charZero
  have hB := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hD
  have hV := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties k hD
  have hM := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties k hD hFN
  have hP := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hD
  obtain ⟨C⟩ := hgood
  obtain ⟨g, hg⟩ := hprin
  have hmv := hM.var hW
  have hWvar : IsNormalVariety W := hmv.1
  have hover : LiesOver W F.X := hmv.2.2.1.1
  have hπW : IsCoherentIdeal W (pullback F.X F.π) := hmv.2.2.2.1.1
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_of_mem hWvar hRW
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  have hAR : A ≤ R := le_of_mem_spec hRA
  have hF : IsFractionField R := (hB.pt hpt).2.2.1
  have huniq : ∀ {u : LocalSeminorm k K} {R₁ R₂ : Subalgebra k K}, R₁ ∈ W → R₂ ∈ W → u.IsCentredAt R₁ → u.IsCentredAt R₂ → R₁ = R₂ :=
    fun h1 h2 c1 c2 => hP.cen_uniq hWvar h1 h2 c1 c2
  have hπR : pullback F.X F.π R ⊆ R := MinimalExponents.pullback_subset F.var F.idl R
  have hgR' : g ∈ pullback F.X F.π R := by rw [hg]; exact subset_spanIn R _ (Set.mem_singleton g)
  have hgR : g ∈ R := hπR hgR'
  have hnorm : ∀ u : LocalSeminorm k K, ∀ R₁ ∈ W, u.IsCentredAt R₁ → idealNorm F.X F.π u = idealNorm W (pullback F.X F.π) u :=
    fun u R₁ h1 hc1 => (hP.norm_pull F.var hWvar hover F.idl ⟨R₁, h1, hc1⟩).symm
  have hwg : idealNorm W (pullback F.X F.π) w = w.v g := by
    rw [idealNorm_eq_sSup (fun R₀ h c => huniq h hRW c hwR) hRW hwR]
    apply IsGreatest.csSup_eq
    refine ⟨⟨g, hgR', rfl⟩, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    rw [hg] at hf
    obtain ⟨c, hcR, rfl⟩ := mem_spanIn_singleton_iff.1 hf
    rw [w.mul c (hwR.1 hcR) g (hwR.1 hgR)]
    calc w.v c * w.v g ≤ 1 * w.v g := mul_le_mul_of_nonneg_right (hwR.2 c hcR).1 (w.nonneg g)
      _ = w.v g := one_mul _
  have hwg1 : w.v g = Real.exp (-1) := by rw [← hwg, ← hnorm w R hRW hwR]; exact hwL.2
  have hgpos : 0 < w.v g := by rw [hwg1]; exact Real.exp_pos _
  have hgMono : g ∈ boundaryMonoid (pullback F.X F.π) R := by
    refine ⟨hgR, fun h => ?_, fun f hf => ⟨hπR hf, 1, by rw [pow_one]; rw [hg] at hf; exact hf⟩⟩
    rw [h, toFun_zero] at hwg1
    exact (Real.exp_pos _).ne' hwg1.symm
  have h1π : (1 : K) ∉ pullback F.X F.π R := fun h => by
    rw [hg] at h
    obtain ⟨c, hcR, hc⟩ := mem_spanIn_singleton_iff.1 h
    have h1 := w.mul c (hwR.1 hcR) g (hwR.1 hgR)
    rw [← hc, w.one, hwg1] at h1
    have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    nlinarith [(hwR.2 c hcR).1, w.nonneg c, Real.exp_pos (-1 : ℝ)]
  have hp : F.p = p := residueChar_eq hD F
  obtain ⟨Sg, hSgf, hSgA, -, hSg⟩ := hπW A hA hAW
  have hpu : ¬ IsUnit (p : k) := hp ▸ F.p_nonunit
  obtain ⟨s₁, hs₁A, hs₁U, α, ⟨Tc, -⟩, -⟩ := hE p κ red ee mt sb tb ph hD K _ A R Sg hpu hA hRA hSgf ⟨hSgA, hSg⟩
    (fun R' h => by
      obtain ⟨R1, hR1, hd⟩ := hover R' (hAW h)
      exact Submodule.subset_span ⟨R1, hR1, hd, hp ▸ F.pπ R1 hR1⟩)
    (fun R' h i => by
      obtain ⟨R1, hR1, hd⟩ := hover R' (hAW h)
      exact Submodule.subset_span ⟨R1, hR1, hd, hsc R1 hR1 i⟩) h1π ⟨g, hg⟩ C
  have hRA2 : R ∈ spec (away A s₁) := by
    rw [(hB.away_chart hA hs₁A hs₁U.2.1).2]; exact ⟨hRA, hs₁U⟩
  have hMo := hMoF p κ red ee mt sb tb ph hD K _ C.Q C.e α hpu Tc R hRA2
  have hGa := hGaF p κ red ee mt sb tb ph hD K _ C.Q C.e α hpu Tc R hRA2
  have hRF : HasMonomialExpansions R C.Q C.e := ⟨fun q hq => unitMonomial_mem_of_mem_monoid C hq, hMo.1, hMo.2.2.2.1, hMo.2.2.2.2.2, hGa⟩
  have hWf := isMonomialWeight_toFun_unitMonomial C hwR (fun q hq => toFun_unitMonomial_pos C hπR hwR hgR' hgpos hq)
  have hN := isNonarchimedeanNormOn_gaussNorm hRF hWf
  have hR'A := localizationAtNormLtOne_mem_spec hN hAR
  have hR'W : localizationAtNormLtOne hN A hAR ∈ W := hAW hR'A
  have hRR' : R ≤ localizationAtNormLtOne hN A hAR := le_localizationAtNormLtOne hN hRA hAR
  have hw'c : (pointOfNorm hN hF).IsCentredAt (localizationAtNormLtOne hN A hAR) := pointOfNorm_isCentredAt hN hF hAR
  have hw'R : ∀ a ∈ R, (pointOfNorm hN hF).v a = gaussNorm hRF (fun q => w.v (unitMonomial C.e q)) a :=
    fun a ha => pointOfNorm_toFun_of_mem hN hF ha
  have hagree : ∀ m ∈ boundaryMonoid (pullback F.X F.π) R, (pointOfNorm hN hF).v m = w.v m := fun m hm => by
    rw [hw'R m hm.1]; exact gaussNorm_eq_toFun_of_mem_boundaryMonoid C hRF hwR hWf hm
  obtain ⟨Sπ, -, hSπA, -, hSπ⟩ := hπW A hA hAW
  have hw'g : idealNorm W (pullback F.X F.π) (pointOfNorm hN hF) = (pointOfNorm hN hF).v g := by
    rw [idealNorm_eq_sSup (fun R₀ h c => huniq h hR'W c hw'c) hR'W hw'c]
    apply IsGreatest.csSup_eq
    refine ⟨⟨g, ?_, rfl⟩, ?_⟩
    · rw [hSπ _ hR'A]; rw [hSπ R hRA] at hgR'; exact spanIn_subset_spanIn_of_le hRR' _ hgR'
    · rintro _ ⟨f, hf, rfl⟩
      rw [hSπ _ hR'A] at hf
      refine toFun_le_of_mem_spanIn hw'c (fun s hs => le_of_mem_spec hR'A (hSπA hs)) ((pointOfNorm hN hF).nonneg g)
        (fun s hs => ?_) f hf
      have hsR : s ∈ pullback F.X F.π R := by rw [hSπ R hRA]; exact subset_spanIn R _ hs
      rw [hg] at hsR
      obtain ⟨c, hcR, rfl⟩ := mem_spanIn_singleton_iff.1 hsR
      rw [(pointOfNorm hN hF).mul c Algebra.mem_top g Algebra.mem_top, hw'R c hcR]
      calc gaussNorm hRF _ c * (pointOfNorm hN hF).v g ≤ 1 * (pointOfNorm hN hF).v g :=
            mul_le_mul_of_nonneg_right (hN.le_one c hcR) ((pointOfNorm hN hF).nonneg g)
        _ = (pointOfNorm hN hF).v g := one_mul _
  have hw'tubeX : pointOfNorm hN hF ∈ F.tube F.X := by
    have ht : pointOfNorm hN hF ∈ F.tube W :=
      ⟨hV.top F.var, one_mem_idealSheaf_top F.var F.idl (hV.top F.var), _, hR'W, hw'c⟩
    rw [hmv.2.2.2.2.1] at ht
    exact ht
  have hw'L : pointOfNorm hN hF ∈ F.normSphere :=
    ⟨hw'tubeX, by rw [hnorm _ _ hR'W hw'c, hw'g, hagree g hgMono, hwg1]⟩
  refine ⟨pointOfNorm hN hF, hw'L, fun J hJ => ?_⟩
  have hPJ : IsCoherentIdeal W (pullback F.X J) :=
    (hM.pullbackIdealQuasiCoherent K j F W W J hW ⟨subset_refl _, fun R0 h0 => exists_isNormalAffineChart_of_mem hWvar h0⟩ hJ).1
  obtain ⟨S, -, hSA, ⟨f0, hf0S, hf00⟩, hS⟩ := hPJ A hA hAW
  have hJR' : pullback F.X J (localizationAtNormLtOne hN A hAR) = spanIn _ S := hS _ hR'A
  have hJR : pullback F.X J R = spanIn R S := hS R hRA
  have hSR : S ⊆ R := fun s hs => hAR (hSA hs)
  have hinorm : idealNorm F.X J (pointOfNorm hN hF) = sSup ((pointOfNorm hN hF).v '' pullback F.X J (localizationAtNormLtOne hN A hAR)) := by
    rw [← hP.norm_pull F.var hWvar hover hJ.1 ⟨_, hR'W, hw'c⟩,
      idealNorm_eq_sSup (fun R₀ h c => huniq h hR'W c hw'c) hR'W hw'c]
  have hf0R : f0 ∈ pullback F.X J R := by rw [hJR]; exact subset_spanIn R S hf0S
  refine ⟨fun T c hT hJT hTc => ?_, ?_⟩
  · obtain ⟨t, ht⟩ : T.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      have h0 := hJT hf0R
      unfold spanIn at h0
      rw [Finset.coe_empty, Submodule.span_empty, SetLike.mem_coe, Submodule.mem_bot] at h0
      exact hf00 h0
    have hc0 : 0 ≤ c := (w.nonneg t).trans (hTc t ht)
    have hsN : ∀ s ∈ S, gaussNorm hRF (fun q => w.v (unitMonomial C.e q)) s ≤ c := fun s hs =>
      isNonarchimedeanNormOn_le_of_mem_spanIn hN (fun t ht => (hT ht).1) hc0
        (fun t ht => by rw [gaussNorm_eq_toFun_of_mem_boundaryMonoid C hRF hwR hWf (hT ht)]; exact hTc t ht) s
        (hJT (by rw [hJR]; exact subset_spanIn R S hs))
    rw [hinorm, hJR']
    refine csSup_le ⟨_, ⟨0, zero_mem_spanIn _ _, rfl⟩⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact toFun_le_of_mem_spanIn hw'c (fun s hs => hRR' (hSR hs)) hc0
      (fun s hs => by rw [hw'R s (hSR hs)]; exact hsN s hs) f hf
  · have hJsubR : pullback F.X J R ⊆ R := by rw [hJR]; exact MonomialHull.spanIn_subset_of_subset hSR
    have hbdd : BddAbove ((pointOfNorm hN hF).v '' pullback F.X J (localizationAtNormLtOne hN A hAR)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      rw [hJR'] at hf
      exact (hw'c.2 f (Set.mem_of_subset_of_mem
        (MonomialHull.spanIn_subset_of_subset (fun s hs => hRR' (hSR hs))) hf)).1
    choose! sx hx hsx using hRF.exp
    obtain ⟨TA, hTAm, hAs, -, hTAe⟩ := exists_finset_monomials_subset_spanIn (MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hpt)
      (fun q hq => unitMonomial_mem_boundaryMonoid C hπR hq) sx hx hsx hJsubR ⟨f0, hf0R, hf00⟩
    refine ⟨TA, hTAm, hAs, fun m hm => ?_⟩
    obtain ⟨f, hf, hf0, q, hq, rfl⟩ := hTAe m hm
    obtain ⟨hEf, hfe⟩ := hsx f (hJsubR hf) hf0
    have h1 : w.v (unitMonomial C.e q) ≤ gaussNorm hRF (fun q => w.v (unitMonomial C.e q)) f := by
      have h2 := le_gaussNorm_of_isReducedMonomialExpansion hRF hWf hEf (by rw [← hfe]; exact hf0) hq
      rwa [← hfe] at h2
    have hfR' : f ∈ pullback F.X J (localizationAtNormLtOne hN A hAR) := by
      rw [hJR']
      rw [hJR] at hf
      exact spanIn_subset_spanIn_of_le hRR' _ hf
    rw [hinorm]
    refine h1.trans ?_
    rw [← hw'R f (hJsubR hf)]
    exact le_csSup hbdd ⟨f, hfR', rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
