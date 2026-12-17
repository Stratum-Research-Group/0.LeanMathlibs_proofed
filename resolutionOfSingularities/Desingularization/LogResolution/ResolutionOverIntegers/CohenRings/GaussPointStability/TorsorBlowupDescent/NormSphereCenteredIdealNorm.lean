import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussNormBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBoundedProduct
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalMonomialGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.RadiusTorsorToricCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialFactorization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.StratumLocalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
universe u
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ}
  {ee mt : ℕ} {sb : Fin ee → k} {t : Fin mt → k} {ph : k →+* k}

theorem exists_mem_normSphere_centered_idealNorm_le_of_isModel (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hM : ModelProperties k) (hP : ValuativePointProperties k) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal k)
    (hTM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k) (hTG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartGaussNormSupermultiplicative k) (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k))
    (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (hFp : F.p = p) (hsc : BoundaryContainsParameters F t)
    (W V : PointSpace k K) (R : Subalgebra k K) (w : LocalSeminorm k K) (hW : F.IsBlowupModel W)
    (hVW : IsOpenSubspace V W) (hRV : R ∈ V)
    (hgood : IsLogRegular (pullback F.X F.π) R) (hprin : ∃ g, pullback F.X F.π R = spanIn R {g}) (hwL : w ∈ F.normSphere)
    (hwR : w.IsCentredAt R) (Jb : IdealSheaf k K) (hJb : IsCoherentIdeal V Jb) :
    ∃ w' ∈ F.normSphere, w' ∈ F.tube V ∧ (∃ R' ∈ V, w'.IsCentredAt R' ∧ R ≤ R') ∧
      (∀ m ∈ boundaryMonoid (pullback F.X F.π) R, w'.v m = w.v m) ∧
      (∀ (T : Set K) (c : ℝ), 0 ≤ c → T ⊆ boundaryMonoid (pullback F.X F.π) R → Jb R ⊆ spanIn R T →
        (∀ m ∈ T, w.v m ≤ c) → idealNorm V Jb w' ≤ c) ∧
      ∃ T : Finset K, ↑T ⊆ boundaryMonoid (pullback F.X F.π) R ∧ Jb R ⊆ spanIn R ↑T ∧
        ∀ m ∈ T, w.v m ≤ idealNorm V Jb w' := by
  have := hW0.isDomain; have := hW0.isNoetherianRing_of_frobeniusLiftBase; have := hW0.charZero
  obtain ⟨C⟩ := hgood
  obtain ⟨g, hg⟩ := hprin
  have hmv := hM.var hW
  have hWvar : IsNormalVariety W := hmv.1
  have hover : LiesOver W F.X := hmv.2.2.1.1
  have hπW : IsCoherentIdeal W (pullback F.X F.π) := hmv.2.2.2.1.1
  have hRW : R ∈ W := hVW.1 hRV
  obtain ⟨A, hA, hRA, hAV⟩ := hVW.2 R hRV
  have hAW : spec A ⊆ W := hAV.trans hVW.1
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
    rw [h, toFun_zero] at hwg1; exact (Real.exp_pos _).ne' hwg1.symm
  have hb : unitMonomial C.e (boundaryExponent C) ∈ nonUnitsIn R := by
    refine ⟨unitMonomial_mem_of_mem_monoid C (boundaryExponent_mem C), fun hu => ?_⟩
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm.toFun_eq_one_of_isUnitIn hwR (isUnitIn_of_mem_boundaryMonoid C hu hgMono)
    have h2 : Real.exp (-1) < 1 := by
      have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
      rwa [Real.exp_zero] at this
    rw [hwg1] at h1
    linarith
  have hpπ : (p : K) ∈ pullback F.X F.π R := by
    obtain ⟨R1, hR1, hd⟩ := hover R hRW
    exact Submodule.subset_span ⟨R1, hR1, hd, hFp ▸ F.pπ R1 hR1⟩
  have htπ : ∀ i, algebraMap k K (t i) ∈ pullback F.X F.π R := fun i => by
    obtain ⟨R1, hR1, hd⟩ := hover R hRW
    exact Submodule.subset_span ⟨R1, hR1, hd, hsc R1 hR1 i⟩
  have h1π : (1 : K) ∉ pullback F.X F.π R := fun h => by
    rw [hg] at h
    obtain ⟨c, hcR, hc⟩ := mem_spanIn_singleton_iff.1 h
    have e := w.mul c (hwR.1 hcR) g (hwR.1 hgR)
    rw [← hc, w.one, hwg1] at e
    have h2 : Real.exp (-1) < 1 := by
      have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
      rwa [Real.exp_zero] at this
    have h3 := (hwR.2 c hcR).1
    nlinarith [Real.exp_pos (-1 : ℝ)]
  obtain ⟨s2, hs2A, hs2U, α, ⟨Tc⟩, -⟩ := LocalToricForm.exists_away_subalgebraToricChart_of_principal hB hE hW0 hpu hA hRA hgR hg hpπ htπ h1π C
  have hRA2 : R ∈ spec (away A s2) := by rw [(hB.away_chart hA hs2A hs2U.2.1).2]; exact ⟨hRA, hs2U⟩
  have hMo := hTM p κ red ee mt sb t ph hW0 K _ C.Q C.e α hpu Tc R hRA2
  have hGa := hTG p κ red ee mt sb t ph hW0 K _ C.Q C.e α hpu Tc R hRA2
  have hRF : HasMonomialExpansions R C.Q C.e := ⟨fun q hq => unitMonomial_mem_of_mem_monoid C hq, hMo.1, hMo.2.2.2.1, hMo.2.2.2.2.2, hGa⟩
  have hWf := isMonomialWeight_toFun_unitMonomial C hwR (fun q hq => toFun_unitMonomial_pos C hπR hwR hgR' hgpos hq)
  have hN := isNonarchimedeanNormOn_gaussNorm hRF hWf
  have hR'A := localizationAtNormLtOne_mem_spec hN hAR
  have hR'W : localizationAtNormLtOne hN A hAR ∈ W := hAW hR'A
  have hRR' : R ≤ localizationAtNormLtOne hN A hAR := le_localizationAtNormLtOne hN hRA hAR
  have hw'c : (pointOfNorm hN hF).IsCentredAt (localizationAtNormLtOne hN A hAR) := pointOfNorm_isCentredAt hN hF hAR
  have hw'R : ∀ a ∈ R, (pointOfNorm hN hF).v a = gaussNorm hRF (fun q => w.v (unitMonomial C.e q)) a := fun a ha => pointOfNorm_toFun_of_mem hN hF ha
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
      refine toFun_le_of_mem_spanIn hw'c (fun s hs => le_of_mem_spec hR'A (hSπA hs)) ((pointOfNorm hN hF).nonneg g) (fun s hs => ?_) f hf
      have hsR : s ∈ pullback F.X F.π R := by rw [hSπ R hRA]; exact subset_spanIn R _ hs
      rw [hg] at hsR
      obtain ⟨c, hcR, rfl⟩ := mem_spanIn_singleton_iff.1 hsR
      rw [(pointOfNorm hN hF).mul c Algebra.mem_top g Algebra.mem_top, hw'R c hcR]
      calc gaussNorm hRF _ c * (pointOfNorm hN hF).v g ≤ 1 * (pointOfNorm hN hF).v g :=
            mul_le_mul_of_nonneg_right (hN.le_one c hcR) ((pointOfNorm hN hF).nonneg g)
        _ = (pointOfNorm hN hF).v g := one_mul _
  have hw'tubeX : pointOfNorm hN hF ∈ F.tube F.X := by
    have : pointOfNorm hN hF ∈ F.tube W := ⟨hV.top F.var, one_mem_idealSheaf_top F.var F.idl (hV.top F.var), _, hR'W, hw'c⟩
    rw [hmv.2.2.2.2.1] at this; exact this
  have hw'L : pointOfNorm hN hF ∈ F.normSphere :=
    ⟨hw'tubeX, by rw [hnorm _ _ hR'W hw'c, hw'g, hagree g hgMono, hwg1]⟩
  have hR'V : localizationAtNormLtOne hN A hAR ∈ V := hAV hR'A
  have hw'tV : pointOfNorm hN hF ∈ F.tube V := ⟨hw'tubeX.1, hw'tubeX.2.1, _, hR'V, hw'c⟩
  refine ⟨pointOfNorm hN hF, hw'L, hw'tV, ⟨_, hR'V, hw'c, hRR'⟩, hagree, ?_⟩
  obtain ⟨S, -, hSA, ⟨f0, hf0S, hf00⟩, hS⟩ := hJb A hA hAV
  have hJR' : Jb (localizationAtNormLtOne hN A hAR) = spanIn _ S := hS _ hR'A
  have hJR : Jb R = spanIn R S := hS R hRA
  have hSR : S ⊆ R := fun s hs => hAR (hSA hs)
  have hinorm : idealNorm V Jb (pointOfNorm hN hF) = sSup ((pointOfNorm hN hF).v '' Jb (localizationAtNormLtOne hN A hAR)) :=
    idealNorm_eq_sSup (fun R₀ h c => huniq (hVW.1 h) hR'W c hw'c) hR'V hw'c
  have hf0R : f0 ∈ Jb R := by rw [hJR]; exact subset_spanIn R S hf0S
  refine ⟨fun T c hc0 hT hJT hTc => ?_, ?_⟩
  · have hsN : ∀ s ∈ S, gaussNorm hRF (fun q => w.v (unitMonomial C.e q)) s ≤ c := fun s hs =>
      isNonarchimedeanNormOn_le_of_mem_spanIn hN (fun t ht => (hT ht).1) hc0
        (fun t' ht => by rw [gaussNorm_eq_toFun_of_mem_boundaryMonoid C hRF hwR hWf (hT ht)]; exact hTc t' ht) s
        (hJT (by rw [hJR]; exact subset_spanIn R S hs))
    rw [hinorm, hJR']
    refine csSup_le ⟨_, ⟨0, zero_mem_spanIn _ _, rfl⟩⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact toFun_le_of_mem_spanIn hw'c (fun s hs => hRR' (hSR hs)) hc0 (fun s hs => by rw [hw'R s (hSR hs)]; exact hsN s hs) f hf
  · have hJsubR : Jb R ⊆ R := by rw [hJR]; exact MonomialHull.spanIn_subset_of_subset hSR
    have hbdd : BddAbove ((pointOfNorm hN hF).v '' Jb (localizationAtNormLtOne hN A hAR)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      rw [hJR'] at hf
      exact (hw'c.2 f (Set.mem_of_subset_of_mem (MonomialHull.spanIn_subset_of_subset (fun s hs => hRR' (hSR hs))) hf)).1
    choose! sx hx hsx using hRF.exp
    obtain ⟨TA, hTAm, hAs, -, hTAe⟩ := exists_finset_monomials_subset_spanIn (MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hpt) (fun q hq => unitMonomial_mem_boundaryMonoid C hπR hq) sx hx hsx
      hJsubR ⟨f0, hf0R, hf00⟩
    refine ⟨TA, hTAm, hAs, fun m hm => ?_⟩
    obtain ⟨f, hf, hf0, q, hq, rfl⟩ := hTAe m hm
    obtain ⟨hEf, hfe⟩ := hsx f (hJsubR hf) hf0
    have h1 : w.v (unitMonomial C.e q) ≤ gaussNorm hRF (fun q => w.v (unitMonomial C.e q)) f := by
      have := le_gaussNorm_of_isReducedMonomialExpansion hRF hWf hEf (by rw [← hfe]; exact hf0) hq
      rwa [← hfe] at this
    have hfR' : f ∈ Jb (localizationAtNormLtOne hN A hAR) := by
      rw [hJR']; rw [hJR] at hf; exact spanIn_subset_spanIn_of_le hRR' _ hf
    rw [hinorm]
    refine h1.trans ?_
    rw [← hw'R f (hJsubR hf)]
    exact le_csSup hbdd ⟨f, hfR', rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialFactorization
