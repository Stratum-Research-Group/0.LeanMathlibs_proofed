import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.LiftsOnBoundaryMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryMonoidIdealPower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToroidalWeightIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialNormDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
universe u
variable (k : Type u) [CommRing k] {mt : ℕ} (t : Fin mt → k)

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BoundaryMonoidPushforward Submodule in
theorem pushforwardProductIdealMonomial_of_minimalExpansion (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsPersistentMinimalExpansion k t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.PushforwardProductIdealMonomial k t := by
  intro K _ _ _ X π₀ V J J' d p hp hpu hpX htX hGS hJ hJm hJ' hJ'm R hR hPr
  unfold IsMonomialIdealAt
  apply le_antisymm (α := Set K)
  · intro f hf
    obtain ⟨hfR, hfI⟩ := hf
    obtain ⟨T, -, hTM, hfT, hTc⟩ := hE K X π₀ V J p hp hpu hpX htX hGS hJ hJm R hR hPr f hfR
    refine Submodule.span_mono ?_ hfT
    intro t' ht
    refine ⟨⟨(hTM ht).1, fun R' hR' hRR' => ?_⟩, hTM ht⟩
    obtain ⟨M', hM', hIM⟩ := exists_idealMul_idealPow_eq_spanIn_boundaryMonoid hB hVar hI d hGS hJm hJ'm hR'
    have hf' : f ∈ spanIn R' M' := by rw [← hIM]; exact hfI R' hR' hRR'
    rw [hIM]
    exact hTc R' hR' hRR' M' hM' hf' ht
  · intro f hf
    rw [mem_spanIn_iff] at hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx.1
    | zero => exact ⟨R.zero_mem, fun R' _ _ => Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      exact ⟨R.add_mem hx.1 hy.1, fun R' h1 h2 => Submodule.add_mem _ (hx.2 R' h1 h2) (hy.2 R' h1 h2)⟩
    | smul r x _ hx =>
      refine ⟨R.mul_mem r.2 hx.1, fun R' h1 h2 => ?_⟩
      have : r • x = (⟨(r : K), h2 r.2⟩ : R') • x := rfl
      rw [this]
      exact Submodule.smul_mem _ _ (hx.2 R' h1 h2)

theorem exists_restrictsTo_pair_eq_on_boundaryMonoid (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hM : ModelProperties k) (hp : ValuativePointProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hGrad : GradingProperties k)
    (hNI : NormalizationInvariant k) (hTC : RadiusTorsorChartsCover k) (hTT : RadiusTorsorRestrictMemSpecOfMemChart k) (hTM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorMonomialFactorization k t)
    (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
    [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (hsc : BoundaryContainsParameters F t) (W Vt : PointSpace k K)
    (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (mp : IdealSheaf k K')
    (hS : IsTorsorBlowupOverLogRegular F W Vt Nn Dd r T F' mp) (w : LocalSeminorm k K) (hw : w ∈ F.tube Vt) (u : LocalSeminorm k K) (hu : u ∈ F.tube Vt)
    (hcen : ∀ R ∈ Vt, w.IsCentredAt R → ∃ R₁ ∈ Vt, u.IsCentredAt R₁ ∧ R ≤ R₁)
    (hmono : ∀ R ∈ Vt, w.IsCentredAt R → ∀ m ∈ boundaryMonoid (pullback F.X F.π) R, u.v m = w.v m) :
    ∃ w' ∈ F'.tube F'.X, ∃ u' ∈ F'.tube F'.X, w'.RestrictsTo w ∧ u'.RestrictsTo u ∧ ∃ Rw ∈ F'.X, ∃ Ru ∈ F'.X,
      w'.IsCentredAt Rw ∧ u'.IsCentredAt Ru ∧ Rw ≤ Ru ∧ ∀ g ∈ boundaryMonoid (pullback F'.X F'.π) Rw, u'.v g = w'.v g := by
  classical
  have hS0 := hS
  obtain ⟨hW, hVt, hne, hinv, -, hr, htors, hisT, -, -, -⟩ := hS
  obtain ⟨htr, hadj, hX, hπ, -, hup, hTd, -⟩ := hisT
  have hT0 : T ≠ 0 := ne_zero_of_transcendental htr
  obtain ⟨hwX, h1π, Rc, hRc, hc⟩ := hw
  obtain ⟨huX, h1πu, -, -, -⟩ := hu
  obtain ⟨hWv, -, -, -, -, hiff⟩ := hM.var hW
  have hVv : IsNormalVariety Vt := hV.openVar K Vt W hWv hVt hne
  have hwV : w.R ∈ Vt := OpenFrame.point_mem_of_isCentredAt_of_isOpenSubspace hB hV hWv hVt hRc hc ((hiff w.R).2 ⟨hwX, h1π⟩).1
  obtain ⟨R1, hR1, hc1, hRcR1⟩ := hcen Rc hRc hc
  have huV : u.R ∈ Vt := OpenFrame.point_mem_of_isCentredAt_of_isOpenSubspace hB hV hWv hVt hR1 hc1 ((hiff u.R).2 ⟨huX, h1πu⟩).1
  have hTH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W Vt Nn Dd r := ⟨hW, hVt, hne, hinv, hr, htors⟩
  obtain ⟨A, m₁, m₂, hD, hRcA⟩ := hTC K j F W Vt Nn Dd r hTH Rc hRc
  obtain ⟨hA, -, hAV, hm1A, hm2A, -, -, hgen⟩ := id hD
  obtain ⟨-, -, -, -, hND, hMono⟩ := htors
  obtain ⟨hm1ne, hm2ne, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hRcA
  have hq : m₁ / m₂ ∈ A := hB.mem_local.2 (fun R hR => (RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1)
  have hARc : A ≤ Rc := (hB.spec_iff.1 hRcA).2.1
  have hAw : A ≤ w.R := hARc.trans hc.1
  have hAu : A ≤ u.R := hARc.trans (hRcR1.trans hc1.1)
  have hwA : w.R ∈ spec A := hV.chart_mem hWv (hAV.trans hVt.1) ((hiff w.R).2 ⟨hwX, h1π⟩).1 hAw
  have huA : u.R ∈ spec A := hV.chart_mem hWv (hAV.trans hVt.1) ((hiff u.R).2 ⟨huX, h1πu⟩).1 hAu
  have hA1w : ∀ a ∈ A, w.v a ≤ 1 := fun a ha => (hc.2 a (hARc ha)).1
  have hA1u : ∀ a ∈ A, u.v a ≤ 1 := fun a ha => (hc1.2 a (hRcR1 (hARc ha))).1
  have unitsAt : ∀ x : LocalSeminorm k K, x.R ∈ F.X → (1 : K) ∈ F.π x.R → x.R ∈ Vt → x.R ∈ spec A →
      IsUnitIn x.R m₁ ∧ IsUnitIn x.R m₂ := by
    intro x hxX h1x hxV hxA
    have hAx : A ≤ x.R := (hB.spec_iff.1 hxA).2.1
    have h1pull : (1 : K) ∈ pullback F.X F.π x.R :=
      Submodule.subset_span ⟨x.R, hxX, RadiusTorsor.dominates_refl _, h1x⟩
    have hone : ∀ {I : IdealSheaf k K} {m₀ : K}, (∃ m ∈ boundaryMonoid (pullback F.X F.π) x.R, I x.R = spanIn x.R {m}) →
        I x.R = spanIn x.R {m₀} → m₀ ∈ x.R → IsUnitIn x.R m₀ := by
      intro I m₀ ⟨m, hm, hIm⟩ hI hm0
      obtain ⟨-, n, hn⟩ := hm.2.2 h1pull
      rw [one_pow, ← hIm, hI] at hn
      exact isUnitIn_of_one_mem_spanIn hm0 hn
    exact ⟨hone (hMono x.R hxV).1 (hgen x.R hxA).1 (hAx hm1A), hone (hMono x.R hxV).2 (hgen x.R hxA).2 (hAx hm2A)⟩
  obtain ⟨hu1w, hu2w⟩ := unitsAt w hwX h1π hwV hwA
  obtain ⟨hu1u, hu2u⟩ := unitsAt u huX h1πu huV huA
  have hm1M : m₁ ∈ boundaryMonoid (pullback F.X F.π) Rc := by
    obtain ⟨m, hm, hN⟩ := (hMono Rc hRc).1
    exact mem_boundaryMonoid_of_spanIn_eq k hm (hN.symm.trans (hgen Rc hRcA).1) (hARc hm1A) hm1ne
  have hm2M : m₂ ∈ boundaryMonoid (pullback F.X F.π) Rc := by
    obtain ⟨m, hm, hN⟩ := (hMono Rc hRc).2
    exact mem_boundaryMonoid_of_spanIn_eq k hm (hN.symm.trans (hgen Rc hRcA).2) (hARc hm2A) hm2ne
  have hv1 := hmono Rc hRc hc m₁ hm1M
  have hv2 := hmono Rc hRc hc m₂ hm2M
  have a1 : 0 < w.v m₁ := lt_of_le_of_ne (w.nonneg _) (fun h => ((w.supp _ hu1w.1).1 h.symm) hu1w)
  have a2 : 0 < w.v m₂ := lt_of_le_of_ne (w.nonneg _) (fun h => ((w.supp _ hu2w.1).1 h.symm) hu2w)
  set t' : ℝ := (w.v m₁ / w.v m₂) ^ ((r : ℝ)⁻¹) with htd
  have ht : 0 < t' := Real.rpow_pos_of_pos (div_pos a1 a2) _
  have htrw : t' ^ r * w.v m₂ = w.v m₁ := by
    rw [htd, Real.rpow_inv_natCast_pow (div_pos a1 a2).le hr.ne', div_mul_cancel₀ _ a2.ne']
  have htru : t' ^ r * u.v m₂ = u.v m₁ := by rw [hv1, hv2]; exact htrw
  set C := radiusTorsorChart A m₁ m₂ r T with hCd
  obtain ⟨w', hw'C, hresw, ⟨Rw, hRwC, hcw⟩, hCw'R, hkw, hCw⟩ :=
    exists_lift_isCentredAt_radiusTorsorChart (K' := K') hB hp w htr hadj hA hwA hA1w hm1A hm2A hu1w hu2w ht htrw
  obtain ⟨u', hu'C, hresu, ⟨Ru, hRuC, hcu⟩, hCu'R, hku, hCu⟩ :=
    exists_lift_isCentredAt_radiusTorsorChart (K' := K') hB hp u htr hadj hA huA hA1u hm1A hm2A hu1u hu2u ht htru
  have hCX : spec C ⊆ F'.X := fun R hR => by rw [hX]; exact ⟨A, m₁, m₂, hD, hR⟩
  have tubeOf : ∀ (x : LocalSeminorm k K) (x' : LocalSeminorm k K'), x.R ∈ F.X → (1 : K) ∈ F.π x.R → x.R ∈ Vt → x'.RestrictsTo x →
      x'.R ∈ spec C → ∀ R ∈ spec C, x'.IsCentredAt R → x' ∈ F'.tube F'.X := by
    intro x x' hxX h1x hxV hres hx'C R hRC hcR
    have h1pull : (1 : K) ∈ pullback F.X F.π x.R :=
      Submodule.subset_span ⟨x.R, hxX, RadiusTorsor.dominates_refl _, h1x⟩
    refine ⟨hCX hx'C, ?_, R, hCX hRC, hcR⟩
    rw [hπ _ (hCX hx'C)]
    refine Submodule.subset_span ⟨1, ⟨x.R, hxV, ?_, h1pull⟩, map_one _⟩
    rw [← hres.1]; exact RadiusTorsor.dominates_refl _
  have hw'T := tubeOf w w' hwX h1π hwV hresw hw'C Rw hRwC hcw
  have hu'T := tubeOf u u' huX h1πu huV hresu hu'C Ru hRuC hcu
  have hτ : algebraMap K K' (m₂ / m₁) * T ^ r ∈ C :=
    RadiusTorsor.le_normalization _ (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _)))
  have hτi : (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹ ∈ C :=
    RadiusTorsor.le_normalization _ (Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ rfl)))
  have hA0 : ∀ f : K, algebraMap K K' f ∈ C → f ∈ A :=
    fun f hf => (RadiusTorsor.algebraMap_mem_radiusTorsorChart_iff hA hm1ne hm2ne hr htr f).1 hf
  have hCinv : F'.G.IsHomogeneous C := ExtendedGrading.isHomogeneous_radiusTorsorChart hGrad hNI hD hm1ne hm2ne hr hq hadj hup hTd
  have hdec : ∀ b ∈ C, ∃ (S : Finset ℤ) (F₀ : ℤ → K), b = ∑ n ∈ S, algebraMap K K' (F₀ n) * T ^ n ∧
      ∀ n ∈ S, algebraMap K K' (F₀ n) * T ^ n ∈ C :=
    fun b hb => exists_laurent_decomposition_of_isHomogeneous hGrad htr hadj hup hTd hCinv hb
  have hunit : ∀ g ∈ A, w.v g = 1 → u.v g = 1 := by
    intro g hg h1
    have hgR := hARc hg
    have hU : IsUnitIn Rc g := by
      by_contra hn
      have := (hc.2 g hgR).2.2 hn
      rw [h1] at this; exact lt_irrefl _ this
    have hU1 : IsUnitIn R1 g := ⟨hRcR1 hU.1, hU.2.1, hRcR1 hU.2.2⟩
    exact le_antisymm (hc1.2 g hU1.1).1 (not_lt.1 (fun h => (hc1.2 g hU1.1).2.1 h hU1))
  have hkey : ∀ b ∈ C, w'.v b = 1 → u'.v b = 1 := by
    intro b hb h1
    rw [(hku b (hCu'R hb)).2]
    rw [(hkw b (hCw'R hb)).2] at h1
    exact gaussValue_eq_one_of_gaussValue_eq_one w u ht htr hr hAw hAu hu1w hu2w hu1u hu2u htrw htru C hdec (fun c hc => (hCw c hc).1) hCu hτ hτi
      hA0 hunit hb h1
  have hle : Rw ≤ Ru := le_of_isCentredAt_of_forall_toFun_eq_one hB hp hV F'.var hCX hRwC hRuC hcw hcu hCu'R
    (fun c hc => by rw [(hku c (hCu'R hc)).2]; exact (hCu c hc).2) hkey
  have hRwT : Rw ∈ radiusTorsorOfIdeals F.G Vt Nn Dd r T := by rw [← hX]; exact hCX hRwC
  have hdA : comapBase Rw ∈ spec A := hTT K j F W Vt Nn Dd r hTH K' T htr hadj Rw hRwT A m₁ m₂ hD hRwC
  have hdR : comapBase Rw = Rc := hp.cen_uniq hVv (hAV hdA) hRc (isCentredAt_comapBase_of_restrictsTo hresw hcw) hc
  have hdown : ∀ f : K, algebraMap K K' f ∈ Rw ↔ f ∈ Rc := fun f => by rw [← hdR, mem_comapBase]
  have hπ' : ∀ x ∈ pullback F.X F.π Rc, algebraMap K K' x ∈ pullback F'.X F'.π Rw := by
    intro x hx
    rw [hIdealSheafProperties.pull_self F'.var F'.idl (hCX hRwC), hπ Rw (hCX hRwC)]
    refine Submodule.subset_span ⟨x, ⟨Rc, hRc, ?_, hx⟩, rfl⟩
    rw [hdR]; exact RadiusTorsor.dominates_refl _
  have hπRc : pullback F.X F.π Rc ⊆ Rc := by
    obtain ⟨m, hm, -⟩ := (hMono Rc hRc).1
    exact fun x hx => (hm.2.2 hx).1
  have hCRw : C ≤ Rw := (hB.spec_iff.1 hRwC).2.1
  refine ⟨w', hw'T, u', hu'T, hresw, hresu, Rw, hCX hRwC, Ru, hCX hRuC, hcw, hcu, hle, fun g hg => ?_⟩
  obtain ⟨e, he, f, b, hgeq⟩ := hTM K K' j F hsc W Vt Nn Dd r T F' mp hS0 Rw (hCX hRwC) g hg
  have hHM := pow_mul_div_zpow_mem_boundaryMonoid hT0 hm1ne hm2ne hdown hπ' hπRc (hCRw hτ) (hCRw hτi) hg he hgeq
  exact toFun_eq_of_gaussValue_eq_of_le w u ht htr hr hu1w hu2w hu1u hu2u htrw htru hkw hku hcw hcu hle hg.1 he hgeq
    (hmono Rc hRc hc _ hHM)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialNormDescent
