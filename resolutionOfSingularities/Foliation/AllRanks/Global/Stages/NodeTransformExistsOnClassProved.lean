import Foliation.AllRanks.Global.Stages.ChartRingPointExists

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages Polynomial

universe u

theorem nodeTransformExistsOnClass : NodeTransformExistsOnClass.{u} := by
  intro k E _ _ _ T _ _ B Q _ hB ι hι n0 v w N hw hN hcov D hD u0 hu0 he F hF hF0 hgen y hy
  classical
  have hq : D.pointIdeal.IsPrime := pointIdeal_isPrime D
  have hR := R_le_q_of_ok D hD
  by_cases hcl : EquivInvariantPair (D.n, D.Δ.invariantAt D.pointIdeal) (n0, v)
  ·
    have hJ : idealOnClass n0 v D N = D.Δ.terminalReesAt D.pointIdeal N := by
      unfold idealOnClass
      rw [if_pos hcl]
    have hFJ : F ∈ D.Δ.terminalReesAt D.pointIdeal N := by
      rw [← hJ]
      exact hF
    obtain ⟨h, hhq, Dh, hc, ci, hci, hcw, hcN, hcF⟩ :=
      exists_chartData_near_prime_with_radicand D.Δ hD.1 D.pointIdeal hq hR w N (hcov D.n _ hcl) F hFJ
    have : IsDomain (Localization.AtPrime Q) := inferInstance
    have : IsIntegrallyClosed B := InvariantIdeals.isIntegrallyClosed_of_forall_isIntegral B (fun x hx hi => by
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := InvariantIdeals.exists_div_ne_zero_of_mem_fractionFieldIn x hx
      exact hB.2 _ ⟨a, ha, b, hb, hb0, rfl⟩ hi)
    have : IsIntegrallyClosed (Localization.AtPrime Q) :=
      isIntegrallyClosed_of_isLocalization (Localization.AtPrime Q) Q.primeCompl (Ideal.primeCompl_le_nonZeroDivisors Q)
    have hιh : IsUnit ((ι.comp D.π) h) := (isUnit_of_notMem_pointIdeal D hhq).map ι
    let φ : Localization.Away h →+* Localization.AtPrime Q := IsLocalization.Away.lift h hιh
    have hφ : ∀ f, φ (algebraMap D.M _ f) = ι (D.π f) := fun f => localizationAway_lift_algebraMap h hιh f
    have hunit : ∀ a ∉ D.pointIdeal, IsUnit (φ (algebraMap D.M _ a)) := fun a ha => by
      rw [hφ]
      exact (isUnit_of_notMem_pointIdeal D ha).map ι
    have hφJ : ∀ f ∈ ci.reesIdeal ci.exponent, φ f ∈ Ideal.span {φ ci.radicand} := by
      rw [hcF, hφ, hcN]
      exact map_reesIdeal_mem_span_of_terminalReesAt D.Δ hD.1 D.pointIdeal hq hR h hhq Dh hc ci hci (N : ℚ) φ hunit _ (fun f hf => by
        rw [hφ]
        exact hgen f (by rw [hJ]; exact hf))
    have hy' : y ^ (ci.denominator * ci.exponent) = φ ci.radicand := by
      rw [hcw, hcN, hcF, hφ]
      exact hy
    have hF0' : φ ci.radicand ≠ 0 := by
      rw [hcF, hφ]
      exact hF0
    obtain ⟨π1, hπ1f, hπ1s, hπ1R⟩ := exists_chartRing_hom_of_root ci φ hci.2.1 hci.2.2.1 (chartHypotheses_generator_weights hci) hφJ y hy' hF0'
    obtain ⟨⟨Dt, hDt⟩, -, -⟩ :=
      AnyUniverse.fieldsExtendUniquelyToChart (D.Δ.baseChange (algebraMap D.M (Localization.Away h)) Dh) rfl ci _ hci
    obtain ⟨⟨D1', hcd, hdat1⟩, -⟩ :=
      AnyUniverse.blowupChartIsDatum (D.Δ.baseChange (algebraMap D.M (Localization.Away h)) Dh) rfl ci _ hci Dt hDt
    let D1 : PointedDatum.{u, u} (Localization.AtPrime Q) := ⟨ci.chartRing, D1', D.n, π1⟩
    have hle : D.Δ.ideal.map (algebraMap D.M (Localization.Away h)) ≤ RingHom.ker φ := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker, hφ, RingHom.mem_ker.mp (hD.2 hr), _root_.map_zero]
    have hok : D1.IsDatumWithIdealInKer := by
      refine ⟨hdat1, ?_⟩
      obtain ⟨-, -, -, hR1⟩ := hcd
      show D1'.ideal ≤ RingHom.ker π1
      rw [hR1]
      unfold BlowupChartData.chartIdeal
      rw [Ideal.span_le]
      rintro m ⟨f, hf, hm⟩
      exact RingHom.mem_ker.mpr (hπ1R m f hm (RingHom.mem_ker.mp (hle hf)))
    refine ⟨D1, hok, Or.inl ⟨rfl, h, Dh, hιh, hc, D.Δ.invariantAt D.pointIdeal, ci, hcl, hci, hcw, hcN, Dt, D1',
      RingEquiv.refl _, rfl, hDt, hcd, fun i f => rfl, ?_, ?_, ?_⟩⟩
    · show D1'.ideal = Ideal.map (RingHom.id _) D1'.ideal
      rw [Ideal.map_id]
    · intro f
      show π1 (algebraMap (Localization.Away h) ci.chartRing (algebraMap D.M (Localization.Away h) f)) = ι (D.π f)
      rw [hπ1f, hφ]
    · show π1 ci.radicalInChart = y
      exact hπ1s
  ·
    have hJ : idealOnClass n0 v D N = ⊤ := by
      unfold idealOnClass
      rw [if_neg hcl]
    have hu : IsUnit (ι (D.π F)) := by
      have h1 := hgen 1 (by rw [hJ]; trivial)
      rw [_root_.map_one, _root_.map_one] at h1
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
      exact ⟨⟨ι (D.π F), c, by rw [mul_comm]; exact hc, hc⟩, rfl⟩
    have hlt : InvariantLexLt u0 v := by
      rcases hu0 with rfl | h
      · exact absurd he hcl
      · exact h
    obtain ⟨D1, hok, ht⟩ := exists_isRootAdjoinTransform_of_isUnit ι hι n0 v w N hw hN D hD u0 hlt he F hu y hy
    exact ⟨D1, hok, Or.inr ht⟩

end Foliation.AllRanks.Global.Stages

end
