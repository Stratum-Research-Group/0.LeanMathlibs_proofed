import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorChartLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialFacePrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FaceSpecPositiveOrthant
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerFacets
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_of_le {R η : Subalgebra k K} (h : R ≤ η) {x : K} (hx : IsUnitIn R x) : IsUnitIn η x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem mem_face_of_sum_nsmul_mem {r n : ℕ} {Q F : AddSubmonoid (Fin r → ℤ)} (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F)
    {t : Fin n → Fin r → ℤ} (ht : ∀ i, t i ∈ Q) (c : Fin n → ℕ) (h : ∑ i, c i • t i ∈ F) :
    ∀ i, c i ≠ 0 → t i ∈ F := by
  classical
  intro i hi
  have hsplit : ∑ j, c j • t j = c i • t i + ∑ j ∈ Finset.univ.erase i, c j • t j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hrest : ∑ j ∈ Finset.univ.erase i, c j • t j ∈ Q :=
    AddSubmonoid.sum_mem _ fun j _ => AddSubmonoid.nsmul_mem _ (ht j) _
  have h1 : c i • t i ∈ F := hface _ (AddSubmonoid.nsmul_mem _ (ht i) _) _ hrest (hsplit ▸ h)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [hm, succ_nsmul'] at h1
  exact hface _ (ht i) _ (AddSubmonoid.nsmul_mem _ (ht i) _) h1
end

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem logChartFaceIsUnitFace_divisorChartStructure : LogChartFaceIsUnitFace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (divisorChartStructure p) := by
  intro K _ _ _ π A r c d e Q F y W a₀ hL hFQ hface R hR hunit
  obtain ⟨hA, -, -, -, ⟨Fr, m, D, α, -, -, -, hπ, ⟨T⟩, -, -, hPU⟩, hmemA, -, -, -⟩ := hL
  subst hπ
  have hBa := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.isNoetherianRing p
  have hAR : A ≤ R := (hBa.spec_iff.1 hR).2.1
  have hmem : ∀ a ∈ Q, unitMonomial e a ∈ R := fun a ha => hAR (hmemA a ha)
  by_cases hα : IsUnitIn R (unitMonomial e α)
  · obtain ⟨C, hCQ, t, -, ht, -, -, -, hdec, hCt, -, -⟩ := hPU R hR hα
    let G : AddSubmonoid (Fin C.r → ℤ) :=
      { carrier := {x | (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≠ 0 → t i ∈ F}
        add_mem' := by
          rintro x x' ⟨hx0, hx⟩ ⟨hx0', hx'⟩
          refine ⟨fun i => by simp only [Pi.add_apply]; linarith [hx0 i, hx0' i], fun i hi => ?_⟩
          by_cases h0 : x i = 0
          · refine hx' i fun h0' => hi ?_
            simp only [Pi.add_apply, h0, h0', add_zero]
          · exact hx i h0
        zero_mem' := ⟨fun i => le_rfl, fun i hi => absurd rfl hi⟩ }
    have hGQ : G ≤ C.Q := fun x hx => (hCQ x).2 hx.1
    have hGface : ∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ G → a ∈ G := by
      intro a ha b hb hab
      have ha0 := (hCQ a).1 ha
      have hb0 := (hCQ b).1 hb
      refine ⟨ha0, fun i hi => hab.2 i fun h => hi ?_⟩
      have h' : a i + b i = 0 := h
      linarith [ha0 i, hb0 i]
    have hpt : IsChartPoint R := ⟨A, hA, hR⟩
    obtain ⟨η, hη, hGu, hiff⟩ :=
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceIdeal.exists_spec_face_of_isPositiveOrthant hpt (boundaryIdealWithDivisors_subset p Fr D R) C hCQ C G hGQ hGface
    have hRη : R ≤ η := (hBa.spec_iff.1 hη).2.1
    have hnonη : ∀ x ∈ C.Q, x ∉ G → ¬ IsUnitIn η (unitMonomial C.e x) := (hiff η hη).2 le_rfl
    refine ⟨η, hBa.trans hR hη, hRη, fun a ha => ?_⟩
    obtain ⟨cc, f₁, f₂, hf₁Q, hf₂Q, hf₁, hf₂, hsum⟩ := hdec a ha
    have hr := isUnitIn_unitMonomial_div_sum_nsmul e C.e t hCt cc
    have hctQ : ∑ i, cc i • t i ∈ Q :=
      AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _ (ht i) _
    set u := unitMonomial e f₁ / unitMonomial e f₂ /
      (unitMonomial C.e (fun i => (cc i : ℤ)) / unitMonomial e (∑ i, cc i • t i)) with hu
    have huU : IsUnitIn R u :=
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_div (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_div hf₁ hf₂) hr
    have hea : unitMonomial e a = u * unitMonomial C.e (fun i => (cc i : ℤ)) := by
      have ha' : a = f₁ + ∑ i, cc i • t i - f₂ := by rw [← hsum]; abel
      have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero C.e (fun i => (cc i : ℤ))
      have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero e (∑ i, cc i • t i)
      have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero e f₂
      rw [hu, ha', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_sub, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_add]; field_simp
    have hcQ : (fun i => (cc i : ℤ)) ∈ C.Q := (hCQ _).2 fun i => Int.natCast_nonneg _
    have hFG : a ∈ F ↔ (fun i => (cc i : ℤ)) ∈ G := by
      have hf₂F : f₂ ∈ F := hunit f₂ hf₂Q hf₂
      have hf₁F : f₁ ∈ F := hunit f₁ hf₁Q hf₁
      constructor
      · intro haF
        have h1 : f₁ + ∑ i, cc i • t i ∈ F := hsum ▸ F.add_mem haF hf₂F
        have h2 : ∑ i, cc i • t i ∈ F :=
          hface _ hctQ _ (hFQ hf₁F) (by rw [add_comm]; exact h1)
        refine ⟨fun i => Int.natCast_nonneg _, fun i hi => mem_face_of_sum_nsmul_mem hface ht cc h2 i fun h0 => hi ?_⟩
        simp [h0]
      · rintro ⟨-, hG⟩
        have h2 : ∑ i, cc i • t i ∈ F := AddSubmonoid.sum_mem _ fun i _ => by
          by_cases h0 : cc i = 0
          · rw [h0, zero_smul]; exact F.zero_mem
          · exact AddSubmonoid.nsmul_mem _
              (hG i (show ((cc i : ℕ) : ℤ) ≠ 0 by exact_mod_cast h0)) _
        exact hface a ha f₂ hf₂Q (hsum ▸ F.add_mem hf₁F h2)
    constructor
    · intro hU
      rw [hFG]
      by_contra hnG
      refine hnonη _ hcQ hnG ?_
      have e1 : unitMonomial C.e (fun i => (cc i : ℤ)) = unitMonomial e a / u := by
        rw [hea]; field_simp [huU.2.1]
      rw [e1]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_div hU (isUnitIn_of_le hRη huU)
    · intro haF
      have hU := hGu _ (hFG.1 haF)
      show IsUnitIn η (unitMonomial e a)
      rw [hea]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.isUnitIn_mul (isUnitIn_of_le hRη huU) hU
  · have hnon : unitMonomial e α ∈ nonUnitsIn R := ⟨hmem α T.αmem, hα⟩
    have hpn := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialIntegralClosure.not_isUnit_natCast_residueChar p
    have hP := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents.isPrime_span_unitMonomial_not_mem_face (chartMonomialExpansionProperties_powerSeriesBaseRing p) Fact.out hpn T hR
      hnon F hface hunit
    set P := Ideal.span {x : R | ∃ a ∈ Q, a ∉ F ∧ (x : K) = unitMonomial e a} with hPdef
    obtain ⟨-, -, -, -, hd, -⟩ := chartMonomialExpansionProperties_powerSeriesBaseRing p K A p Q e α a₀ Fact.out hpn T R hR hnon
    refine ⟨localizationAt R P, hBa.trans hR ⟨P, hP, rfl⟩, fun x hx => Algebra.subset_adjoin (Or.inl hx),
      fun a ha => ?_⟩
    have hxR : unitMonomial e a ∈ R := hmem a ha
    change IsUnitIn (localizationAt R P) ((⟨unitMonomial e a, hxR⟩ : R) : K) ↔ a ∈ F
    rw [AwayLocalization.isUnitIn_localizationAt_iff hP]
    constructor
    · intro hnot
      by_contra haF
      exact hnot (Ideal.subset_span ⟨a, ha, haF, rfl⟩)
    · intro haF hmem'
      let E : Set (Fin r → ℤ) := {b | b ∈ Q ∧ b ∉ F}
      have hE : IsMonoidIdeal Q E := ⟨fun b hb => hb.1, fun b hb c hc =>
        ⟨Q.add_mem hb.1 hc, fun h => hb.2 (hface b hb.1 c hc h)⟩⟩
      have hin : unitMonomial e a ∈ monomialSpanOfSet R e E := by
        have h1 : ∀ y : R, (∃ b ∈ Q, b ∉ F ∧ (y : K) = unitMonomial e b) →
            (y : K) ∈ {f | ∃ q ∈ E, f = unitMonomial e q} :=
          fun y ⟨b, hb, hbF, hy⟩ => ⟨b, ⟨hb, hbF⟩, hy⟩
        have hmem'' : (⟨unitMonomial e a, hxR⟩ : R) ∈
            Ideal.span {y : R | (y : K) ∈ {f | ∃ q ∈ E, f = unitMonomial e q}} :=
          Ideal.span_mono (fun y hy => h1 y hy) hmem'
        exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.coe_mem_spanIn_of_mem_ideal_span hmem''
      obtain ⟨b, hb, hbU, hab⟩ := ((hd E hE a ha).1 hin)
      exact hab.2 (F.add_mem haF (hunit b hb hbU))

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure
