import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorTube
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorHomogeneousCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

universe u

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension in
theorem existsCubeFrame_of_logRegularOfCube (k : Type u) [CommRing k] {n : ℕ} (t : Fin n → k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hG : ToricExtensionGradingExists k)
    (hO : ToricExtensionDominatesUnique k) (hX : ToricExtensionIsVariety k) (hId : ToricExtensionPreservesIdeals k) (hR : ToricExtensionGoodOfPullUnit k) (hT : ToricExtensionTubeEq k) (hNb : ToricExtensionBlowupComm k)
    (hGd : LogRegularOfCube k t) : ExistsCubeFrame k t := by
  intro K _ _ _ j F hBoundaryContainsParameters c₀ hc K' _ _ _ _ μ htr hadj
  have : FaithfulSMul k K' := (faithfulSMul_iff_algebraMap_injective k K').2 (by
    rw [IsScalarTower.algebraMap_eq k K K']
    exact (algebraMap K K').injective.comp (FaithfulSMul.algebraMap_injective k K))
  obtain ⟨G', hG'⟩ := hG K j F.G K' μ htr hadj
  obtain ⟨hvar, hinv, hch⟩ := hX K j F c₀ hc K' μ G' htr hadj hG'
  have hidl := hId K j F c₀ hc K' μ G' htr hadj hG'
  have hπidl := hidl F.π F.idl
  have hover := hO K j F c₀ hc K' μ htr hadj
  have hXopen : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hV.pt F.var hR⟩
  have hgen : ∀ R' ∈ cube F.X F.π c₀ μ, ∀ J : IdealSheaf k K, ∀ x ∈ pullToExtension F.X J R', ∀ T : Set K, (∀ R ∈ F.X,
      Dominates (comapBase R') R → J R ⊆ T) → x ∈ spanIn R' (algebraMap K K' '' T) := by
    intro R' _ J x hx T hT
    have hx' : x ∈ Submodule.span R' (algebraMap K K' '' {f | ∃ R ∈ F.X, Dominates (comapBase R') R ∧ f ∈ J R}) := hx
    refine Submodule.span_mono ?_ hx'
    rintro _ ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩
    exact ⟨f, hT R hR hd hf, rfl⟩
  have hμ0 : μ ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  let F' : EquivariantBoundaryVariety k K' (j + 1) :=
    { X := cube F.X F.π c₀ μ, G := G', π := pullToExtension F.X F.π, var := hvar, inv := hinv, idl := hπidl.1,
      πinv := hπidl.2 F.πinv, reg := fun R' hR' h1 => hR K j F c₀ hc K' μ htr hadj R' hR' h1,
      p := F.p, p_prime := F.p_prime, p_nonunit := F.p_nonunit,
      pπ := by
        intro R' hR'
        obtain ⟨_, R, hR, hd, _⟩ := hover R' hR'
        apply Submodule.subset_span
        exact ⟨(F.p : K), ⟨R, hR, hd, F.pπ R hR⟩, map_natCast _ _⟩
      πdeg0 := by
        intro R' hR'
        obtain ⟨_, R, hR, hd, _⟩ := hover R' hR'
        obtain ⟨A, hA, hAi, hRA, hAX, S, hSA, hS0, hSg⟩ := F.πdeg0 R hR
        obtain ⟨hA'c, hA'i, hA'eq, hA'g⟩ := hch A S hA hAi hAX hSA hS0 hSg
        refine ⟨toricExtensionChart A S c₀ μ, hA'c, hA'i, ?_, ?_, algebraMap K K' '' S, ?_, ?_, hA'g⟩
        · rw [hA'eq]
          refine ⟨hR', ?_⟩
          rintro _ ⟨a, ha, rfl⟩
          exact hd.1 (le_of_mem_spec hRA ha)
        · rw [hA'eq]; exact fun R'' h => h.1
        · rintro _ ⟨s, hs, rfl⟩
          apply le_normalization
          apply Algebra.subset_adjoin
          left
          apply Algebra.subset_adjoin
          left
          exact ⟨s, hSA hs, rfl⟩
        · rintro _ ⟨s, hs, rfl⟩
          rw [hG']
          refine ⟨algebraMap K K' s, ⟨s, ?_, rfl⟩, ?_⟩
          · have : Fin.init (0 : Fin (j + 1) → ℤ) = 0 := by funext i; simp [Fin.init]
            rw [this]; exact hS0 s hs
          · simp }
  have hpi : ∀ R' ∈ cube F.X F.π c₀ μ, pullToExtension F.X F.π R' ⊆ radicalIn R' {μ} := by
    intro R' hR' x hx
    refine spanIn_subset_radicalIn ?_ hx
    rintro _ ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩
    refine ⟨hd.1 ((hI.at_pt hXopen F.idl hR).1 hf), c₀, ?_⟩
    apply hR'.2
    rw [← map_pow]
    apply Submodule.subset_span
    refine ⟨f ^ c₀, ⟨R, hR, hd, ?_⟩, rfl⟩
    exact Submodule.pow_mem_pow _ (Submodule.subset_span hf) c₀
  have htube := hT K j F c₀ hc K' μ htr hadj F' rfl (fun _ _ => rfl)
  refine ⟨F', rfl, fun _ _ => rfl, rfl, ?_, ?_, htube.1, htube.2, ?_, ?_⟩
  · intro l f hf
    show algebraMap K K' f ∈ G'.pc (Fin.snoc l 0)
    rw [hG']
    refine ⟨algebraMap K K' f, ⟨f, ?_, rfl⟩, ?_⟩
    · simpa [extendedGradingPiece] using hf
    · simp
  · show μ ∈ G'.pc (Fin.snoc 0 1)
    rw [hG']
    refine ⟨1, ⟨1, ?_, by simp⟩, ?_⟩
    · have : Fin.init (Fin.snoc (0 : Fin j → ℤ) (1 : ℤ) : Fin (j + 1) → ℤ) = 0 := Fin.init_snoc _ _
      rw [this]; exact F.G.one
    · simp
  · intro R' hR'
    exact ⟨generator_mem_of_mem_cube hR', hμ0, hpi R' hR'⟩
  · intro J hJ
    obtain ⟨hJi, hJinv, hJc⟩ := hJ
    refine ⟨⟨(hidl J hJi).1, (hidl J hJi).2 hJinv, ?_⟩, ?_⟩
    · intro R' hR'
      show pullback (cube F.X F.π c₀ μ) (pullToExtension F.X F.π) R' ⊆ radicalIn R' (pullToExtension F.X J R')
      rw [hI.pull_self hvar hπidl.1 hR']
      intro x hx
      obtain ⟨_, R, hR, hd, huniq⟩ := hover R' hR'
      refine spanIn_subset_radicalIn ?_ (hgen R' hR' F.π x hx (F.π R) (fun R₁ hR₁ hd₁ => by rw [huniq R₁ hR₁ hd₁]))
      rintro _ ⟨f, hf, rfl⟩
      have hc := hJc R hR
      rw [hI.pull_self F.var F.idl hR] at hc
      obtain ⟨hfR, n, hn⟩ := hc hf
      refine ⟨hd.1 hfR, n, ?_⟩
      rw [← map_pow]
      have := algebraMap_mem_spanIn_image (R' := R') (fun a ha => hd.1 ha) hn
      have hsub : algebraMap K K' '' J R ⊆
          algebraMap K K' '' {f | ∃ R ∈ F.X, Dominates (comapBase R') R ∧ f ∈ J R} := by
        rintro _ ⟨g, hg, rfl⟩; exact ⟨g, ⟨R, hR, hd, hg⟩, rfl⟩
      apply Submodule.subset_span
      exact Submodule.span_mono hsub this
    · exact ⟨hNb K j F c₀ hc K' μ htr hadj J ⟨hJi, hJinv, hJc⟩, fun R hR hg hp R' hR' hd =>
        hGd K j F hBoundaryContainsParameters c₀ hc K' μ htr hadj J ⟨hJi, hJinv, hJc⟩ R hR hg hp R' hR' hd⟩

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor in
theorem existsRadiusTorsorFrame_of_radiusTorsorIsLogRegular (k : Type u) [CommRing k] {n : ℕ} (t : Fin n → k) (hb : ChartAxioms k) (hv : VarietyProperties k) (hm : ModelProperties k)
    (hp : ValuativePointProperties k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hgr : GradingProperties k) (hg : ToricExtensionGradingExists k) (htr : RadiusTorsorRestrictMemSpecOfMemChart k)
    (hvar : RadiusTorsorIsVariety k) (hid : RadiusTorsorPullbackIdealDegreeZeroGenerated k) (hreg : RadiusTorsorGoodOfOneMemPullbackIdeal k) (hgood : RadiusTorsorIsLogRegular k t) : ExistsRadiusTorsorFrame k t := by
  intro K _ _ _ j F hBoundaryContainsParameters W V' N D r hMod hOpen hNe hInv hr hNI hDI hNinv hDinv hND hMono K' _ _ _ _ T hT hTK
  have hH : RadiusTorsorHypotheses F W V' N D r := ⟨hMod, hOpen, hNe, hInv, hr, hNI, hDI, hNinv, hDinv, hND, hMono⟩
  obtain ⟨G', hG'⟩ := hg K j F.G K' T hT hTK
  have hch := radiusTorsorChartsCover_of_gradingProperties hb hgr
  have hvar1 := hvar K j F W V' N D r hH K' T hT hTK
  have hinv1 := isCoveredByHomogeneousCharts_radiusTorsorOfIdeals hb hgr hnf hni hH hTK hG'
  obtain ⟨hidl, hπinv, hdeg0⟩ := hid K j F W V' N D r hH K' T G' hT hTK hG'
  have hov' := isLocalSubalgebra_and_normal_of_mem_radiusTorsorOfIdeals hb hnf htr hH hT hTK
  have hpπ : ∀ R' ∈ radiusTorsorOfIdeals F.G V' N D r T, ((F.p : ℕ) : K') ∈ pullToExtension V' (pullback F.X F.π) R' := by
    intro R' hR'
    obtain ⟨A, m₁, m₂, hD, hRA⟩ := id hR'
    have hR1 : comapBase R' ∈ V' := hD.2.2.1 ((hov' R' hR').2.2 A m₁ m₂ hD hRA)
    obtain ⟨J, -, hWJ⟩ := hMod
    have hR1W : comapBase R' ∈ normalizedBlowup F.X J := hWJ ▸ hOpen.1 hR1
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hR1W
    have hpd : ((F.p : ℕ) : K) ∈ pullback F.X F.π (comapBase R') :=
      Submodule.subset_span ⟨R0, hR0, hdom, F.pπ R0 hR0⟩
    exact Submodule.subset_span ⟨_, ⟨comapBase R', hR1, dominates_refl _, hpd⟩, map_natCast _ _⟩
  let F' : EquivariantBoundaryVariety k K' (j + 1) :=
    { X := radiusTorsorOfIdeals F.G V' N D r T, G := G', π := pullToExtension V' (pullback F.X F.π), var := hvar1, inv := hinv1,
      idl := hidl, πinv := hπinv, reg := hreg K j F W V' N D r hH K' T hT hTK, p := F.p, p_prime := F.p_prime,
      p_nonunit := F.p_nonunit, pπ := hpπ, πdeg0 := hdeg0 }
  refine ⟨F', rfl, fun _ _ => rfl, rfl, ?_, ?_, ?_,
    mem_tube_radiusTorsorOfIdeals_iff hb hv hm hp hch hH hT hTK F' rfl (fun _ _ => rfl) hov', ?_⟩
  · intro l f hf
    show algebraMap K K' f ∈ G'.pc (Fin.snoc l 0)
    rw [hG']
    simp only [extendedGradingPiece, Fin.init_snoc, Fin.snoc_last]
    exact ⟨_, ⟨f, hf, rfl⟩, by simp⟩
  · show T ∈ G'.pc (Fin.snoc 0 1)
    rw [hG']
    simp only [extendedGradingPiece, Fin.init_snoc, Fin.snoc_last]
    exact ⟨_, ⟨1, F.G.one, rfl⟩, by simp⟩
  · intro A m₁ m₂ hD
    have htop : (⊤ : Subalgebra k K) ∈ spec A := hb.top hD.1.2.1
    obtain ⟨h₁, h₂, -, -⟩ := ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD htop
    exact ⟨fun R' hR' => ⟨le_of_mem_spec hR' (radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).1, radiusTorsorUnit_ne_zero h₁ h₂ (ne_zero_of_transcendental hT),
      le_of_mem_spec hR' (radiusTorsorUnit_mem_and_inv_mem_chart A m₁ m₂ r T).2⟩, fun f => algebraMap_mem_radiusTorsorChart_iff hD.1 h₁ h₂ hr hT f⟩
  · intro hG R' hR'
    exact hgood K j F hBoundaryContainsParameters W V' N D r hH K' T hT hTK hG R' hR'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
