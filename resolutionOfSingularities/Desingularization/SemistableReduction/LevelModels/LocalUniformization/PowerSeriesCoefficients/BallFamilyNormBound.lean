import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LowerDegreeCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallAtPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LowerDegreeCoefficients
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem diffNormLeOfBallFamily_of_properties (hV : VarietyProperties vk) (hN : NormalizedBlowupProperties vk) (hP : ValuationPointProperties vk) (hM : ModelProperties vk) (hCh : ChainProperties vk) (hST : LogSubmersiveTaylorSubstitution vk)
    (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hBallPresentationProperties : BallPresentationProperties vk) (hCF : CubeTowers.CubeProperties vk) (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) : CubeTowers.DiffNormLeOfBallFamily vk := by
  intro A B i T N s V C c J' c' hBS hApp σ hσ u hu hGd w hw I hI n
  classical
  obtain ⟨x₁, ⟨hx₁nbl, hux₁⟩, hx₁good⟩ := hGd
  have hCvar : IsSeparatedVariety C.X := C.var
  have hNvar : IsSeparatedVariety (normalizedBlowup C.X σ) := (hN.var hCvar hσ.1.1).1
  obtain ⟨z, hzC, hx₁z⟩ := exists_dominates_of_mem_normalizedBlowup hx₁nbl
  obtain ⟨y, hyV, hzy⟩ := hBS.ov z hzC
  have huz : u.HasCenter z := hasCenter_of_dominates hux₁ hx₁z
  have hwy : w.HasCenter y := hasCenter_of_isRestriction_of_dominates_map i hw huz hzy
  have hAvar : IsSeparatedVariety A.variety := A.F.var
  have hAnvar : IsSeparatedVariety (normalizedBlowup A.variety s) := (hN.var hAvar hBS.st.1.1).1
  have hVsub : V ⊆ normalizedBlowup A.variety s := hBS.op.1
  obtain ⟨m, hcM, hball⟩ := hApp
  have hmM : m ∈ c'.M := by rw [hcM]; simp
  obtain ⟨p, hpz⟩ := hCh.at_ne m hCvar hzC
  have hpx₁ : p ∈ m.presentationsAt x₁ := by rw [hCh.at_dom m hCvar hzC (hP.cen_loc hux₁) hx₁z]; exact hpz
  have hMem : IsMember c' x₁ p := Or.inr ⟨m, hmM, hpx₁⟩
  obtain ⟨R'z, hR'zB, hzR'z⟩ := exists_dominates_of_mem_normalizedBlowup (hBS.loc.op.1 hzC)
  obtain ⟨-, -, -, -, -, h6, -⟩ := hCF A B i Unit (fun _ => T) (fun _ => N) hBS.cube
  have hTz : T ∈ z := hzR'z.1 ((h6 ()).2 R'z hR'zB).1
  have hTx₁ : T ∈ x₁ := hx₁z.1 hTz
  have hvT1 : u.v T ≤ 1 := (hux₁.2 T hTx₁).1
  have hzx₁ : z ≤ x₁ := hx₁z.1
  obtain ⟨c₁⟩ := hx₁good
  have hpt₁ : IsPoint x₁ := isPoint_of_mem_of_isSeparatedVariety hV hNvar hx₁nbl
  obtain ⟨hsub₁, hne₁⟩ := pullback_boundaryIdeal_subset_and_exists_ne_zero hV C hzC hx₁z
  obtain ⟨τ₁, hτ₁m, hτ₁t, hτ₁L⟩ := exists_isLogTranslation_isLogCoordSystem hBallPresentationProperties (pullback C.X C.π) x₁ c₁ hpt₁ hsub₁ hne₁
  have hInv : IsStable c' C.X σ := ⟨hσ.1.1, hσ.1.2.1, hσ.2⟩
  have hkeep : MapsCoeffsInto p.τ x₁ := (hCh.isEquivariant_and_isEquivariant_blowup c' hCvar C.inv hInv).2 x₁ hx₁nbl p hMem
  have hopen : IsOpenSubspace C.X C.X := ⟨subset_rfl, fun R hR => hV.pt hCvar hR⟩
  have hrad := (hCh.mono_eqv c' (hM.self C).1 hopen C.inv x₁ hpt₁ ⟨z, hzC, hx₁z⟩ p hMem hkeep).1
  obtain ⟨⟨g₁, hg₁, hpg₁⟩, -, -⟩ := hST (pullback C.X C.π) x₁ c₁ τ₁ hpt₁ hsub₁ hne₁ hτ₁m hτ₁t
    ⟨Fin p.N, inferInstance, fun f => p.τ f⟩ p.τ (fun _ => rfl) p.id0 p.lev hkeep hrad
  have hIsub : ∀ R ∈ A.variety, I R ⊆ R := fun R hR => (subset_and_exists_ne_zero_of_isCoherentIdealSheaf hV hAvar hI.1 R hR).1
  have hsub2 : ∀ R', pullbackIdeal i A.variety I R' ⊆ R' := pullbackIdeal_subset i A.variety I hIsub
  have hsub3 : ∀ R, pullback B.variety (pullbackIdeal i A.variety I) R ⊆ R := pullback_subset _ _ (fun R₀ _ => hsub2 R₀)
  have hsub4 : ∀ R, pullback C.X (pullback B.variety (pullbackIdeal i A.variety I)) R ⊆ R := pullback_subset _ _ (fun R₀ _ => hsub3 R₀)
  have hbdd : BddAbove {t | ∃ R, CubeTowers.IsCenterOnModel C σ u R ∧ HasLogTaylorExpansion (pullback C.X C.π) R fun _ τ =>
      ∃ f ∈ pullback C.X (pullback B.variety (pullbackIdeal i A.variety I)) R, ∃ d, Finsupp.degree d ≤ n ∧ t = u.v (coeff d (τ f))} := by
    refine ⟨1, ?_⟩
    rintro t ⟨R, ⟨hRn, huR⟩, cR, τR, h0R, htR, g, hg, d, -, rfl⟩
    obtain ⟨R₀, hR₀, hRR₀⟩ := exists_dominates_of_mem_normalizedBlowup hRn
    obtain ⟨hs, hne⟩ := pullback_boundaryIdeal_subset_and_exists_ne_zero hV C hR₀ hRR₀
    have hL := isLogCoordSystem_of_isLogTranslation hBallPresentationProperties (pullback C.X C.π) R cR (isPoint_of_mem_of_isSeparatedVariety hV hNvar hRn) hs hne τR h0R htR
    exact (huR.2 _ (hL.keeps g (hsub4 R hg) d)).1
  set M := CubeTowers.maxTaylorCoeffNorm C σ (pullback B.variety (pullbackIdeal i A.variety I)) n u with hMdef
  have hM0 : 0 ≤ M := Real.sSup_nonneg (by
    rintro t ⟨R, -, cR, τR, -, -, g, -, d, -, rfl⟩
    exact u.nonneg _)
  have hx₁mem : ∀ a ∈ y, i a ∈ x₁ := fun a ha => hzx₁ (hzy.1 (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))
  have hpty : IsPoint y := isPoint_of_mem_of_isSeparatedVariety hV hAnvar (hVsub hyV)
  obtain ⟨Ry0, hRy0, hyRy0⟩ := exists_dominates_of_mem_normalizedBlowup (hVsub hyV)
  obtain ⟨hsuby, hney⟩ := pullback_boundaryIdeal_subset_and_exists_ne_zero hV A.F hRy0 hyRy0
  have hvars : IsPureTranscendentalGeneratedBy i ![T] := isPureTranscendentalGeneratedBy_of_isCubeInOneVariable hBS.cube
  obtain ⟨-, R₂, hR₂V, hzR₂, p₂, hp₂, g, hg, hpg⟩ := hball z hzC p hpz
  have hR₂y : R₂ = y := hP.cen_uniq hAnvar (hVsub hR₂V) (hVsub hyV) (hasCenter_of_isRestriction_of_dominates_map i hw huz hzR₂) hwy
  rw [hR₂y] at hp₂
  obtain ⟨c₂, e₂, hb₂⟩ := (hBallPresentationProperties.pres_iff i T A.boundaryIdeal y p₂).1 hp₂
  obtain ⟨τ₂, -, -, hL₂⟩ := exists_isLogTranslation_isLogCoordSystem hBallPresentationProperties A.boundaryIdeal y c₂ hpty hsuby hney
  obtain ⟨hgeq, hdet⟩ := hg.2
  obtain ⟨gi, hgi, hinv⟩ := hPowerSeriesExtension.inv (R := z) g (Fin.cast hgeq.symm) (fun a => ⟨(hg.1 a).1, (hg.1 a).2.1⟩) hdet
  have hp₂eq : ∀ f, p₂.τ f = subst gi (p.τ f) := fun f => by rw [hpg f, hinv]
  have hif : ∀ f ∈ pullback A.variety I y, i f ∈ pullback C.X (pullback B.variety (pullbackIdeal i A.variety I)) x₁ := by
    apply map_mem_span_of_map_mem_span i y x₁ _ _ hx₁mem
    rintro f₀ ⟨R₀, hR₀, hyR₀, hf₀⟩
    refine mem_span_of_mem x₁ ⟨z, hzC, hx₁z, ?_⟩
    refine mem_span_of_mem z ⟨R'z, hR'zB, hzR'z, ?_⟩
    refine mem_span_of_mem R'z ⟨R₀, hR₀, ?_, f₀, hf₀, rfl⟩
    have hR'm : R'z ∈ CubeTowers.cubeModelSpace i A.F.X A.F.π (fun _ : Unit => T) (fun _ => N) := hBS.cube.X_eq ▸ hR'zB
    obtain ⟨R₃, hR₃, hd3, -⟩ := hR'm
    have h3 : R₃ = R₀ := hP.cen_uniq hAvar hR₃ hR₀ (hasCenter_of_isRestriction_of_dominates_map i hw (hasCenter_of_dominates huz hzR'z) hd3)
      (hasCenter_of_dominates hwy hyR₀)
    rw [← h3]; exact hd3
  have hkey : ∀ t ∈ {t | ∃ R, CubeTowers.IsCenterOnModel A.F s w R ∧ HasLogTaylorExpansion (pullback A.F.X A.F.π) R fun _ τ =>
      ∃ f ∈ pullback A.F.X I R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))}, t * u.v T ^ n ≤ M := by
    rintro t ⟨R, ⟨hRn, hwR⟩, c₀, τ₀, h0, hT0, f, hf, d, hd, rfl⟩
    have hRy : R = y := hP.cen_uniq hAnvar hRn (hVsub hyV) hwR hwy
    subst hRy
    have hL := isLogCoordSystem_of_isLogTranslation hBallPresentationProperties A.boundaryIdeal _ c₀ hpty hsuby hney τ₀ h0 hT0
    obtain ⟨hEK, hEK'⟩ := ExistsBallFamily.essFiniteType_of_isPureTranscendentalGeneratedBy i hvars hpty
    obtain ⟨p'', e'', hb'', -, -⟩ := hBallPresentationProperties.ex i T _ _ τ₀ hvars h0 hL.tr hL.sep (hTL _ _ τ₀ h0 hL.tr hL.sep hEK) hEK hEK'
    have hcoef := hBallPresentationProperties.coef i T _ _ τ₀ p'' e'' h0 hL.tr hL.sep hb'' f
    obtain ⟨g', hg', hpg'⟩ := hBallPresentationProperties.rel i T A.boundaryIdeal _ z _ _ τ₂ _ _ τ₀ p₂ p'' e₂ e'' hvars hEK hEK' hL₂ hL hb₂ hb'' hzy.1 hTz
    have hfy := pullback_subset _ _ hIsub _ hf
    have hif' := hif f hf
    have b1 : CoeffsInSpanOfLowerDegree x₁ (τ₁ (i f)) (p.τ (i f)) := by
      rw [show p.τ (i f) = subst g₁ (τ₁ (i f)) from hpg₁ (i f)]
      exact coeffsInSpanOfLowerDegree_subst hBallPresentationProperties g₁ hg₁ (coeffsInSpanOfLowerDegree_self x₁ _)
    have b2 : CoeffsInSpanOfLowerDegree x₁ (τ₁ (i f)) (p₂.τ (i f)) := by
      rw [hp₂eq]; exact coeffsInSpanOfLowerDegree_subst hBallPresentationProperties gi (hasCoeffsInWithoutConstant_mono hzx₁ hgi) b1
    have b3 : CoeffsInSpanOfLowerDegree x₁ (τ₁ (i f)) (p''.τ (i f)) := by
      rw [show p''.τ (i f) = subst g' (p₂.τ (i f)) from hpg' (i f)]
      exact coeffsInSpanOfLowerDegree_subst hBallPresentationProperties g' (hasCoeffsInWithoutConstant_mono hzx₁ (fun a => ⟨(hg'.1 a).1, (hg'.1 a).2.1⟩)) b2
    have hdeg : Finsupp.degree (Finsupp.equivMapDomain e''.symm d) = Finsupp.degree d := degree_equivMapDomain _ _
    have hc := hcoef (Finsupp.equivMapDomain e''.symm d)
    rw [equivMapDomain_equivMapDomain_symm, hdeg] at hc
    have hcy := hL.keeps f hfy d
    have hix : i (coeff d (τ₀ f)) ∈ x₁ := hx₁mem _ hcy
    have hval : u.v (coeff (Finsupp.equivMapDomain e''.symm d) (p''.τ (i f))) =
        u.v T ^ Finsupp.degree d * w.v (coeff d (τ₀ f)) := by
      rw [hc, u.mul _ (Subalgebra.pow_mem _ (hux₁.1 hTx₁) _) _ (hux₁.1 hix), toFun_pow u (hux₁.1 hTx₁), hw.2]
    have hG : ∀ g ∈ {g | ∃ d₀, Finsupp.degree d₀ ≤ Finsupp.degree (Finsupp.equivMapDomain e''.symm d) ∧
        g = coeff d₀ (τ₁ (i f))}, u.v g ≤ M ∧ g ∈ x₁ := by
      rintro g ⟨d₀, hd₀, rfl⟩
      refine ⟨le_csSup hbdd ⟨x₁, ⟨hx₁nbl, hux₁⟩, c₁, τ₁, hτ₁m, hτ₁t, i f, hif', d₀,
        hd₀.trans (hdeg.le.trans hd), rfl⟩, hτ₁L.keeps (i f) (hsub4 x₁ hif') d₀⟩
    have hle := toFun_le_of_mem_span hux₁ (fun g hg => (hG g hg).2) hM0 (fun g hg => (hG g hg).1) _
      (b3 (Finsupp.equivMapDomain e''.symm d))
    calc w.v (coeff d (τ₀ f)) * u.v T ^ n ≤ w.v (coeff d (τ₀ f)) * u.v T ^ Finsupp.degree d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (u.nonneg _) hvT1 hd) (w.nonneg _)
      _ = u.v (coeff (Finsupp.equivMapDomain e''.symm d) (p''.τ (i f))) := by rw [hval, mul_comm]
      _ ≤ M := hle
  have ha0 : 0 ≤ u.v T ^ n := pow_nonneg (u.nonneg _) n
  rcases ha0.eq_or_lt with h | h
  · rw [← h, mul_zero]; exact hM0
  · have hL : CubeTowers.maxTaylorCoeffNorm A.F s I n w ≤ M / u.v T ^ n :=
      Real.sSup_le (fun t ht => (le_div_iff₀ h).2 (hkey t ht)) (div_nonneg hM0 h.le)
    calc CubeTowers.maxTaylorCoeffNorm A.F s I n w * u.v T ^ n ≤ M / u.v T ^ n * u.v T ^ n := mul_le_mul_of_nonneg_right hL h.le
      _ = M := div_mul_cancel₀ _ h.ne'

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
