import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogTaylorTranslation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LowerDegreeCoefficients
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ballAppendHasseNormLe (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k) (hCh : ChainProperties k) (hST : TaylorSubstitutionOfLogSubmersive k)
    (hPowerSeriesHomExt : PowerSeriesHomExtensionLaws k) (hBallTranslationProperties : BallTranslationProperties k) (hCF : BallAppending.CubeProperties k) : BallAppending.BallAppendHasseNormLe k := by
  intro A B i T N s V C c J' c' hBS hApp σ hσ u hu hGd w hw I hI n
  classical
  obtain ⟨x₁, ⟨hx₁nbl, hux₁⟩, hx₁good⟩ := hGd
  have hCvar : IsNormalSeparatedVariety C.X := C.var
  have hNvar : IsNormalSeparatedVariety (normalizedBlowup C.X σ) := (hN.var hCvar hσ.1.1).1
  obtain ⟨z, hzC, hx₁z⟩ := exists_dominates_of_mem_normalizedBlowup hx₁nbl
  obtain ⟨y, hyV, hzy⟩ := hBS.ov z hzC
  have huz : u.HasCenterOn z := hasCenter_of_dominates hux₁ hx₁z
  have hwy : w.HasCenterOn y := hasCenter_of_isRestriction i hw huz hzy
  have hAvar : IsNormalSeparatedVariety A.space := A.F.var
  have hAnvar : IsNormalSeparatedVariety (normalizedBlowup A.space s) := (hN.var hAvar hBS.st.1.1).1
  have hVsub : V ⊆ normalizedBlowup A.space s := hBS.op.1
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
  have hpt₁ : IsPoint x₁ := isPoint_of_mem hV hNvar hx₁nbl
  obtain ⟨hsub₁, hne₁⟩ := pullback_boundaryIdeal_subset_and_exists_ne_zero hV C hzC hx₁z
  obtain ⟨τ₁, hτ₁m, hτ₁t, hτ₁L⟩ := exists_isLogTaylorTranslation_isLogCoordinateSystem hBallTranslationProperties (pullback C.X C.π) x₁ c₁ hpt₁ hsub₁ hne₁
  have hInv : IsStable c' C.X σ := ⟨hσ.1.1, hσ.1.2.1, hσ.2⟩
  have hkeep : Preserves p.τ x₁ := (hCh.isEquivariant_and_blowup_of_isStable c' hCvar C.inv hInv).2 x₁ hx₁nbl p hMem
  have hopen : IsOpenIn C.X C.X := ⟨subset_rfl, fun R hR => hV.pt hCvar hR⟩
  have hrad := (hCh.mono_eqv c' (hM.self C).1 hopen C.inv x₁ hpt₁ ⟨z, hzC, hx₁z⟩ p hMem hkeep).1
  obtain ⟨⟨g₁, hg₁, hpg₁⟩, -, -⟩ := hST (pullback C.X C.π) x₁ c₁ τ₁ hpt₁ hsub₁ hne₁ hτ₁m hτ₁t
    ⟨Fin p.N, inferInstance, fun f => p.τ f⟩ p.τ (fun _ => rfl) p.id0 hkeep hrad
  have hIsub : ∀ R ∈ A.space, I R ⊆ R := fun R hR => (subset_and_exists_ne_zero_of_isCoherentIdeal hV hAvar hI.1 R hR).1
  have hsub2 : ∀ R', pullbackIdeal i A.space I R' ⊆ R' := pullbackIdeal_subset i A.space I hIsub
  have hsub3 : ∀ R, pullback B.space (pullbackIdeal i A.space I) R ⊆ R := pullback_subset _ _ (fun R₀ _ => hsub2 R₀)
  have hsub4 : ∀ R, pullback C.X (pullback B.space (pullbackIdeal i A.space I)) R ⊆ R := pullback_subset _ _ (fun R₀ _ => hsub3 R₀)
  have hbdd : BddAbove {t | ∃ R, BallAppending.IsCenterOnBlowup C σ u R ∧ HasTaylorFamily (pullback C.X C.π) R fun _ τ =>
      ∃ f ∈ pullback C.X (pullback B.space (pullbackIdeal i A.space I)) R, ∃ d, Finsupp.degree d ≤ n ∧ t = u.v (coeff d (τ f))} := by
    refine ⟨1, ?_⟩
    rintro t ⟨R, ⟨hRn, huR⟩, cR, τR, h0R, htR, g, hg, d, -, rfl⟩
    obtain ⟨R₀, hR₀, hRR₀⟩ := exists_dominates_of_mem_normalizedBlowup hRn
    obtain ⟨hs, hne⟩ := pullback_boundaryIdeal_subset_and_exists_ne_zero hV C hR₀ hRR₀
    have hL := isLogCoordinateSystem_of_isLogTaylorTranslation hBallTranslationProperties (pullback C.X C.π) R cR (isPoint_of_mem hV hNvar hRn) hs hne τR h0R htR
    exact (huR.2 _ (hL.keeps g (hsub4 R hg) d)).1
  set M := BallAppending.maxDerivNorm C σ (pullback B.space (pullbackIdeal i A.space I)) n u with hMdef
  have hM0 : 0 ≤ M := Real.sSup_nonneg (by
    rintro t ⟨R, -, cR, τR, -, -, g, -, d, -, rfl⟩
    exact u.nonneg _)
  have hx₁mem : ∀ a ∈ y, i a ∈ x₁ := fun a ha => hzx₁ (hzy.1 (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))
  have hpty : IsPoint y := isPoint_of_mem hV hAnvar (hVsub hyV)
  obtain ⟨Ry0, hRy0, hyRy0⟩ := exists_dominates_of_mem_normalizedBlowup (hVsub hyV)
  obtain ⟨hsuby, hney⟩ := pullback_boundaryIdeal_subset_and_exists_ne_zero hV A.F hRy0 hyRy0
  have hvars : IsAlgIndepGenerators i ![T] := isAlgIndepGenerators_of_isCubeOneVariable hBS.cube
  obtain ⟨-, R₂, hR₂V, hzR₂, p₂, hp₂, g, hg, hpg⟩ := hball z hzC p hpz
  have hR₂y : R₂ = y := hP.cen_uniq hAnvar (hVsub hR₂V) (hVsub hyV) (hasCenter_of_isRestriction i hw huz hzR₂) hwy
  rw [hR₂y] at hp₂
  obtain ⟨c₂, e₂, hb₂⟩ := (hBallTranslationProperties.pres_iff i T A.boundaryIdeal y p₂).1 hp₂
  obtain ⟨τ₂, -, -, hL₂⟩ := exists_isLogTaylorTranslation_isLogCoordinateSystem hBallTranslationProperties A.boundaryIdeal y c₂ hpty hsuby hney
  obtain ⟨hgeq, hdet⟩ := hg.2
  obtain ⟨gi, hgi, hinv⟩ := hPowerSeriesHomExt.inv (R := z) g (Fin.cast hgeq.symm) (fun a => hg.1 a) hdet
  have hp₂eq : ∀ f, p₂.τ f = subst gi (p.τ f) := fun f => by rw [hpg f, hinv]
  have hif : ∀ f ∈ pullback A.space I y, i f ∈ pullback C.X (pullback B.space (pullbackIdeal i A.space I)) x₁ := by
    apply map_mem_spanIn_of_mem_spanIn i y x₁ _ _ hx₁mem
    rintro f₀ ⟨R₀, hR₀, hyR₀, hf₀⟩
    refine mem_spanIn_of_mem x₁ ⟨z, hzC, hx₁z, ?_⟩
    refine mem_spanIn_of_mem z ⟨R'z, hR'zB, hzR'z, ?_⟩
    refine mem_spanIn_of_mem R'z ⟨R₀, hR₀, ?_, f₀, hf₀, rfl⟩
    have hR'm : R'z ∈ BallAppending.monomialCube i A.F.X A.F.π (fun _ : Unit => T) (fun _ => N) := hBS.cube.X_eq ▸ hR'zB
    obtain ⟨R₃, hR₃, hd3, -⟩ := hR'm
    have h3 : R₃ = R₀ := hP.cen_uniq hAvar hR₃ hR₀ (hasCenter_of_isRestriction i hw (hasCenter_of_dominates huz hzR'z) hd3)
      (hasCenter_of_dominates hwy hyR₀)
    rw [← h3]; exact hd3
  have hkey : ∀ t ∈ {t | ∃ R, BallAppending.IsCenterOnBlowup A.F s w R ∧ HasTaylorFamily (pullback A.F.X A.F.π) R fun _ τ =>
      ∃ f ∈ pullback A.F.X I R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))}, t * u.v T ^ n ≤ M := by
    rintro t ⟨R, ⟨hRn, hwR⟩, c₀, τ₀, h0, hT0, f, hf, d, hd, rfl⟩
    have hRy : R = y := hP.cen_uniq hAnvar hRn (hVsub hyV) hwR hwy
    subst hRy
    have hL := isLogCoordinateSystem_of_isLogTaylorTranslation hBallTranslationProperties A.boundaryIdeal _ c₀ hpty hsuby hney τ₀ h0 hT0
    obtain ⟨p'', e'', hb'', -, -⟩ := hBallTranslationProperties.ex i T _ _ τ₀ hvars h0 hL.tr hL.sep
    have hcoef := hBallTranslationProperties.coef i T _ _ τ₀ p'' e'' h0 hL.tr hL.sep hb'' f
    obtain ⟨g', hg', hpg'⟩ := hBallTranslationProperties.rel i T A.boundaryIdeal _ z _ _ τ₂ _ _ τ₀ p₂ p'' e₂ e'' hvars hL₂ hL hb₂ hb'' hzy.1 hTz
    have hfy := pullback_subset _ _ hIsub _ hf
    have hif' := hif f hf
    have b1 : CoeffsMemSpanOfLowerDegree x₁ (τ₁ (i f)) (p.τ (i f)) := by
      rw [show p.τ (i f) = subst g₁ (τ₁ (i f)) from hpg₁ (i f)]
      exact coeffsMemSpanOfLowerDegree_subst hBallTranslationProperties g₁ hg₁ (coeffsMemSpanOfLowerDegree_self x₁ _)
    have b2 : CoeffsMemSpanOfLowerDegree x₁ (τ₁ (i f)) (p₂.τ (i f)) := by
      rw [hp₂eq]; exact coeffsMemSpanOfLowerDegree_subst hBallTranslationProperties gi (hasZeroConstantCoeffIn_mono hzx₁ hgi) b1
    have b3 : CoeffsMemSpanOfLowerDegree x₁ (τ₁ (i f)) (p''.τ (i f)) := by
      rw [show p''.τ (i f) = subst g' (p₂.τ (i f)) from hpg' (i f)]
      exact coeffsMemSpanOfLowerDegree_subst hBallTranslationProperties g' (hasZeroConstantCoeffIn_mono hzx₁ (fun a => hg'.1 a)) b2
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
    have hle := toFun_le_of_mem_spanIn hux₁ (fun g hg => (hG g hg).2) hM0 (fun g hg => (hG g hg).1) _
      (b3 (Finsupp.equivMapDomain e''.symm d))
    calc w.v (coeff d (τ₀ f)) * u.v T ^ n ≤ w.v (coeff d (τ₀ f)) * u.v T ^ Finsupp.degree d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (u.nonneg _) hvT1 hd) (w.nonneg _)
      _ = u.v (coeff (Finsupp.equivMapDomain e''.symm d) (p''.τ (i f))) := by rw [hval, mul_comm]
      _ ≤ M := hle
  have ha0 : 0 ≤ u.v T ^ n := pow_nonneg (u.nonneg _) n
  rcases ha0.eq_or_lt with h | h
  · rw [← h, mul_zero]; exact hM0
  · have hL : BallAppending.maxDerivNorm A.F s I n w ≤ M / u.v T ^ n :=
      Real.sSup_le (fun t ht => (le_div_iff₀ h).2 (hkey t ht)) (div_nonneg hM0 h.le)
    calc BallAppending.maxDerivNorm A.F s I n w * u.v T ^ n ≤ M / u.v T ^ n * u.v T ^ n := mul_le_mul_of_nonneg_right hL h.le
      _ = M := div_mul_cancel₀ _ h.ne'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
