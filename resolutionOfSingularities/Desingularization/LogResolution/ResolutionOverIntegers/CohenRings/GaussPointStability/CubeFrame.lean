import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FrobeniusLiftTorusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeWeightIdealBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorFrameOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveLiftOfCube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveSeminorms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SameGeometricCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SupNormOnOpenMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveBoundaryElement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MoveInvariantIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionComapBase
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeFrameDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension

def ExistsCubeFrame (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ)
  (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ), 0 < c₀ → ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (μ : K'),
  Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ →
  ∃ F' : EquivariantBoundaryVariety k K' (j + 1), F'.X = cube F.X F.π c₀ μ ∧ (∀ R' ∈ F'.X, F'.π R' = pullToExtension F.X F.π R') ∧
    (∀ w' : LocalSeminorm k K', w' ∈ F'.tube F'.X ↔ w'.R ∈ F'.X ∧ ∃ w : LocalSeminorm k K, w'.RestrictsTo w ∧ w ∈ F.tube F.X ∧
      idealNorm F.X (idealPow F.π c₀) w ≤ w'.v μ ∧ w'.v μ ≤ 1)

theorem toricExtensionFrame_of_gradingExists (k : Type u) [CommRing k] (hG : ToricExtensionGradingExists k) (hO : ToricExtensionDominatesUnique k)
    (hX : ToricExtensionIsVariety k) (hId : ToricExtensionPreservesIdeals k) (hR : ToricExtensionGoodOfPullUnit k) (hT : ToricExtensionTubeEq k) : ExistsCubeFrame k := by
  intro K _ _ _ j F c₀ hc K' _ _ _ _ μ htr hadj
  have : FaithfulSMul k K' := (faithfulSMul_iff_algebraMap_injective k K').2 (by
    rw [IsScalarTower.algebraMap_eq k K K']
    exact (algebraMap K K').injective.comp (FaithfulSMul.algebraMap_injective k K))
  obtain ⟨G', hG'⟩ := hG K j F.G K' μ htr hadj
  obtain ⟨hvar, hinv, hch⟩ := hX K j F c₀ hc K' μ G' htr hadj hG'
  have hidl := hId K j F c₀ hc K' μ G' htr hadj hG'
  have hπidl := hidl F.π F.idl
  have hover := hO K j F c₀ hc K' μ htr hadj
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
  have htube := hT K j F c₀ hc K' μ htr hadj F' rfl (fun _ _ => rfl)
  exact ⟨F', rfl, fun _ _ => rfl, htube.1⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeFrameDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
variable (k : Type u) [CommRing k]

theorem toricExtensionTube_of_chartAxioms (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hCF : CubeFrameDescent.ExistsCubeFrame k) (hTo : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) :
    CubeExtensionMemTube k := by
  intro K' K'' _ _ _ _ _ _ _ _ p _ O _ _ _ V mt t j F F'' c₀ T hT hCy hc₀ hcube P hP c _ hc0 hcb
  have hIP := FrameOverBase.idealNormPullToExtension k
  have hPow := FrameOverBase.idealNormPow k
  have htn := untiltFieldNorm_teichmullerUntilt V hCy P.dist c
  have ht0 : teichmullerUntilt V P.ξ c ≠ 0 := by
    intro h
    rw [h, ((hCy P.ξ P.dist).2.2.2.2.1 0).mpr rfl] at htn
    exact hc0 (V.eq_zero c htn.symm)
  obtain ⟨w, hw⟩ := hTo mt t K' p O V hCy P
  obtain ⟨w'', hw''⟩ := hTo mt t K'' p O V hCy (extendByTranscendental P T hT (teichmullerUntilt V P.ξ c))
  have hres : w''.RestrictsTo w := by
    refine ⟨?_, fun f => ?_⟩
    · rw [hw.1, hw''.1]; exact (comapBase_extensionSubalgebra P T hT _).symm
    · rw [hw.2, hw''.2]; exact (extendByTranscendental_seminorm_algebraMap P T hT _ f).symm
  have hwT : w''.v T = V.v c := by
    rw [hw''.2]
    unfold UntiltPoint.seminorm
    split_ifs with h1
    · show ((untiltFieldNorm V P.ξ (extensionHom P T hT _ ⟨T, h1⟩) : ℝ)) = _
      rw [extensionHom_element, htn]
    · exact absurd (element_mem_extensionSubalgebra P T hT (teichmullerUntilt V P.ξ c)) h1
  have hwt := GaussPoint.mem_boundaryTube_of_mem_untiltTube hw hP
  have hsupp : w''.R ∈ cube F.X F.π c₀ T := by
    rw [hw''.1]; exact liftSupport_mem_cube hB P T hT ht0 F hP.1 hP.2.1 hcube.2.1 c₀
  obtain ⟨F', hF'X, hF'π, hF'tube⟩ :=
    hCF K' j F c₀ hc₀ K'' T hcube.1 hcube.2.1
  have hover : ∀ R' ∈ F''.X, IsLocalSubalgebra R' ∧ ∃ R ∈ F.X, Dominates (comapBase R') R := by
    intro R' hR'
    rw [hcube.2.2.1] at hR'
    exact isLocalSubalgebra_and_dominates_of_mem_cube hB hR'
  have hπ'' : ∀ R' ∈ F''.X, F''.π R' = pullToExtension F.X F.π R' := hcube.2.2.2.1
  have htube' : w'' ∈ F'.tube F'.X := by
    rw [hF'tube]
    refine ⟨hF'X ▸ hsupp, w, hres, hwt.1, ?_, ?_⟩
    · rw [hPow K' F.X F.π w c₀ F.var F.idl hc₀, ← GaussPoint.untiltIdealNorm_eq_idealNorm hw, hwT]; exact hcb
    · rw [hwT]; exact_mod_cast V.le_one c
  have htube : w'' ∈ F''.tube F''.X := by
    obtain ⟨h1, h2, R, hR, hc⟩ := htube'
    have hX : F''.X = F'.X := hcube.2.2.1.trans hF'X.symm
    refine ⟨hX ▸ h1, ?_, R, hX ▸ hR, hc⟩
    rw [hπ'' _ (hX ▸ h1), ← hF'π _ h1]; exact h2
  have hnorm : idealNorm F''.X F''.π w'' = idealNorm F.X F.π w := by
    rw [FrameOverBase.idealNorm_congr hπ'' w'']
    exact hIP K' K'' F.X F''.X F.π w'' w F.var F.idl hover ⟨_, htube.2.2.choose_spec.1, htube.2.2.choose_spec.2⟩ hres
  have heq : untiltIdealNorm F''.X F''.π (extendByTranscendental P T hT (teichmullerUntilt V P.ξ c)) = untiltIdealNorm F.X F.π P := by
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hw'', hnorm, ← GaussPoint.untiltIdealNorm_eq_idealNorm hw]
  refine ⟨GaussPoint.mem_untiltTube_of_mem_boundaryTube hw'' ⟨htube, ?_⟩, heq⟩
  rw [hnorm, ← GaussPoint.untiltIdealNorm_eq_idealNorm hw]
  exact hP.2.2.2

theorem torsorCenter_of_chartAxioms [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hCF : CubeFrameDescent.ExistsCubeFrame k)
    (hTo : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hBlowupCovered : BlowupOfWeightIdealProductIsCovered k) :
    CubeLiftHasCenterOnBlowup k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp c₀ hT hH hc₀ hcube
    P hP hPX
  obtain ⟨hloc, hAC, hCy, hp, hBO, hBig, hBig'', hr, hv'', hNq, hDq, hWp, hVpW, hVne, hVinv, hunit, -, -⟩ := id hH
  have hDom : IsDomain (UntiltRing V P.ξ) := (hCy P.ξ P.dist).2.1
  have hT0 : T ≠ 0 := fun h => hT (h ▸ isAlgebraic_zero)
  obtain ⟨hPR, h1π, ⟨_, ⟨R₁, hR₁, rfl⟩, hcen⟩, -⟩ := hP
  have hR₁' := hR₁
  obtain ⟨R', hR'V, -, -, -, -, -, -, hdom⟩ := hR₁'
  obtain ⟨m₁, m₂, hm₁, hm₂, hu'⟩ := hunit R' hR'V
  have hu1 : IsUnitIn R₁ (algebraMap K' K'' (m₂ / m₁) * T ^ r) := CubeVariety.isUnitIn_of_dominates hdom hu'
  have hm₁0 : m₁ ≠ 0 := by
    intro h; apply hu'.2.1; rw [h, div_zero, map_zero, zero_mul]
  have hm₂0 : m₂ ≠ 0 := by
    intro h; apply hu'.2.1; rw [h, zero_div, map_zero, zero_mul]
  have hρu : algebraMap K' K'' (m₁ / m₂) * (algebraMap K' K'' (m₂ / m₁) * T ^ r) = T ^ r := by
    rw [← mul_assoc, ← map_mul, show m₁ / m₂ * (m₂ / m₁) = 1 by field_simp, map_one, one_mul]
  obtain ⟨w, hw⟩ := hTo mt t K' p O V hCy P
  have hwc : w.IsCentredAt (comapBase (K := K') R₁) := (GaussPoint.isCenter_iff_isCenteredAt hw).1 hcen
  have hdownP : comapBase (K := K') R' ≤ P.R := fun x hx => hcen.1 (hdom.1 hx)
  have hm₁u : IsUnitIn P.R m₁ := isUnitIn_of_pullToExtension_eq_spanIn hB X'.F hNq hPR h1π hdownP hm₁0 hm₁
  have hm₂u : IsUnitIn P.R m₂ := isUnitIn_of_pullToExtension_eq_spanIn hB X'.F hDq hPR h1π hdownP hm₂0 hm₂
  have hρU : IsUnitIn w.R (m₁ / m₂) := by
    rw [hw.1]
    refine ⟨?_, div_ne_zero hm₁0 hm₂0, ?_⟩
    · rw [div_eq_mul_inv]; exact P.R.mul_mem hm₁u.1 hm₂u.2.2
    · rw [inv_div, div_eq_mul_inv]; exact P.R.mul_mem hm₂u.1 hm₁u.2.2
  obtain ⟨Jw, -, hWpe⟩ := hWp
  have hR'W := hVpW.1 hR'V
  rw [hWpe] at hR'W
  obtain ⟨Rc, hRcX, -, -, -, -, -, -, hdomc⟩ := hR'W
  have hTR₁ : T ∈ R₁ := hdom.1 (hdomc.1 (mem_of_mem_cube hB (hcube.2.2.1 ▸ hRcX)))
  have hρR₁ : m₁ / m₂ ∈ comapBase (K := K') R₁ := by
    show algebraMap K' K'' (m₁ / m₂) ∈ R₁
    have e : algebraMap K' K'' (m₁ / m₂) = T ^ r * (algebraMap K' K'' (m₂ / m₁) * T ^ r)⁻¹ := by
      rw [eq_comm, mul_inv_eq_iff_eq_mul₀ hu1.2.1]; exact hρu.symm
    rw [e]; exact R₁.mul_mem (R₁.pow_mem hTR₁ r) hu1.2.2
  have hwρle : w.v (m₁ / m₂) ≤ 1 := (hwc.2 _ hρR₁).1
  have hwρpos : 0 < w.v (m₁ / m₂) := by
    rcases (w.nonneg (m₁ / m₂)).lt_or_eq with h | h
    · exact h
    · exact absurd ((w.supp _ hρU.1).1 h.symm) (not_not.2 hρU)
  set Λ : ℝ := w.v (m₁ / m₂) ^ ((r : ℝ)⁻¹) with hΛdef
  have hΛpos : 0 < Λ := Real.rpow_pos_of_pos hwρpos _
  have hΛle : Λ ≤ 1 := Real.rpow_le_one (w.nonneg _) hwρle (inv_nonneg.2 (Nat.cast_nonneg _))
  have hΛr : Λ ^ r = w.v (m₁ / m₂) := Real.rpow_inv_natCast_pow (w.nonneg _) hr.ne'
  obtain ⟨c, hc⟩ := V.exists_val (Real.toNNReal Λ) (Real.toNNReal_pos.2 hΛpos) (Real.toNNReal_le_one.2 hΛle)
  have hcv : ((V.v c : NNReal) : ℝ) = Λ := by rw [hc, Real.coe_toNNReal _ hΛpos.le]
  have hc0 : c ≠ 0 := by
    intro h; rw [h, map_zero] at hcv; simp at hcv; exact hΛpos.ne' hcv.symm
  have htn := untiltFieldNorm_teichmullerUntilt V hCy P.dist c
  have ht0 : teichmullerUntilt V P.ξ c ≠ 0 := by
    intro h
    rw [h, ((hCy P.ξ P.dist).2.2.2.2.1 0).mpr rfl] at htn
    exact hc0 (V.eq_zero c htn.symm)
  obtain ⟨w'', hw''⟩ := hTo mt t K'' p O V hCy (extendByTranscendental P T hT (teichmullerUntilt V P.ξ c))
  have hres : ∀ g, w''.v (algebraMap K' K'' g) = w.v g := fun g => by
    rw [hw''.2, hw.2]; exact extendByTranscendental_seminorm_algebraMap P T hT _ g
  have hRin : ∀ g ∈ w.R, algebraMap K' K'' g ∈ w''.R := fun g hg => by
    rw [hw''.1]; exact algebraMap_mem_extensionSubalgebra P T hT _ (hw.1 ▸ hg)
  have hTu : IsUnitIn w''.R T := by rw [hw''.1]; exact isUnitIn_liftSupport_of_ne_zero P T hT ht0
  have hwT : w''.v T = Λ := by
    rw [hw''.2]
    unfold UntiltPoint.seminorm
    split_ifs with h1
    · show ((untiltFieldNorm V P.ξ (extensionHom P T hT _ ⟨T, h1⟩) : ℝ)) = _
      rw [extensionHom_element, htn, hcv]
    · exact absurd (element_mem_extensionSubalgebra P T hT (teichmullerUntilt V P.ξ c)) h1
  have hτ : w''.v T ^ r = w.v (m₁ / m₂) := by rw [hwT, hΛr]
  have hN : ∀ x : K', IsIntegral w.R x → x ∈ w.R := by
    rw [hw.1]
    have hvar := X'.F.var
    obtain ⟨⟨s, -, -, hch, hXe⟩, -⟩ := hvar
    have hS' := hPR
    rw [hXe] at hS'
    simp only [Set.mem_iUnion] at hS'
    obtain ⟨A', hA's, hSA'⟩ := hS'
    exact (hB.pt ⟨A', hch A' hA's, hSA'⟩).2.1
  obtain ⟨Bc, -, hBinv, hR₁B, hBsub⟩ := (hBlowupCovered K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp hH).2.2 R₁ hR₁
  have hBR₁ : Bc ≤ R₁ := (hB.spec_iff.1 hR₁B).2.1
  have hBb : ∀ b ∈ Bc, b ∈ w''.R ∧ w''.v b ≤ 1 := by
    refine homogeneous_induction X''.F.G hBinv (fun b => b ∈ w''.R ∧ w''.v b ≤ 1) ?_ ?_ ?_
    · intro e b hb hbe
      obtain ⟨g, n, hgn⟩ := exists_eq_mul_pow_of_mem_piece X' X'' hv'' hT0 hbe
      have := mem_point_and_toFun_le_one_of_homogeneous w w'' hr hres hRin hTu hτ hρU hN hu1 hρu hwc (hBR₁ hb) hgn
      exact ⟨this.1, this.2.1⟩
    · exact ⟨w''.R.zero_mem, by rw [localSeminorm_apply_zero]; norm_num⟩
    · intro x y hx hy
      exact ⟨w''.R.add_mem hx.1 hy.1, (w''.add _ hx.1 _ hy.1).trans (max_le hx.2 hy.2)⟩
  have hR₂ : localizationAt Bc (centerIdeal w'' Bc hBb) ∈ normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) := hBsub ⟨_, centerIdeal_isPrime w'' Bc hBb, rfl⟩
  have hcen₂ : w''.IsCentredAt (localizationAt Bc (centerIdeal w'' Bc hBb)) := isCentredAt_localizationAt_centerIdeal w'' Bc hBb
  have hR₂' := hR₂
  obtain ⟨R'', hR''V, -, -, -, -, -, -, hdom₂⟩ := hR₂'
  have hR''W := hVpW.1 hR''V
  rw [hWpe] at hR''W
  obtain ⟨Rc2, hRc2X, -, -, -, -, -, -, hdomc2⟩ := hR''W
  have hcenc : w''.IsCentredAt Rc2 := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.isCentredAt_of_dominates (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension.isCentredAt_of_dominates hcen₂ hdom₂) hdomc2
  have hsupp : w''.R ∈ X''.F.X := by
    rw [hcube.2.2.1, hw''.1]; exact liftSupport_mem_cube hB P T hT ht0 X'.F hPR h1π hcube.2.1 c₀
  have h1'' : (1 : K'') ∈ X''.F.π w''.R := by
    rw [hcube.2.2.2.1 _ hsupp]
    apply Submodule.subset_span
    refine ⟨1, ⟨P.R, hPR, ?_, h1π⟩, map_one _⟩
    rw [hw''.1]
    show Dominates (comapBase (K := K') (extensionSubalgebra P T hT _)) P.R
    rw [comapBase_extensionSubalgebra]
    exact ⟨le_rfl, subset_rfl⟩
  obtain ⟨F', hF'X, hF'π, hF'tube⟩ := hCF K' l X'.F c₀ hc₀ K'' T hcube.1 hcube.2.1
  have hX : X''.F.X = F'.X := hcube.2.2.1.trans hF'X.symm
  have htube' : w'' ∈ F'.tube F'.X := by
    refine ⟨hX ▸ hsupp, ?_, Rc2, hX ▸ hRc2X, hcenc⟩
    rw [hF'π _ (hX ▸ hsupp), ← hcube.2.2.2.1 _ hsupp]
    exact h1''
  rw [hF'tube] at htube'
  obtain ⟨-, w₀, hres₀, -, hle, -⟩ := htube'
  have hw₀ : w₀ = w := by
    refine localSeminorm_ext ?_ (fun f => ?_)
    · rw [hres₀.1, hw''.1, hw.1]; exact comapBase_extensionSubalgebra P T hT _
    · rw [hres₀.2, hres]
  rw [hw₀] at hle
  have hbound : untiltIdealNorm X'.F.X X'.F.π P ^ c₀ ≤ ((V.v c : NNReal) : ℝ) := by
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hw, ← FrameOverBase.idealNormPow k K' X'.F.X X'.F.π w c₀ X'.F.var X'.F.idl hc₀, hcv, ← hwT]
    exact hle
  refine ⟨c, hc0, hbound, ?_⟩
  intro _
  exact ⟨_, hR₂, (GaussPoint.isCenter_iff_isCenteredAt hw'').2 hcen₂⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem CubeFrameDescent.cubeWeightIdealBlowupDescends_of_torusUpDown (hA : IsEquivariantOfStableOnEquivariantBlowup k) (hIdl : WeightIdealProductIsCoherent k) (hInv : WeightIdealProductIsHomogeneous k) (hCo : WeightIdealProductIsCosupported k) (hIl : WeightIdealNormConstOnOpenMoves k)
    (hProd : WeightIdealProductNormConstOfFactors k) (hBlowupCovered : BlowupOfWeightIdealProductIsCovered k) (hUp : BlowupIsLogRegularPrincipal k) (hDown : TorusQuotientIsLogRegularPrincipal k) (hMod : TorusQuotientIsOpenInModelOfCube k)
    (hDesc : EquivariantTorusQuotientOfCube k) : CubeWeightIdealDescent.CubeWeightIdealBlowupDescends k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp c₀ H hSF hc hcube
  have hI := hIdl K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  have hG := hInv K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  have hC := hCo K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  have hStab : IsStableOn V t (some N) X'' Vp Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) :=
    ⟨hI, hG, hC, fun P hP Q hQ => hProd K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H P hP Q hQ
      (fun lw hlw => hIl K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H hSF lw hlw P hP Q hQ)⟩
  obtain ⟨hop, hne', hinv'⟩ := hBlowupCovered K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  have hU := hUp K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  have hDn := hDown K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  obtain ⟨hM, hAC, hCy, hp, hB, -, -, -, -, -, -, hWp, hVp, -, hinv, -, -, heq⟩ := id H
  have hEq : IsEquivariant V t (some N) X'' (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)) :=
    hA K K'' p O V κ red e mt s t φ hM hAC hCy ⟨F₀, hp.1, hp.2, fun R hR => (hB.2 R hR).2⟩ (some N) (l + 1) X'' hB Wp Vp
      (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)
      hWp hVp hinv heq ⟨hI, hG, hC⟩ hop hne' hinv' (fun R hR => (hU R hR).1)
      ⟨hI, hG, hC, fun P hP Q hQ => hStab.2.2.2 P (WeightIdealValueSet.untiltTube_normalizedBlowup_subset _ _ _ hP) Q hQ⟩
  exact ⟨hG, hC, hStab, hU, hDn, hMod K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp c₀ H hc hcube,
    hDesc K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp c₀ H hc hcube hEq (fun R hR => (hDn R hR).1)⟩

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k}
  {φ : k →+* k}

theorem CubeFrameDescent.cubeDescent_of_frobeniusLiftBase (hB : FrobeniusLiftBase k p κ red s t φ) (hFN : FiniteNormalization k) : EquivariantTorusQuotientOfCube k :=
  have hBa := BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB
  have hTo : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t := fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t
  have hCF := CubeFrameDescent.toricExtensionFrame_of_gradingExists k (BlowupFoundationsOfFrobeniusLift.toricExtensionGradingExists k hB) (BlowupFoundationsOfFrobeniusLift.toricExtensionDominatesUnique k hB) (BlowupFoundationsOfFrobeniusLift.toricExtensionIsVariety k hB hFN) (BlowupFoundationsOfFrobeniusLift.toricExtensionPreservesIdeals k hB hFN)
    (BlowupFoundationsOfFrobeniusLift.toricExtensionGoodOfPullUnit k hB) (BlowupFoundationsOfFrobeniusLift.toricExtensionTubeEq k hB hFN)
  have hBlowupCovered : BlowupOfWeightIdealProductIsCovered k := blowupOfWeightIdealProductIsCovered_of_varietyProperties k (BlowupFoundationsOfFrobeniusLift.varietyProperties k hB) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety k hB hFN) (BlowupFoundationsOfFrobeniusLift.openSubsetIsVariety k hB)
    (weightIdealProductIsCoherent_of_gradingProperties k hBa (BlowupFoundationsOfFrobeniusLift.gradingProperties k hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB)) (weightIdealProductIsHomogeneous_of_gradingProperties k hBa (BlowupFoundationsOfFrobeniusLift.gradingProperties k hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB))
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.equivariantTorusQuotientOfCube_of_existsLiftOfOpenMoveOfCube k hBa (BlowupFoundationsOfFrobeniusLift.varietyProperties k hB) (CubeExtensionSubalgebra.existsLiftOfOpenMoveOfCube_of_cubeExtensionMemTube k (CubeExtensionSubalgebra.toricExtensionTube_of_chartAxioms k hBa hCF hTo)
    (CubeExtensionSubalgebra.torsorCenter_of_chartAxioms k hBa hCF hTo hBlowupCovered) (ReductionsToLocalTilt.boundaryIdealStable_of_frobeniusLiftBase k hB hFN))

theorem cubeWeightIdealBlowupDescends_of_moveCondition (hB : FrobeniusLiftBase k p κ red s t φ) (hFN : FiniteNormalization k) (hOpenMovesSameCenter : OpenMovesHaveSameCenterAndMonomialNorm k)
    (hTor : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
      (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.WeightIdealNormConstantAlongMoves k p κ red s t φ)
    (hUG : BlowupIsLogRegular k) (hDG : TorusQuotientIsLogRegular k) : CubeWeightIdealDescent.CubeWeightIdealBlowupDescends k :=
  have hBa := BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB
  have hIdl : WeightIdealProductIsCoherent k := weightIdealProductIsCoherent_of_gradingProperties k hBa (BlowupFoundationsOfFrobeniusLift.gradingProperties k hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB)
  have hInv : WeightIdealProductIsHomogeneous k := weightIdealProductIsHomogeneous_of_gradingProperties k hBa (BlowupFoundationsOfFrobeniusLift.gradingProperties k hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB)
  CubeFrameDescent.cubeWeightIdealBlowupDescends_of_torusUpDown k (isEquivariantOfStableOnEquivariantBlowup_of_openMoves k hOpenMovesSameCenter) hIdl hInv (weightIdealProductIsCosupported_of_chartPointsLocal k hBa (BlowupFoundationsOfFrobeniusLift.varietyProperties k hB)) (weightIdealNormConstOnOpenMoves_of_weightIdealNormConstantAlongMoves k hBa hTor)
    (weightIdealProductNormConstOfFactors_of_valuativePointProperties k (fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t) (BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hB) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety k hB hFN) (BlowupFoundationsOfFrobeniusLift.openSubsetIsVariety k hB))
    (blowupOfWeightIdealProductIsCovered_of_varietyProperties k (BlowupFoundationsOfFrobeniusLift.varietyProperties k hB) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety k hB hFN) (BlowupFoundationsOfFrobeniusLift.openSubsetIsVariety k hB) hIdl hInv)
    (blowupIsLogRegularPrincipal_of_blowupIsLogRegular k hBa (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB) hUG) (torusQuotientIsLogRegularPrincipal_of_torusQuotientIsLogRegular k hBa (BlowupFoundationsOfFrobeniusLift.varietyProperties k hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB) hDG)
    (existsOpenModelOfCube_of_finiteNormalization k hB hFN) (CubeFrameDescent.cubeDescent_of_frobeniusLiftBase k hB hFN)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
