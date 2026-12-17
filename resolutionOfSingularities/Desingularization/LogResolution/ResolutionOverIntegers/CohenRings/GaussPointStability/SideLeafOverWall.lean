import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeStableModel
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SliceFromGeometricInputs
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SideLevelIdeal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SideLevelIdeal.CubeStableModel
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

theorem existsSideLeafOverWall_of_existsEquivariantLeaf [FaithfulSMul k K] [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e : ℕ}
    {s : Fin e → k} {φ : k →+* k} {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}
    (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry.GeometricInputs k t) (hFO : FrameOfHomogeneousOpen k) (hCV : ToricExtensionIsVariety k) (hCOv : ToricExtensionDominatesUnique k) (hCG : ToricExtensionGradingExists k) (hCN : ToricExtensionBlowupComm k)
    (hCG2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularOfCube k t) (hTP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase k t) (hMI : MonomialIdealInvariant k) (hEquivClosedMonomialBlowup : EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) (hCL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices.ExistsCubeLiftWithNorm k)
    (hk : FrobeniusLiftBase k p κ red s t φ) (hV : IsGoodPerfectValuation k p κ t V B) (hB : IsAdmissibleBase k p t B) (hG : BaseGermAxioms V t B T)
    (hLeaf : ExistsEquivariantLeaf V t B T) : ExistsSideLeafOverWall V t B T := by
  intro i a b s₀
  have := DescentUnitLocus.faithfulSMul_field T i
  have := DescentUnitLocus.faithfulSMul_field T (i+1)
  by_cases hex : ∃ w : CubeNormSphere T i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀.1 a.J w.1 ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₀.1 b.J w.1
  swap
  · exact Or.inl fun w ha hb => hex ⟨w, ha, hb⟩
  obtain ⟨w0, hw0a, hw0b⟩ := hex
  obtain ⟨sU, L, Ut, -, -, hU, hsp, hmono, hPS, hcen, hssU⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SideLevelIdeal.CubeStableModel.exists_sub_regularInvariantOpen_powMonomial H hG hLeaf a b s₀ w0 hw0a hw0b
  obtain ⟨R0, hR0, hc0⟩ := hcen w0 hw0a hw0b
  have hC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SideLevelIdeal.CubeStableModel.cubeProperties_of_isRegularInvariantOpenOfModel H hFO hCV hCOv hCG hCN hCG2 hEquivClosedMonomialBlowup hCL hk hV hB hG a b sU Ut hU hmono w0 R0 hR0 hc0
  obtain ⟨Is, mm0, hLeafS, hMono, hVs, hcenV, hPSdown, hover, hPSV⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SideLevelIdeal.CubeStableModel.exists_cubeStableModel_succ_of_cubeProperties H hTP hMI hk hV hB hG a b sU Ut hC
  right
  refine ⟨Is, normalizedBlowup (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) mm0, hLeafS,
    ⟨sU, Ut, mm0, hU, hsp, hmono, hPS, hcen, hMono, rfl, hVs⟩, ?_⟩
  intro w u hW ha hb
  obtain ⟨R, hRU, c⟩ := hcen w ha hb
  have hres : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf i) u.1 = w.1 := hW.1
  obtain ⟨R', hR'Cu, c'⟩ := hC.cen u R hRU (by rw [hres]; exact c)
  obtain ⟨R'', hR''Vs, c''⟩ := hcenV u R' hR'Cu c'
  have hIsQ : (T.X' (i+1)).F.IsAdmissibleIdeal (T.X' (i+1)).F.X Is.1 := ⟨Is.2.1, Is.2.2.1, Is.2.2.2.1⟩
  have hupS : IsStableOnCube V t B T (i+1) (pullToExtension (T.X' i).F.X s₀.1) := hG.stab_pull i _ s₀.2
  have hupQ : (T.X' (i+1)).F.IsAdmissibleIdeal (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X s₀.1) := ⟨hupS.1, hupS.2.1, hupS.2.2.1⟩
  have hIsP : IsPrincipalAt (pullback (T.X' (i+1)).F.X Is.1) R'' :=
    (H.normalizedBlowupProperties.var (T.X' (i+1)).F.var hIsQ.1).2.2.1 R'' (hLeafS.2.1.1 hR''Vs)
  have hsP : IsPrincipalAt (pullback (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X s₀.1)) R'' := by
    obtain ⟨hloc, R'₁, hR'₁, hd⟩ := hover R'' hR''Vs
    obtain ⟨hlS, R₀, hR₀, hSd, hl₀, R₃, hR₃, hdS3, R₁, hR₁, hd₁, hd31, hloc3⟩ := hC.above R'₁ hR'₁ R'' hloc hd
    obtain ⟨g, hg⟩ := hsp R₃ hR₃
    have e1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.pullback_pullToExtension (J := s₀.1) H.var H.idls (T.X' i).F.var (T.X' (i+1)).F.var hR₀ hloc hSd
      hlS hl₀ hR₁ hd₁
    have e2 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.pullToExtension_eq_spanIn_singleton_of_pullback H.var H.idls (T.X' i).F.var hlS hR₁ hd31 hloc3 hdS3 hg
    exact ⟨_, e1.trans e2⟩
  refine ⟨⟨R'', hR''Vs, c''⟩, ?_, ?_⟩
  · have h1 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F (pullToExtension (T.X' i).F.X sU.1) Is.1 u.1 :=
      hPSdown u R' hR'Cu c' Is.1 hIsQ (hPSV u R'' hR''Vs c'' Is.1 hIsQ hIsP)
    have h2 : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F (pullToExtension (T.X' i).F.X s₀.1) (pullToExtension (T.X' i).F.X sU.1) u.1 :=
      hG.ps_up i s₀ sU.1 sU.2 u (by rw [hres]; exact hssU w ha hb)
    exact hG.ps_trans (i+1) ⟨pullToExtension (T.X' i).F.X sU.1, hG.stab_pull i _ sU.2⟩
      ⟨pullToExtension (T.X' i).F.X s₀.1, hupS⟩ Is.1 Is.2 u h2 h1
  · exact (monomialCondition_iff_on_blowup _ _ _ _).2 (monomialConditionOn_mono hLeafS.2.1.1 (hPSV u R'' hR''Vs c'' _ hupQ hsP))

end

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k)

theorem existsSideLeafOverWallForAllBases_of_equivariantLeaf (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry.GeometricInputs k t) (hFO : FrameOfHomogeneousOpen k) (hCV : ToricExtensionIsVariety k) (hCOv : ToricExtensionDominatesUnique k)
    (hCG : ToricExtensionGradingExists k) (hCN : ToricExtensionBlowupComm k) (hCG2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularOfCube k t) (hTP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase k t) (hMI : MonomialIdealInvariant k) (hEquivClosedMonomialBlowup : EquivariantClosedUnderOpenAndMonomialBlowupOverBase k)
    (hCL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices.ExistsCubeLiftWithNorm k) (hLA : ExistsEquivariantLeafForAllBases k p κ red s t φ) : ExistsSideLeafOverWallForAllBases k p κ red s t φ := by
  intro hk K _ _ _ O _ _ _ V B T hG hV hB
  exact existsSideLeafOverWall_of_existsEquivariantLeaf H hFO hCV hCOv hCG hCN hCG2 hTP hMI hEquivClosedMonomialBlowup hCL hk hV hB hG (hLA hk K O V B T hG hV hB)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SliceFromGeometricInputs
