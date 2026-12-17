import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.CubeLevelIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeTowerMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.CubeLevelIdeal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem existsEquivariantCubeLeafOverWall_of_existsEquivariantLeaf [FaithfulSMul k K] (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hp : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k)
    (hNV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k) (h : BaseGermAxioms V t B T) (hL : ExistsEquivariantLeaf V t B T) : ExistsEquivariantCubeLeafOverWall V t B T := by
  intro i a b J Ξ
  have : FaithfulSMul k (T.Kf i) := DescentUnitLocus.faithfulSMul_field T i
  have : FaithfulSMul k (T.Kf (i+1)) := DescentUnitLocus.faithfulSMul_field T (i+1)
  have hst := isStableOnCube_productWithLevelIdeal h a b J
  rcases hL (i+1) Ξ (productWithLevelIdeal a b J) ⟨hst.1, hst.2.1, hst.2.2.1⟩ with h0 | ⟨I0, L, hLf, hEq, hc, hpr, hsp, hPS, hPV⟩
  · exact Or.inl fun w u _ ha _ _ => h0 u (h.ps_sub (i+1) Ξ _ (h.stab_pull i _ a.hJ) u ha)
  refine Or.inr ⟨I0, L, hLf, hEq, fun w u hw ha hbb hJ => ?_⟩
  have hps := isSeenMonomiallyAt_productWithLevelIdeal h a b J Ξ u ha hbb hJ
  have h1 := h.ps_sub (i+1) Ξ _ hst u hps
  obtain ⟨R, hRL, hcR⟩ := hc u h1
  have hprin := hpr u h1 hps R hRL hcR
  have hRn : R ∈ normalizedBlowup (T.X' (i+1)).F.X I0.1 := hLf.2.1.1 hRL
  obtain ⟨Rx, hRx, -, -, -, -, -, -, hdx⟩ := hRn
  have hl : IsLocalSubalgebra R := hp.cen_loc hcR
  have hcube := T.isCubeOf i
  have hov : ∀ R' ∈ (T.X' (i+1)).F.X, ∃ R0 ∈ (T.X' i).F.X, Dominates (comapBase (K := T.Kf i) R') R0 := by
    intro R' hR'
    rw [hcube.2.2.1] at hR'
    obtain ⟨-, R0, hR0, hd0, -⟩ := toricExtensionDominatesUnique k hb hv (T.Kf i) i (T.X' i).F 1 one_pos (T.Kf (i+1)) (T.μ i)
      hcube.1 hcube.2.1 R' hR'
    exact ⟨R0, hR0, hd0⟩
  have hpu : ∀ G : IdealSheaf k (T.Kf i),
      pullback (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X G) R = pullToExtension (T.X' i).F.X G R :=
    fun G => Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.LevelIdealStability.pullback_pullToExtension hv hI (T.X' i).F.var (T.X' (i+1)).F.var hov G hRx hl hdx
  have hsubR : ∀ G, IsStableOnCube V t B T (i+1) G → pullback (T.X' (i+1)).F.X G R ⊆ (R : Set (T.Kf (i+1))) := fun G hG => by
    rw [hI.pull_at (T.X' (i+1)).F.var hRx hl hdx]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_subset_of_subset (fun x hx => hdx.1 (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.idealSheaf_subset_of_isCoherentIdeal _ G (T.X' (i+1)).F.var hG.1 Rx hRx hx))
  obtain ⟨hP1, hP2⟩ := PrincipalPullbackProducts.principal_pullback_of_principal_pullback_mul hI hp hcR hRx hdx
    (h.stab_mul _ _ _ (isStableOnCube_pullToExtension_idealPow h a b.D) (isStableOnCube_pullToExtension_idealPow h b a.D)).1
    (h.stab_mul _ _ _ (h.stab_pull i _ J.hJ) (isStableOnCube_levelIdeal h a b)).1 hprin
  obtain ⟨⟨a', hA⟩, ⟨b', hB⟩⟩ := PrincipalPullbackProducts.principal_pullback_of_principal_pullback_mul hI hp hcR hRx hdx (isStableOnCube_pullToExtension_idealPow h a b.D).1
    (isStableOnCube_pullToExtension_idealPow h b a.D).1 hP1
  obtain ⟨⟨gJ, hgJ⟩, ⟨g, hg⟩⟩ := PrincipalPullbackProducts.principal_pullback_of_principal_pullback_mul hI hp hcR hRx hdx (h.stab_pull i _ J.hJ).1
    (isStableOnCube_levelIdeal h a b).1 hP2
  have hmu1 : pullback (T.X' (i+1)).F.X (cubeVariableIdeal T i) R = spanIn R {T.μ i} := by
    rw [hI.pull_at (T.X' (i+1)).F.var hRx hl hdx]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.spanIn_spanIn hdx.1 _
  have hM : pullback (T.X' (i+1)).F.X (idealPow (cubeVariableIdeal T i) (a.D * b.D)) R = spanIn R {T.μ i ^ (a.D * b.D)} := by
    rw [(hI.pull_ops (I := cubeVariableIdeal T i) (J := cubeVariableIdeal T i) (T.X' (i+1)).F.var hl ⟨Rx, hRx, hdx⟩).2.2]
    exact RatioLevelIdeal.idealPow_eq_spanIn_pow hmu1 _
  have hMB : pullback (T.X' (i+1)).F.X (idealMul (idealPow (cubeVariableIdeal T i) (a.D * b.D)) (pullToExtension (T.X' i).F.X (idealPow b.J a.D))) R =
      spanIn R {T.μ i ^ (a.D * b.D) * b'} := by
    rw [(hI.pull_ops (T.X' (i+1)).F.var hl ⟨Rx, hRx, hdx⟩).1]
    exact RatioLevelIdeal.idealMul_eq_spanIn_mul hM hB
  have hlev : pullback (T.X' (i+1)).F.X (CubeLevelIdeal.levelIdeal a b) R = spanIn R {a', T.μ i ^ (a.D * b.D) * b'} := by
    unfold CubeLevelIdeal.levelIdeal
    rw [(hI.pull_ops (T.X' (i+1)).F.var hl ⟨Rx, hRx, hdx⟩).2.1, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LexGrading.idealAdd_eq_spanIn_union hA hMB, Set.singleton_union]
  have hNVr := hNV (T.Kf (i+1)) (i+1) (T.X' (i+1)).F _ _ (T.X' (i+1)).F.var (T.X' (i+1)).F.inv hLf.1.1 hLf.1.2.1
  have hRn' : R ∈ normalizedBlowup (T.X' (i+1)).F.X I0.1 := hLf.2.1.1 hRL
  have hover : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup (T.X' (i+1)).F.X I0.1) (T.X' (i+1)).F.X := fun R' hR' => by
    obtain ⟨R'', hR'', -, -, -, -, -, -, hd⟩ := hR'; exact ⟨R'', hR'', hd⟩
  have hnorm : ∀ (G : IdealSheaf k (T.Kf (i+1))) (x : T.Kf (i+1)), IsStableOnCube V t B T (i+1) G →
      pullback (T.X' (i+1)).F.X G R = spanIn R {x} → u.1.v x = idealNorm (T.X' (i+1)).F.X G u.1 := by
    intro G x hG hx
    have hxR : x ∈ R := hsubR G hG (by rw [hx]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn _ _ (Set.mem_singleton x))
    obtain ⟨⟨y, hy, hye⟩, -⟩ := hp.norm hNVr.1 hRn' hcR (Set.finite_singleton x) (Set.singleton_nonempty x)
      (Set.singleton_subset_iff.2 hxR) hx
    rw [Set.mem_singleton_iff] at hy; subst hy
    rw [← hye]; exact hp.norm_pull (T.X' (i+1)).F.var hNVr.1 hover hG.1 ⟨R, hRn', hcR⟩
  have hval : ∀ (c : StableRationalIdeal V t B T i) (n : ℕ) (x : T.Kf (i+1)),
      pullback (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X (idealPow c.J n)) R = spanIn R {x} →
      u.1.v x = idealNorm (T.X' i).F.X c.J w.1 ^ n := by
    intro c n x hx
    rw [hnorm _ x (isStableOnCube_pullToExtension_idealPow h c n) hx, h.norm_pull i _ (h.stab_pow i _ n c.hJ) u,
      h.norm_pow i c.J n c.hJ ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield u.1, h.res_L i u⟩]
    show idealNorm (T.X' i).F.X c.J (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield u.1) ^ n = _
    rw [hw.1]
  have hmem : ∀ G (x : T.Kf (i+1)), IsStableOnCube V t B T (i+1) G → pullback (T.X' (i+1)).F.X G R = spanIn R {x} → x ∈ R :=
    fun G x hG hx => hsubR G hG (by rw [hx]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn _ _ (Set.mem_singleton x))
  refine ⟨⟨R, hRL, hcR, ⟨?_, a', b', g, hmem _ _ (isStableOnCube_pullToExtension_idealPow h a b.D) hA, hmem _ _ (isStableOnCube_pullToExtension_idealPow h b a.D) hB,
    by rw [← hpu]; exact hA, by rw [← hpu]; exact hB, by rw [← hlev]; exact hg, hval a b.D a' hA,
    hval b a.D b' hB⟩, ⟨gJ, by rw [← hpu]; exact hgJ⟩⟩, ?_, ?_⟩
  · have hRx' := hRx
    rw [hcube.2.2.1] at hRx'
    exact hdx.1 (CubeExtension.generator_mem_of_mem_cube hRx')
  · exact hPS u (PrincipalPullbackProducts.mem_tube_of_mem_normSphere_of_isCenteredAt u.2 hRL hcR) I0.1 hLf.1
      (hPV u R hRL hcR I0.1 hLf.1 (hNVr.2.2.1 R hRn'))
  · obtain ⟨gx, hgx⟩ := hsp R hRL
    have hQ : (T.X' (i+1)).F.IsAdmissibleIdeal (T.X' (i+1)).F.X Ξ.1 := ⟨Ξ.2.1, Ξ.2.2.1, Ξ.2.2.2.1⟩
    have hgm := LevelIdealStability.mem_boundaryMonoid_of_pullback_eq_spanIn hv hI (T.X' (i+1)).F hQ hRx hl hdx hgx
    have hgI : gx ∈ pullback (T.X' (i+1)).F.X Ξ.1 R := by rw [hgx]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn _ _ (Set.mem_singleton gx)
    refine ⟨R, ⟨hRn', PrincipalPullbackProducts.good_of_snc (hLf.2.2.2.2 R hRL)⟩, hcR, {gx}, ?_, ?_, ?_⟩
    · rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hgm
    · rw [Finset.coe_singleton, hgx]
    · intro m hm
      rw [Finset.mem_singleton] at hm; subst hm
      exact (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.mem_and_le_idealNorm_of_mem_pullback _ _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.idealSheaf_subset_of_isCoherentIdeal _ _ (T.X' (i+1)).F.var Ξ.2.1) u.1 R hcR _ hgI).2
end

theorem existsEquivariantCubeLeafOverWallForAllBases_of_leaf (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k) (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k)
    (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hp : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hNV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety k)
    (hLA : ExistsEquivariantLeafForAllBases k p κ red s t φ) : ExistsEquivariantCubeLeafOverWallForAllBases k p κ red s t φ := by
  intro hk K _ _ _ O _ _ _ V B T hG hV hB
  exact existsEquivariantCubeLeafOverWall_of_existsEquivariantLeaf hb hv hI hp hNV hG (hLA hk K O V B T hG hV hB)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
