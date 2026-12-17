import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.SideLeafGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorusDescentFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.StableOnTower
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.CubeLevelIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem isSeenMonomiallyAt_of_idealNorm_eq (h : BaseGermAxioms V t B T) {i : ℕ} (s : CubeStableModel V t B T i) {J J' : IdealSheaf k (T.Kf i)} (hJ : IsStableOnCube V t B T i J)
    (hJ' : IsStableOnCube V t B T i J') (he : ∀ w : CubeNormSphere T i, idealNorm (T.X' i).F.X J w.1 = idealNorm (T.X' i).F.X J' w.1)
    (w : CubeNormSphere T i) (hp : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 J w.1) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 J' w.1 := by
  let a : StableRationalIdeal V t B T i := ⟨J, 1, hJ, le_rfl⟩
  let a' : StableRationalIdeal V t B T i := ⟨J', 1, hJ', le_rfl⟩
  exact h.ps_loc i s a a a a' w hp hp (fun w' _ => by
    show Real.log (idealNorm _ J w'.1) / ((1 : ℕ) : ℝ) = Real.log (idealNorm _ J' w'.1) / ((1 : ℕ) : ℝ)
    rw [he w']) hp

theorem isSeenMonomiallyAt_pullToExtension_idealPow (h : BaseGermAxioms V t B T) {i : ℕ} (s : CubeStableModel V t B T (i+1)) {J : IdealSheaf k (T.Kf i)} (hJ : IsStableOnCube V t B T i J)
    {n : ℕ} (hn : 0 < n) (u : CubeNormSphere T (i+1)) (hp : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F s.1 (pullToExtension (T.X' i).F.X J) u.1) :
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F s.1 (pullToExtension (T.X' i).F.X (idealPow J n)) u.1 := by
  have h1 := (h.ps_pow (i+1) s _ n (h.stab_pull i J hJ) hn u).2 hp
  refine isSeenMonomiallyAt_of_idealNorm_eq h s (h.stab_pow (i+1) _ n (h.stab_pull i J hJ)) (h.stab_pull i _ (h.stab_pow i J n hJ)) ?_ u h1
  intro u'
  rw [h.norm_pow (i+1) _ n (h.stab_pull i J hJ) u', h.norm_pull i J hJ u',
    h.norm_pull i _ (h.stab_pow i J n hJ) u', h.norm_pow i J n hJ ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield u'.1, h.res_L i u'⟩]

theorem coordIdeal_last_eq_cubeVariableIdeal (i : ℕ) : coordIdeal T (i+1) (Fin.last i) = cubeVariableIdeal T i := by
  simp [coordIdeal]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

def levelIdeal {i : ℕ} (a b : StableRationalIdeal V t B T i) : IdealSheaf k (T.Kf (i+1)) :=
  idealAdd (pullToExtension (T.X' i).F.X (idealPow a.J b.D))
    (idealMul (idealPow (cubeVariableIdeal T i) (a.D * b.D)) (pullToExtension (T.X' i).F.X (idealPow b.J a.D)))

def productWithLevelIdeal {i : ℕ} (a b J : StableRationalIdeal V t B T i) : IdealSheaf k (T.Kf (i+1)) :=
  idealMul (idealMul (pullToExtension (T.X' i).F.X (idealPow a.J b.D)) (pullToExtension (T.X' i).F.X (idealPow b.J a.D)))
    (idealMul (pullToExtension (T.X' i).F.X J.J) (levelIdeal a b))

theorem isStableOnCube_pullToExtension_idealPow (h : BaseGermAxioms V t B T) {i : ℕ} (a : StableRationalIdeal V t B T i) (n : ℕ) :
    IsStableOnCube V t B T (i+1) (pullToExtension (T.X' i).F.X (idealPow a.J n)) := h.stab_pull i _ (h.stab_pow i _ n a.hJ)

theorem isStableOnCube_idealPow_cubeVariableIdeal (h : BaseGermAxioms V t B T) (i n : ℕ) : IsStableOnCube V t B T (i+1) (idealPow (cubeVariableIdeal T i) n) :=
  h.stab_pow (i+1) _ n (h.stab_mu i)

theorem isStableOnCube_cubeVariableIdeal_pow_mul_pullToExtension (h : BaseGermAxioms V t B T) {i : ℕ} (a b : StableRationalIdeal V t B T i) :
    IsStableOnCube V t B T (i+1) (idealMul (idealPow (cubeVariableIdeal T i) (a.D * b.D)) (pullToExtension (T.X' i).F.X (idealPow b.J a.D))) :=
  h.stab_mul _ _ _ (isStableOnCube_idealPow_cubeVariableIdeal h i _) (isStableOnCube_pullToExtension_idealPow h b a.D)

theorem isStableOnCube_levelIdeal (h : BaseGermAxioms V t B T) {i : ℕ} (a b : StableRationalIdeal V t B T i) : IsStableOnCube V t B T (i+1) (levelIdeal a b) :=
  h.stab_add _ _ _ (isStableOnCube_pullToExtension_idealPow h a b.D) (isStableOnCube_cubeVariableIdeal_pow_mul_pullToExtension h a b)

theorem isStableOnCube_productWithLevelIdeal (h : BaseGermAxioms V t B T) {i : ℕ} (a b J : StableRationalIdeal V t B T i) : IsStableOnCube V t B T (i+1) (productWithLevelIdeal a b J) :=
  h.stab_mul _ _ _ (h.stab_mul _ _ _ (isStableOnCube_pullToExtension_idealPow h a b.D) (isStableOnCube_pullToExtension_idealPow h b a.D))
    (h.stab_mul _ _ _ (h.stab_pull i _ J.hJ) (isStableOnCube_levelIdeal h a b))

theorem isSeenMonomiallyAt_productWithLevelIdeal (h : BaseGermAxioms V t B T) {i : ℕ} (a b J : StableRationalIdeal V t B T i) (s : CubeStableModel V t B T (i+1)) (u : CubeNormSphere T (i+1))
    (ha : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F s.1 (pullToExtension (T.X' i).F.X a.J) u.1)
    (hb : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F s.1 (pullToExtension (T.X' i).F.X b.J) u.1)
    (hJ : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F s.1 (pullToExtension (T.X' i).F.X J.J) u.1) :
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F s.1 (productWithLevelIdeal a b J) u.1 := by
  have hDa := a.hD
  have hDb := b.hD
  have hA := isSeenMonomiallyAt_pullToExtension_idealPow h s a.hJ (n := b.D) (by omega) u ha
  have hB := isSeenMonomiallyAt_pullToExtension_idealPow h s b.hJ (n := a.D) (by omega) u hb
  have h1 := h.ps_sub (i+1) s _ (h.stab_pull i _ a.hJ) u ha
  have hmu : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F s.1 (cubeVariableIdeal T i) u.1 := by
    have := h.ps_crd (i+1) s (Fin.last i) u h1; rwa [coordIdeal_last_eq_cubeVariableIdeal] at this
  have hM : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F s.1 (idealPow (cubeVariableIdeal T i) (a.D * b.D)) u.1 :=
    (h.ps_pow (i+1) s _ _ (h.stab_mu i) (Nat.mul_pos (by omega) (by omega)) u).2 hmu
  have hMB := (h.ps_mul (i+1) s _ _ (isStableOnCube_idealPow_cubeVariableIdeal h i _) (isStableOnCube_pullToExtension_idealPow h b a.D) u).2 ⟨hM, hB⟩
  have hlev : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F s.1 (levelIdeal a b) u.1 :=
    h.ps_sup (i+1) s _ _ (isStableOnCube_pullToExtension_idealPow h a b.D) (isStableOnCube_cubeVariableIdeal_pow_mul_pullToExtension h a b) u hA hMB
  exact (h.ps_mul (i+1) s _ _ (h.stab_mul _ _ _ (isStableOnCube_pullToExtension_idealPow h a b.D) (isStableOnCube_pullToExtension_idealPow h b a.D))
    (h.stab_mul _ _ _ (h.stab_pull i _ J.hJ) (isStableOnCube_levelIdeal h a b)) u).2
    ⟨(h.ps_mul (i+1) s _ _ (isStableOnCube_pullToExtension_idealPow h a b.D) (isStableOnCube_pullToExtension_idealPow h b a.D) u).2 ⟨hA, hB⟩,
     (h.ps_mul (i+1) s _ _ (h.stab_pull i _ J.hJ) (isStableOnCube_levelIdeal h a b) u).2 ⟨hJ, hlev⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.CubeLevelIdeal
