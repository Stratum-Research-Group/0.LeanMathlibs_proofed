import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

structure CubeTower (F₀ : EquivariantBoundaryVariety k K 0) where
  Kf : ℕ → Type u
  [instField : ∀ i, Field (Kf i)]
  [instAlgebraBaseRing : ∀ i, Algebra k (Kf i)]
  [instAlgebraFunctionField : ∀ i, Algebra K (Kf i)]
  [tow : ∀ i, IsScalarTower k K (Kf i)]
  [instAlgebraSucc : ∀ i, Algebra (Kf i) (Kf (i+1))]
  [towk : ∀ i, IsScalarTower k (Kf i) (Kf (i+1))]
  [towK : ∀ i, IsScalarTower K (Kf i) (Kf (i+1))]
  X' : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ i (Kf i)
  μ : ∀ i, Kf (i+1)
  v_last : ∀ i, (X' (i+1)).v (Fin.last i) = μ i
  v_cast : ∀ i (l : Fin i), (X' (i+1)).v l.castSucc = algebraMap (Kf i) (Kf (i+1)) ((X' i).v l)
  isCube : ∀ i, (X' (i+1)).F.X = cube (X' i).F.X (X' i).F.π 1 (μ i)
  isCubeOf : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame (X' i).F 1 (μ i) (X' (i+1)).F
  base_bij : Function.Bijective (algebraMap K (Kf 0))
  base_X : (X' 0).F.X = (fun A => mapToExtensionField (K' := Kf 0) A) '' F₀.X

attribute [instance] CubeTower.instField CubeTower.instAlgebraBaseRing CubeTower.instAlgebraFunctionField CubeTower.tow CubeTower.instAlgebraSucc CubeTower.towk
  CubeTower.towK
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
variable {m : ℕ}

def IsStableOnCube (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) (i : ℕ) (J : IdealSheaf k (T.Kf i)) : Prop :=
  IsStableOn V t (some B.N) (T.X' i) (T.X' i).F.X (T.X' i).F.X J

def CubeNormSphere {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) (i : ℕ) : Type u := {w : LocalSeminorm k (T.Kf i) // w ∈ (T.X' i).F.normSphere}

@[reducible] noncomputable def CubeNormSphere.topology {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) (i : ℕ) : TopologicalSpace (CubeNormSphere T i) :=
  TopologicalSpace.induced Subtype.val (T.X' i).F.topology

structure StableRationalIdeal (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) (i : ℕ) where
  J : IdealSheaf k (T.Kf i)
  D : ℕ
  hJ : IsStableOnCube V t B T i J
  hD : 1 ≤ D

noncomputable def logNorm {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F} {i : ℕ} (a : StableRationalIdeal V t B T i) (w : CubeNormSphere T i) : ℝ := Real.log (idealNorm (T.X' i).F.X a.J w.1) / a.D

def CubeStableModel (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) (i : ℕ) : Type u :=
  {I : IdealSheaf k (T.Kf i) // IsStableOnCube V t B T i I}

def cubeVariableIdeal {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) (i : ℕ) : IdealSheaf k (T.Kf (i+1)) := fun R => spanIn R {T.μ i}

def coordIdeal {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) : (i : ℕ) → Fin i → IdealSheaf k (T.Kf i)
  | 0 => fun l => l.elim0
  | i+1 => Fin.lastCases (cubeVariableIdeal T i) (fun l => pullToExtension (T.X' i).F.X (coordIdeal T i l))

structure BaseGermAxioms (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) : Prop where
  cpt : ∀ i, @CompactSpace (CubeNormSphere T i) (CubeNormSphere.topology T i)
  t2 : ∀ i, @T2Space (CubeNormSphere T i) (CubeNormSphere.topology T i)
  res_L : ∀ i (w : CubeNormSphere T (i+1)), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield w.1 ∈ (T.X' i).F.normSphere
  res_cont : ∀ i, @Continuous (CubeNormSphere T (i+1)) (LocalSeminorm k (T.Kf i)) (CubeNormSphere.topology T (i+1)) (T.X' i).F.topology (fun w => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield w.1)
  lg_cont : ∀ i (a : StableRationalIdeal V t B T i), @Continuous _ _ (CubeNormSphere.topology T i) _ (logNorm a)
  stab_one : ∀ i, IsStableOnCube V t B T i unitIdeal
  stab_pi : ∀ i, IsStableOnCube V t B T i (T.X' i).F.π
  stab_mu : ∀ i, IsStableOnCube V t B T (i+1) (cubeVariableIdeal T i)
  stab_mul : ∀ i a b, IsStableOnCube V t B T i a → IsStableOnCube V t B T i b → IsStableOnCube V t B T i (idealMul a b)
  stab_add : ∀ i a b, IsStableOnCube V t B T i a → IsStableOnCube V t B T i b → IsStableOnCube V t B T i (idealAdd a b)
  stab_pow : ∀ i a (n : ℕ), IsStableOnCube V t B T i a → IsStableOnCube V t B T i (idealPow a n)
  stab_pull : ∀ i a, IsStableOnCube V t B T i a → IsStableOnCube V t B T (i+1) (pullToExtension (T.X' i).F.X a)
  norm_pos : ∀ i a, IsStableOnCube V t B T i a → ∀ w : CubeNormSphere T i, 0 < idealNorm (T.X' i).F.X a w.1 ∧ idealNorm (T.X' i).F.X a w.1 ≤ 1
  norm_one : ∀ i (w : CubeNormSphere T i), idealNorm (T.X' i).F.X unitIdeal w.1 = 1
  norm_mul : ∀ i a b, IsStableOnCube V t B T i a → IsStableOnCube V t B T i b → ∀ w : CubeNormSphere T i,
    idealNorm (T.X' i).F.X (idealMul a b) w.1 = idealNorm (T.X' i).F.X a w.1 * idealNorm (T.X' i).F.X b w.1
  norm_add : ∀ i a b, IsStableOnCube V t B T i a → IsStableOnCube V t B T i b → ∀ w : CubeNormSphere T i,
    idealNorm (T.X' i).F.X (idealAdd a b) w.1 = max (idealNorm (T.X' i).F.X a w.1) (idealNorm (T.X' i).F.X b w.1)
  norm_pow : ∀ i a (n : ℕ), IsStableOnCube V t B T i a → ∀ w : CubeNormSphere T i,
    idealNorm (T.X' i).F.X (idealPow a n) w.1 = idealNorm (T.X' i).F.X a w.1 ^ n
  norm_pull : ∀ i a, IsStableOnCube V t B T i a → ∀ w : CubeNormSphere T (i+1),
    idealNorm (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X a) w.1 = idealNorm (T.X' i).F.X a (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield w.1)
  ps_sub : ∀ i (s : CubeStableModel V t B T i) J, IsStableOnCube V t B T i J → ∀ w : CubeNormSphere T i,
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 J w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1
  ps_idl : ∀ i (s : CubeStableModel V t B T i) (w : CubeNormSphere T i), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1 →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 s.1 w.1
  ps_pi : ∀ i (s : CubeStableModel V t B T i) (w : CubeNormSphere T i), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1 →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 (T.X' i).F.π w.1
  ps_crd : ∀ i (s : CubeStableModel V t B T i) (l : Fin i) (w : CubeNormSphere T i), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1 →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 (coordIdeal T i l) w.1
  ps_trans : ∀ i (s s₂ : CubeStableModel V t B T i) J, IsStableOnCube V t B T i J → ∀ w : CubeNormSphere T i,
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₂.1 s.1 w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 J w.1 →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s₂.1 J w.1
  ps_mul : ∀ i (s : CubeStableModel V t B T i) a b, IsStableOnCube V t B T i a → IsStableOnCube V t B T i b → ∀ w : CubeNormSphere T i,
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 (idealMul a b) w.1 ↔
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a w.1 ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b w.1)
  ps_sup : ∀ i (s : CubeStableModel V t B T i) a b, IsStableOnCube V t B T i a → IsStableOnCube V t B T i b → ∀ w : CubeNormSphere T i,
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b w.1 →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 (idealAdd a b) w.1
  ps_pow : ∀ i (s : CubeStableModel V t B T i) a (n : ℕ), IsStableOnCube V t B T i a → 0 < n → ∀ w : CubeNormSphere T i,
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 (idealPow a n) w.1 ↔ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a w.1)
  ps_loc : ∀ i (s : CubeStableModel V t B T i) (a b J J' : StableRationalIdeal V t B T i) (w : CubeNormSphere T i),
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 →
    (∀ w', logNorm a w' - logNorm b w' = logNorm a w - logNorm b w → logNorm J w' = logNorm J' w') →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 J.J w.1 → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 J'.J w.1
  ps_up : ∀ i (s : CubeStableModel V t B T i) J, IsStableOnCube V t B T i J → ∀ w : CubeNormSphere T (i+1),
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' i).F s.1 J (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield w.1) →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsSeenMonomiallyAt (T.X' (i+1)).F (pullToExtension (T.X' i).F.X s.1) (pullToExtension (T.X' i).F.X J) w.1
end

export Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (restrictToSubfield blowupLogRegularLocus IsSeenMonomiallyAt)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
