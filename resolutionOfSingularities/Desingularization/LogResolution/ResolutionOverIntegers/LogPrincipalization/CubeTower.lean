import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

structure CubeTower (F₀ : EquivariantBoundaryVariety k K 0) where
  Kf : ℕ → Type u
  [instField : ∀ i, Field (Kf i)]
  [instAlgebra : ∀ i, Algebra k (Kf i)]
  [instAlgebraField : ∀ i, Algebra K (Kf i)]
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

attribute [instance] CubeTower.instField CubeTower.instAlgebra CubeTower.instAlgebraField CubeTower.tow CubeTower.instAlgebraSucc CubeTower.towk
  CubeTower.towK
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def restrictToSubfield (w' : LocalSeminorm k K') : LocalSeminorm k K where
  R := comapBase w'.R
  v f := w'.v (algebraMap K K' f)
  junk x hx := w'.junk _ (by
    intro h; apply hx; show (IsScalarTower.toAlgHom k K K') x ∈ w'.R
    rw [IsScalarTower.coe_toAlgHom']; exact h)
  nonneg x := w'.nonneg _
  one := by rw [map_one]; exact w'.one
  mul x hx y hy := by
    have hx' : algebraMap K K' x ∈ w'.R := by
      have := hx; change (IsScalarTower.toAlgHom k K K') x ∈ w'.R at this
      rwa [IsScalarTower.coe_toAlgHom'] at this
    have hy' : algebraMap K K' y ∈ w'.R := by
      have := hy; change (IsScalarTower.toAlgHom k K K') y ∈ w'.R at this
      rwa [IsScalarTower.coe_toAlgHom'] at this
    rw [map_mul]; exact w'.mul _ hx' _ hy'
  add x hx y hy := by
    have hx' : algebraMap K K' x ∈ w'.R := by
      have := hx; change (IsScalarTower.toAlgHom k K K') x ∈ w'.R at this
      rwa [IsScalarTower.coe_toAlgHom'] at this
    have hy' : algebraMap K K' y ∈ w'.R := by
      have := hy; change (IsScalarTower.toAlgHom k K K') y ∈ w'.R at this
      rwa [IsScalarTower.coe_toAlgHom'] at this
    rw [map_add]; exact w'.add _ hx' _ hy'
  triv c := by rw [← IsScalarTower.algebraMap_apply]; exact w'.triv c
  supp x hx := by
    have mem : ∀ y : K, y ∈ comapBase (K' := K') w'.R ↔ algebraMap K K' y ∈ w'.R := fun y => by
      change (IsScalarTower.toAlgHom k K K') y ∈ w'.R ↔ _
      rw [IsScalarTower.coe_toAlgHom']
    rw [w'.supp _ ((mem x).1 hx)]
    unfold IsUnitIn
    rw [mem x, mem x⁻¹, map_inv₀, (algebraMap K K').injective.ne_iff' (map_zero _)]
end

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

def blowupLogRegularLocus {j : ℕ} (F : EquivariantBoundaryVariety k K' j) (I : IdealSheaf k K') : PointSpace k K' :=
  {R | R ∈ normalizedBlowup F.X I ∧ IsLogRegular (pullback F.X F.π) R}

def IsSeenMonomiallyAt {j : ℕ} (F : EquivariantBoundaryVariety k K' j) (I J : IdealSheaf k K') (w : LocalSeminorm k K') : Prop :=
  ∃ R ∈ blowupLogRegularLocus F I, w.IsCentredAt R ∧ ∃ T : Finset K', (↑T : Set K') ⊆ boundaryMonoid (pullback F.X F.π) R ∧
    pullback F.X J R ⊆ spanIn R ↑T ∧ ∀ m ∈ T, w.v m ≤ idealNorm F.X J w
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra k (WittVector p O)]
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

def IsStableOnTower (V : PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) (i : ℕ) (J : IdealSheaf k (T.Kf i)) : Prop :=
  IsStableOn V (some B.N) (T.X' i) (T.X' i).F.X (T.X' i).F.X J

def TowerNormSphere {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) (i : ℕ) : Type u := {w : LocalSeminorm k (T.Kf i) // w ∈ (T.X' i).F.normSphere}

@[reducible] noncomputable def TowerNormSphere.topology {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) (i : ℕ) : TopologicalSpace (TowerNormSphere T i) :=
  TopologicalSpace.induced Subtype.val (T.X' i).F.topology

structure StableRationalIdeal (V : PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) (i : ℕ) where
  J : IdealSheaf k (T.Kf i)
  D : ℕ
  hJ : IsStableOnTower V B T i J
  hD : 1 ≤ D

noncomputable def logRationalIdealNorm {V : PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F} {i : ℕ} (a : StableRationalIdeal V B T i) (w : TowerNormSphere T i) : ℝ := Real.log (idealNorm (T.X' i).F.X a.J w.1) / a.D

def TowerStableIdeal (V : PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) (i : ℕ) : Type u := {I : IdealSheaf k (T.Kf i) // IsStableOnTower V B T i I}

def coordIdeal {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) (i : ℕ) : IdealSheaf k (T.Kf (i+1)) := fun R => spanIn R {T.μ i}

def pulledCoordIdeal {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) : (i : ℕ) → Fin i → IdealSheaf k (T.Kf i)
  | 0 => fun l => l.elim0
  | i+1 => Fin.lastCases (coordIdeal T i) (fun l => pullToExtension (T.X' i).F.X (pulledCoordIdeal T i l))

structure GermBaseAxioms (V : PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) : Prop where
  cpt : ∀ i, @CompactSpace (TowerNormSphere T i) (TowerNormSphere.topology T i)
  t2 : ∀ i, @T2Space (TowerNormSphere T i) (TowerNormSphere.topology T i)
  res_L : ∀ i (w : TowerNormSphere T (i+1)), restrictToSubfield w.1 ∈ (T.X' i).F.normSphere
  res_cont : ∀ i, @Continuous (TowerNormSphere T (i+1)) (LocalSeminorm k (T.Kf i)) (TowerNormSphere.topology T (i+1)) (T.X' i).F.topology (fun w => restrictToSubfield w.1)
  lg_cont : ∀ i (a : StableRationalIdeal V B T i), @Continuous _ _ (TowerNormSphere.topology T i) _ (logRationalIdealNorm a)
  stab_one : ∀ i, IsStableOnTower V B T i unitIdeal
  stab_pi : ∀ i, IsStableOnTower V B T i (T.X' i).F.π
  stab_mu : ∀ i, IsStableOnTower V B T (i+1) (coordIdeal T i)
  stab_mul : ∀ i a b, IsStableOnTower V B T i a → IsStableOnTower V B T i b → IsStableOnTower V B T i (idealMul a b)
  stab_add : ∀ i a b, IsStableOnTower V B T i a → IsStableOnTower V B T i b → IsStableOnTower V B T i (idealAdd a b)
  stab_pow : ∀ i a (n : ℕ), IsStableOnTower V B T i a → IsStableOnTower V B T i (idealPow a n)
  stab_pull : ∀ i a, IsStableOnTower V B T i a → IsStableOnTower V B T (i+1) (pullToExtension (T.X' i).F.X a)
  norm_pos : ∀ i a, IsStableOnTower V B T i a → ∀ w : TowerNormSphere T i, 0 < idealNorm (T.X' i).F.X a w.1 ∧ idealNorm (T.X' i).F.X a w.1 ≤ 1
  norm_one : ∀ i (w : TowerNormSphere T i), idealNorm (T.X' i).F.X unitIdeal w.1 = 1
  norm_mul : ∀ i a b, IsStableOnTower V B T i a → IsStableOnTower V B T i b → ∀ w : TowerNormSphere T i,
    idealNorm (T.X' i).F.X (idealMul a b) w.1 = idealNorm (T.X' i).F.X a w.1 * idealNorm (T.X' i).F.X b w.1
  norm_add : ∀ i a b, IsStableOnTower V B T i a → IsStableOnTower V B T i b → ∀ w : TowerNormSphere T i,
    idealNorm (T.X' i).F.X (idealAdd a b) w.1 = max (idealNorm (T.X' i).F.X a w.1) (idealNorm (T.X' i).F.X b w.1)
  norm_pow : ∀ i a (n : ℕ), IsStableOnTower V B T i a → ∀ w : TowerNormSphere T i,
    idealNorm (T.X' i).F.X (idealPow a n) w.1 = idealNorm (T.X' i).F.X a w.1 ^ n
  norm_pull : ∀ i a, IsStableOnTower V B T i a → ∀ w : TowerNormSphere T (i+1),
    idealNorm (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X a) w.1 = idealNorm (T.X' i).F.X a (restrictToSubfield w.1)
  ps_sub : ∀ i (s : TowerStableIdeal V B T i) J, IsStableOnTower V B T i J → ∀ w : TowerNormSphere T i,
    IsSeenMonomiallyAt (T.X' i).F s.1 J w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1
  ps_idl : ∀ i (s : TowerStableIdeal V B T i) (w : TowerNormSphere T i), IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 s.1 w.1
  ps_pi : ∀ i (s : TowerStableIdeal V B T i) (w : TowerNormSphere T i), IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 (T.X' i).F.π w.1
  ps_crd : ∀ i (s : TowerStableIdeal V B T i) (l : Fin i) (w : TowerNormSphere T i), IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1 →
    IsSeenMonomiallyAt (T.X' i).F s.1 (pulledCoordIdeal T i l) w.1
  ps_trans : ∀ i (s t : TowerStableIdeal V B T i) J, IsStableOnTower V B T i J → ∀ w : TowerNormSphere T i,
    IsSeenMonomiallyAt (T.X' i).F t.1 s.1 w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 J w.1 → IsSeenMonomiallyAt (T.X' i).F t.1 J w.1
  ps_mul : ∀ i (s : TowerStableIdeal V B T i) a b, IsStableOnTower V B T i a → IsStableOnTower V B T i b → ∀ w : TowerNormSphere T i,
    (IsSeenMonomiallyAt (T.X' i).F s.1 (idealMul a b) w.1 ↔ IsSeenMonomiallyAt (T.X' i).F s.1 a w.1 ∧ IsSeenMonomiallyAt (T.X' i).F s.1 b w.1)
  ps_sup : ∀ i (s : TowerStableIdeal V B T i) a b, IsStableOnTower V B T i a → IsStableOnTower V B T i b → ∀ w : TowerNormSphere T i,
    IsSeenMonomiallyAt (T.X' i).F s.1 a w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 b w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 (idealAdd a b) w.1
  ps_pow : ∀ i (s : TowerStableIdeal V B T i) a (n : ℕ), IsStableOnTower V B T i a → 0 < n → ∀ w : TowerNormSphere T i,
    (IsSeenMonomiallyAt (T.X' i).F s.1 (idealPow a n) w.1 ↔ IsSeenMonomiallyAt (T.X' i).F s.1 a w.1)
  ps_loc : ∀ i (s : TowerStableIdeal V B T i) (a b J J' : StableRationalIdeal V B T i) (w : TowerNormSphere T i),
    IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 →
    (∀ w', logRationalIdealNorm a w' - logRationalIdealNorm b w' = logRationalIdealNorm a w - logRationalIdealNorm b w → logRationalIdealNorm J w' = logRationalIdealNorm J' w') →
    IsSeenMonomiallyAt (T.X' i).F s.1 J.J w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 J'.J w.1
  ps_up : ∀ i (s : TowerStableIdeal V B T i) J, IsStableOnTower V B T i J → ∀ w : TowerNormSphere T (i+1),
    IsSeenMonomiallyAt (T.X' i).F s.1 J (restrictToSubfield w.1) →
    IsSeenMonomiallyAt (T.X' (i+1)).F (pullToExtension (T.X' i).F.X s.1) (pullToExtension (T.X' i).F.X J) w.1
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
