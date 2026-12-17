import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.StableModelLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.BaseNormSphere
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.PrincipalSeenOnBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.IdealSheafComap
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.RingEquivTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.BoundaryMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DivisibleLocusBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Classical
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
universe u

namespace IdealSheafOnBaseField

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem mul_mem_spanIn_image_mul {R : Subalgebra k L} (c : L) {T : Finset L} {y : L} (hy : y ∈ spanIn R (↑T : Set L)) :
    c * y ∈ spanIn R (↑(T.image (fun t => c * t)) : Set L) := by
  change y ∈ Submodule.span R (↑T : Set L) at hy
  change c * y ∈ Submodule.span R (↑(T.image (fun t => c * t)) : Set L)
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (by rw [Finset.coe_image]; exact ⟨x, hx, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

theorem localSeminorm_toFun_pow (w : LocalSeminorm k L) {x : L} (hx : x ∈ w.R) : ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by rw [pow_zero, pow_zero, w.one]
  | n + 1 => by rw [pow_succ, pow_succ, w.mul _ (pow_mem hx n) _ hx, localSeminorm_toFun_pow w hx n]

end

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem exists_stableModel_blowup_of_isAdmissibleIdeal (hMd : ModelProperties Λ) (hId : IdealSheafProperties Λ) (hCGn : ExtensionByClosure Λ) (hBC : BlowupBlowupEqBlowupMul Λ) {F : EquivariantBoundaryVariety Λ K 0} (t : StableModel F) {m₀ : IdealSheaf Λ K} (hm₀ : F.IsAdmissibleIdeal (normalizedBlowup F.X t.1) m₀) :
    ∃ (t' : StableModel F) (d : ℕ), (∀ R ∈ normalizedBlowup F.X t.1, pullback F.X t'.1 R = idealMul (idealPow (pullback F.X t.1) d) m₀ R) ∧
      normalizedBlowup F.X t'.1 = normalizedBlowup (normalizedBlowup F.X t.1) m₀ := by
  have hM := hMd
  have hWt : F.IsBlowupModel (normalizedBlowup F.X t.1) := ⟨t.1, t.2, rfl⟩
  obtain ⟨hWV, hWI, -, -, -, -⟩ := hM.var hWt
  have hQt := hM.pullbackIdealQuasiCoherent K 0 F _ _ t.1 hWt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isOpenSubspace_self hWV) t.2
  obtain ⟨d₀, hd⟩ := hBC F.var t.2.1 hm₀.1
  obtain ⟨hpull, hnbl⟩ := hd d₀ le_rfl
  have hQK : F.IsAdmissibleIdeal (normalizedBlowup F.X t.1) (idealMul (idealPow (pullback F.X t.1) d₀) m₀) := by
    have h1 := (hM.qops hWt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isOpenSubspace_self hWV) hQt hQt).2.2.1 d₀
    exact (hM.qops hWt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isOpenSubspace_self hWV) h1 hm₀).1
  have hCG := hCGn F.var hWV hQK.1
  have hQ : F.IsAdmissibleIdeal F.X (extendByClosure (normalizedBlowup F.X t.1) (idealMul (idealPow (pullback F.X t.1) d₀) m₀)) :=
    ⟨hCG.1, hCG.2.2.2 F.G F.inv hWI hQK.2.1, fun R hR => by
      rw [hId.pull_self F.var F.idl hR]; exact hCG.2.2.1 F.π F.idl hQK.2.2 R hR⟩
  exact ⟨⟨_, hQ⟩, d₀, hpull, hnbl⟩

end

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {m : ℕ} {t : Fin m → k} {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem faithfulSMul_field (b : BaseGermData k p κ t K) : FaithfulSMul k (b.T.Kf 0) :=
  (faithfulSMul_iff_algebraMap_injective k _).2 (by
    rw [IsScalarTower.algebraMap_eq k K (b.T.Kf 0)]
    exact (algebraMap K (b.T.Kf 0)).injective.comp (FaithfulSMul.algebraMap_injective k K))

def idealSheafOnBaseField (b : BaseGermData k p κ t K) (rB : IdealSheaf k (b.T.Kf 0)) : IdealSheaf k K := ExtensionFieldTransport.comapIdealSheaf (K := K) rB

theorem mapIdealSheaf_idealSheafOnBaseField (b : BaseGermData k p κ t K) (rB : IdealSheaf k (b.T.Kf 0)) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.mapIdealSheaf (idealSheafOnBaseField b rB) = rB :=
  ExtensionFieldTransport.mapIdealSheaf_comapIdealSheaf b.T.base_bij rB

theorem image_algebraMap_idealSheafOnBaseField (b : BaseGermData k p κ t K) (rB : IdealSheaf k (b.T.Kf 0)) (R : Subalgebra k K) :
    algebraMap K (b.T.Kf 0) '' idealSheafOnBaseField b rB R = rB (mapToExtensionField R) := by
  conv_rhs => rw [← mapIdealSheaf_idealSheafOnBaseField b rB]
  rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.mapIdealSheaf_apply_mapToExtensionField]

theorem isCoherentIdeal_idealSheafOnBaseField (b : BaseGermData k p κ t K) (rB : CubeStableModel b.V t b.B b.T 0) : IsCoherentIdeal b.B.F.X (idealSheafOnBaseField b rB.1) := by
  have h : IsCoherentIdeal (b.T.X' 0).F.X rB.1 := rB.2.1
  rw [b.T.base_X, ← mapIdealSheaf_idealSheafOnBaseField b rB.1] at h
  exact (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.isCoherentIdeal_mapIdealSheaf_iff b.T.base_bij).1 h

theorem isCosupportedIn_idealSheafOnBaseField (hId : IdealSheafProperties k) (b : BaseGermData k p κ t K) (rB : CubeStableModel b.V t b.B b.T 0) : IsCosupportedIn b.B.F.X (idealSheafOnBaseField b rB.1) b.B.F.π := by
  have := faithfulSMul_field b
  intro R hR
  have hR' : mapToExtensionField (K' := b.T.Kf 0) R ∈ (b.T.X' 0).F.X := (ZeroRadiusTube.mapToExtensionField_mem_space_zero_iff b).2 hR
  have h := rB.2.2.2.1 (mapToExtensionField R) hR'
  rw [hId.pull_self (b.T.X' 0).F.var (b.T.X' 0).F.idl hR', ZeroRadiusTube.boundaryIdeal_zero_mapToExtensionField hId b hR, ← image_algebraMap_idealSheafOnBaseField b rB.1,
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.radicalIn_mapToExtensionField] at h
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.image_algebraMap_subset_iff.1 h

theorem exists_stableModel_pullback_eq_idealMul_idealSheafOnBase (hMd : ModelProperties k) (hId : IdealSheafProperties k) (hCGn : ExtensionByClosure k) (hBC : BlowupBlowupEqBlowupMul k) (F : EquivariantBoundaryVariety k K 0) (b : BaseGermData k p κ t K) (I : IdealSheaf k K) (hBI : IsBaseIn F b I) (rB : CubeStableModel b.V t b.B b.T 0) :
    ∃ (r : StableModel F) (d : ℕ), (∀ R ∈ b.B.F.X, pullback F.X r.1 R = idealMul (idealPow (pullback F.X I) d) (idealSheafOnBaseField b rB.1) R) ∧
      normalizedBlowup F.X r.1 = normalizedBlowup (normalizedBlowup F.X I) (extendByClosure b.B.F.X (idealSheafOnBaseField b rB.1)) ∧
      (∀ R ∈ b.B.F.X, extendByClosure b.B.F.X (idealSheafOnBaseField b rB.1) R = idealSheafOnBaseField b rB.1 R) ∧
      IsCoherentIdeal (normalizedBlowup F.X I) (extendByClosure b.B.F.X (idealSheafOnBaseField b rB.1)) := by
  have hM := hMd
  have hWt : F.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hBI.1, rfl⟩
  obtain ⟨hWV, -, -, hQpi, -, -⟩ := hM.var hWt
  have hBW : b.B.F.X ⊆ normalizedBlowup F.X I := hBI.2.1.1
  have hCG := hCGn hWV b.B.F.var (isCoherentIdeal_idealSheafOnBaseField b rB)
  have hcos : IsCosupportedIn b.B.F.X (idealSheafOnBaseField b rB.1) (pullback (normalizedBlowup F.X I) (pullback F.X F.π)) := by
    intro R hR
    rw [hId.pull_self hWV hQpi.1 (hBW hR), ← hBI.2.2 R hR]
    exact isCosupportedIn_idealSheafOnBaseField hId b rB R hR
  have hm₀ : F.IsAdmissibleIdeal (normalizedBlowup F.X I) (extendByClosure b.B.F.X (idealSheafOnBaseField b rB.1)) :=
    ⟨hCG.1, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizationAtCenters.isHomogeneousIdeal_zero F.G hCG.1, hCG.2.2.1 _ hQpi.1 hcos⟩
  obtain ⟨r, d, hpull, hnbl⟩ := exists_stableModel_blowup_of_isAdmissibleIdeal hMd hId hCGn hBC (⟨I, hBI.1⟩ : StableModel F) hm₀
  refine ⟨r, d, fun R hR => ?_, hnbl, hCG.2.1, hCG.1⟩
  rw [hpull R (hBW hR)]
  unfold idealMul
  rw [hCG.2.1 R hR]

end

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}
variable {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem blowupsAgreeAtCenter_of_normalizedBlowup_eq (hNF : NormalizationFinite k) (hB : FrobeniusLiftBase k p κ red s t φ) (F : InvertibleBoundaryVariety k K 0 p t) (h : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms F.toEquivariantBoundaryVariety)
    (hP : ValuativePointProperties k) (hM : ModelProperties k) (hF : IsQuasiProjectivePrincipalBoundary k p t F) (b : BaseGermData k p κ t K) (I : IdealSheaf k K) (hBI : IsBaseIn F.toEquivariantBoundaryVariety b I) (rB : CubeStableModel b.V t b.B b.T 0)
    (r : StableModel F.toEquivariantBoundaryVariety) (hnbl : normalizedBlowup F.X r.1 = normalizedBlowup (normalizedBlowup F.X I) (extendByClosure b.B.F.X (idealSheafOnBaseField b rB.1)))
    (hJ' : ∀ R ∈ b.B.F.X, extendByClosure b.B.F.X (idealSheafOnBaseField b rB.1) R = idealSheafOnBaseField b rB.1 R)
    (hJ'idl : IsCoherentIdeal (normalizedBlowup F.X I) (extendByClosure b.B.F.X (idealSheafOnBaseField b rB.1))) (u : CubeNormSphere b.T 0) : HasCommonNormalizedBlowupCenter F.toEquivariantBoundaryVariety b r.1 rB.1 u := by
  have hWt : F.toEquivariantBoundaryVariety.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hBI.1, rfl⟩
  obtain ⟨hWV, -⟩ := (modelProperties_of_frobeniusLiftBase hNF hB).var hWt
  obtain ⟨R₀, hR₀, -, hcw0⟩ := ZeroRadiusTube.exists_isCentredAt_zero_of_mem_normSphere b u.2
  have hwL : baseSphereInclusion b u ∈ F.normSphere := normSphereOverBase_of_normalizationFinite hNF hB K F h hP hM hF b I hBI u
  obtain ⟨R, ⟨hR, hcR⟩, -⟩ := (modelProperties_of_frobeniusLiftBase hNF hB).centre (⟨r.1, r.2, rfl⟩ : F.toEquivariantBoundaryVariety.IsBlowupModel (normalizedBlowup F.X r.1)) hwL.1
  have hRW : R ∈ normalizedBlowup (normalizedBlowup F.X I) (extendByClosure b.B.F.X (idealSheafOnBaseField b rB.1)) := hnbl ▸ hR
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hRW
  have hc1 : (baseSphereInclusion b u).IsCentredAt R₁ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.isCentredAt_of_dominates hcR hd
  have he : R₁ = R₀ := (valuativePointProperties_of_frobeniusLiftBase hB).cen_uniq hWV hR₁ (hBI.2.1.1 hR₀) hc1 hcw0
  subst he
  have hRB : R ∈ normalizedBlowup b.B.F.X (idealSheafOnBaseField b rB.1) := by
    rw [← (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB).congr hJ', ((normalizedBlowupProperties_of_frobeniusLiftBase hNF hB).res hWV hJ'idl hBI.2.1).1]
    exact ⟨hnbl ▸ hR, R₁, hR₀, hd⟩
  refine ⟨R, hR, hcR, ?_, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.restrictToSubfield_isCentredAt_iff.1 hcR⟩
  rw [b.T.base_X, ← mapIdealSheaf_idealSheafOnBaseField b rB.1, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.normalizedBlowup_mapIdealSheaf b.T.base_bij]
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldEquivalence.mapToExtensionField_mem_image_iff.2 hRB

end
end IdealSheafOnBaseField
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization
