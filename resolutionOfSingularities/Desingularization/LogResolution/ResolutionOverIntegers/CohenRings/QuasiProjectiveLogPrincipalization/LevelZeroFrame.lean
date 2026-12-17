import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ProductAffineLine
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTowerFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k : Type u} [CommRing k] [IsDomain k] [IsLocalRing k] [IsNoetherianRing k] [CharZero k]
  {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

omit [CharZero k] [IsLocalRing k] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTowerFrames.chartAxioms : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing (k := k)

omit [CharZero k] [IsLocalRing k] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTowerFrames.idealSheafProperties : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties (k := k) chartAxioms (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := k) chartAxioms)
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := k) chartAxioms (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := k) chartAxioms))

omit [CharZero k] [IsLocalRing k] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTowerFrames.normalizedBlowupProperties (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupProperties_of_normalizationFinite (k := k) chartAxioms (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := k) chartAxioms) idealSheafProperties
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization k hFN)
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizationInvariant_of_isNoetherianRing k (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization k hFN))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTowerFrames.levelZeroFrameOverBase (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) : FrameOverBase B.F 0 K where
  F := B.F
  v := Fin.elim0
  indep := algebraicIndependent_empty_type
  gen := by
    rw [eq_top_iff]; intro x _
    simpa using IntermediateField.algebraMap_mem
      (IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → K))) x
  deg0 f := mem_piece_zero _ _
  degv i := i.elim0
  piEq R' h := by rw [pullToExtension_self, (idealSheafProperties (k := k)).pull_self B.F.var B.F.idl h]
  pEq := rfl
  cond _ _ := True
  tube w' := by
    constructor
    · intro h; exact ⟨h.1, w', ⟨(comapBase_self _).symm, fun f => rfl⟩, h, trivial⟩
    · rintro ⟨-, w, ⟨hR, hv⟩, hw, -⟩
      rw [comapBase_self] at hR
      have hv' : w.v = w'.v := funext fun f => hv f
      have : w = w' := by
        cases w; cases w'; simp only at hR hv'; subst hR; subst hv'; rfl
      rwa [← this]
  vpos _ _ _ _ i := i.elim0
  good R h := by obtain ⟨C, -⟩ := (B.snc R h).1; exact ⟨C⟩
  exists_isOpenSubspace_normalizedBlowup := ⟨unitIdeal, ToricResolution.SimplicialReduction.isCoherentIdeal_unitIdeal _, isHomogeneousIdeal_unitIdeal _ _,
    fun R' _ => isMonomialIdealAt_unitIdeal_of_fin_zero B.F.X B.F.var B.F.π B.F.idl _ R', by
      rw [prodAffineSpace_fin_zero B.F.X B.F.var, ToricResolution.SimplicialReduction.normalizedBlowup_unitIdeal (normalizedBlowupProperties hFN) (chartAxioms (k := k)) B.F.var]
      exact ToricResolution.StarShape.isOpenSubspace_self B.F.var⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTowerFrames.frame_overBase (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) : (levelZeroFrameOverBase hFN B).F = B.F := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTowerFrames.isPrincipalAt_boundaryIdeal_of_over (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) {l : ℕ} {K' : Type u} [Field K'] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] (X' : FrameOverBase B.F l K') : ∀ R' ∈ X'.F.X, IsPrincipalAt X'.F.π R' := by
  intro R' hR'
  have : FaithfulSMul k K' := (faithfulSMul_iff_algebraMap_injective k K').2 (by
    rw [IsScalarTower.algebraMap_eq k K K']
    exact (algebraMap K K').injective.comp (FaithfulSMul.algebraMap_injective k K))
  obtain ⟨hloc, R, hR, hdom⟩ := FrameOverBase.framePointsLieOverBase_of_chartAxioms k (chartAxioms (k := k)) K K' B.F l X' R' hR'
  obtain ⟨O', hO'v, hO'd⟩ := (chartAxioms (k := k)).val_ex hloc
  have hval := CubeVariety.forall_mem_or_inv_mem_comapBase (K := K) hO'v
  have hdO := CubeVariety.dominates_comapBase (K := K) hO'd
  have huniq : ∀ R₁ ∈ B.F.X, Dominates (comapBase R') R₁ → R₁ = R := fun R₁ hR₁ hd₁ =>
    B.F.var.2 R₁ hR₁ R hR (comapBase O') hval (FrameOverBase.dominates_trans hdO hd₁) (FrameOverBase.dominates_trans hdO hdom)
  obtain ⟨-, g, hg⟩ := B.snc R hR
  refine ⟨algebraMap K K' g, ?_⟩
  rw [X'.piEq R' hR']
  have hset : {f | ∃ R₁ ∈ B.F.X, Dominates (comapBase R') R₁ ∧ f ∈ B.F.π R₁} = B.F.π R := by
    ext f; constructor
    · rintro ⟨R₁, hR₁, hd₁, hf⟩; rwa [← huniq R₁ hR₁ hd₁]
    · intro hf; exact ⟨R, hR, hdom, hf⟩
  unfold pullToExtension
  rw [hset, hg]
  apply Set.Subset.antisymm
  · intro x hx
    refine (Submodule.span_le.2 ?_) hx
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
    have hr : algebraMap K K' (r : K) ∈ R' := by
      have := hdom.1 r.2
      change (IsScalarTower.toAlgHom k K K') (r : K) ∈ R' at this
      rwa [IsScalarTower.coe_toAlgHom'] at this
    exact Submodule.mem_span_singleton.2 ⟨⟨_, hr⟩, by simp [Subalgebra.smul_def]⟩
  · intro x hx
    have hs : ({algebraMap K K' g} : Set K') ⊆ (algebraMap K K') '' spanIn R {g} :=
      Set.singleton_subset_iff.2 ⟨g, Submodule.subset_span rfl, rfl⟩
    exact Submodule.span_mono hs hx
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTowerFrames
