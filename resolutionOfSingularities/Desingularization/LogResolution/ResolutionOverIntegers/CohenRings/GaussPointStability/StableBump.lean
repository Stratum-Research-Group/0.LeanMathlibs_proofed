import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableIdealGaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BumpFunctionsOfStability
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableBump
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableBump.levelClassesCompact_of_baseIsEquivariant [IsLocalRing k] (hTubeCont : TubeTopologyContinuity k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) (hM : ModelProperties k)
    (hST : ExistsStableIdealOfSupIdealNorm k) (hG1 : GaussPointExistsUnique k) (hG4 : GaussPointPreservesMonomialNorms k) (hEq : BaseIsEquivariant k) : LevelClassesCompact k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hFrobeniusLiftBase hAC hCy hUnc F₀ N X' hbase hbig
  have hp : F₀.p = p := F₀.pe
  let _ := X'.F.topology
  have gp4 : ∀ J, IsStableAdmissibleIdeal V t (some N) X' J → ∀ x ∈ X'.F.normSphere,
      idealNorm X'.F.X J (gaussPoint V t N X' x) = idealNorm X'.F.X J x := by
    intro J hJ x hx
    obtain ⟨R, hR, hcR⟩ := exists_isCenteredAt_of_mem_normSphere hx
    exact (hG4 K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy hUnc F₀ N 0 X' hbase hbig X'.F.X X'.F.X (hM.self X'.F).1
      (CoherentIdeal.isOpenSubspace_self hV X'.F.var) X'.F.inv (hEq K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N X' hbase hbig) x (mem_boundaryTube_of_mem_normSphere hx) R hR hcR).2.2
      J hJ.2
  have char : ∀ w ∈ X'.F.normSphere, gaussClass V t N X' w =
      {w' | w' ∈ X'.F.normSphere ∧ ∀ J, IsStableAdmissibleIdeal V t (some N) X' J → idealNorm X'.F.X J w' = idealNorm X'.F.X J w} := by
    intro w hw
    ext w'
    constructor
    · rintro ⟨hw'L, hgam⟩
      exact ⟨hw'L, fun J hJ => (gp4 J hJ w' hw'L).symm.trans (hgam ▸ gp4 J hJ w hw)⟩
    · rintro ⟨hw'L, hall⟩
      refine ⟨hw'L, ?_⟩
      by_contra hne
      have hgL := fun x (hx : x ∈ X'.F.normSphere) => (hG1 K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy hUnc F₀ N 0 X' hbase hbig x (mem_boundaryTube_of_mem_normSphere hx)).2.2.1 hx
      obtain ⟨J₀, hJ₀, hsep⟩ := exists_isAdmissibleIdeal_idealNorm_ne_of_zero hTubeCont hB hG hV X'.F (hgL w' hw'L) (hgL w hw) hne
      obtain ⟨Jst, D, hD, hstab, hrel⟩ := hST K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy hUnc F₀ N X' hbase hbig J₀ hJ₀
      have e := hall Jst hstab
      rw [(hrel w' (mem_boundaryTube_of_mem_normSphere hw'L)).1, (hrel w (mem_boundaryTube_of_mem_normSphere hw)).1, (hrel w' (mem_boundaryTube_of_mem_normSphere hw'L)).2,
        (hrel w (mem_boundaryTube_of_mem_normSphere hw)).2] at e
      exact hsep ((pow_left_inj₀ (idealNorm_nonneg _ _ _) (idealNorm_nonneg _ _ _) hD.ne').mp e)
  have hφ : ∀ J : {J // IsStableAdmissibleIdeal V t (some N) X' J}, ContinuousOn (idealNorm X'.F.X J.1) X'.F.normSphere :=
    fun J => hTubeCont.cont (hM.self X'.F).1 J.2.1.1
  have sat : ∀ C : Set (LocalSeminorm k K'), C ⊆ X'.F.normSphere → (⋃ w ∈ C, gaussClass V t N X' w) =
      {x | x ∈ X'.F.normSphere ∧ ∃ w ∈ C, ∀ J : {J // IsStableAdmissibleIdeal V t (some N) X' J}, idealNorm X'.F.X J.1 x = idealNorm X'.F.X J.1 w} := by
    intro C hCL
    ext x
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hwC, hx⟩
      rw [char w (hCL hwC)] at hx
      exact ⟨hx.1, w, hwC, fun J => hx.2 J.1 J.2⟩
    · rintro ⟨hxL, w, hwC, hx⟩
      exact ⟨w, hwC, by rw [char w (hCL hwC)]; exact ⟨hxL, fun J hJ => hx ⟨J, hJ⟩⟩⟩
  have hLc := (hTubeCont.lcompact K' 0 X'.F).1
  refine ⟨fun w hw => ⟨char w hw, ?_⟩, fun C hC hCL => ?_⟩
  · have h1 := sat {w} (Set.singleton_subset_iff.mpr hw)
    simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left] at h1
    rw [h1]
    exact isCompact_saturation hLc _ hφ isCompact_singleton (Set.singleton_subset_iff.mpr hw)
  · rw [sat C hCL]
    exact isCompact_saturation hLc _ hφ hC hCL

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableBump
