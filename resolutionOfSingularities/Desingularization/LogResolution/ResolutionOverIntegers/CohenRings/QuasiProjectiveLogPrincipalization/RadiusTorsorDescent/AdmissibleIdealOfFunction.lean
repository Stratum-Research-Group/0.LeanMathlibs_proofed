import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.HomogeneousParts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.MapToExtensionField
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.InterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.LogRegularTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ExtensionFieldBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SmallDefectInputs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.ComapBaseChart end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.ComapBaseChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace RankZeroPieces

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals 
variable {k : Type u} [CommRing k] {L : Type u} [Field L] [Algebra k L]
variable {mm : ℕ} {tt : Fin mm → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RankZeroPieces.mem_piece_zero_of_rank_zero (G : TorusGrading k L 0) (x : L) : x ∈ G.pc 0 := by
  have hsup : (⨆ l, G.pc l) = G.pc 0 :=
    le_antisymm (iSup_le fun l => by rw [Subsingleton.elim l 0]) (le_iSup G.pc 0)
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  rw [hsup] at ha hb
  have := G.mul 0 (-0) a b⁻¹ ha (G.inv 0 b hb)
  simpa [div_eq_mul_inv] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RankZeroPieces.isHomogeneousIdeal_of_rank_zero (G : TorusGrading k L 0) {W : PointSpace k L} {J : IdealSheaf k L} (hJ : IsCoherentIdeal W J) : G.IsHomogeneousIdeal W J := by
  intro A hA _ hAW
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAW
  exact ⟨S, hSA, fun f _ => ⟨0, mem_piece_zero_of_rank_zero G f⟩, hS⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RankZeroPieces.toFun_pow (w : LocalSeminorm k L) {x : L} (hx : x ∈ w.R) : ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by simp [w.one]
  | n+1 => by rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, toFun_pow w hx n, pow_succ]

variable [IsDomain k] [IsLocalRing k] [IsNoetherianRing k] [CharZero k] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] [FaithfulSMul k L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RankZeroPieces.isCoherentIdeal_spanIn {A : Subalgebra k L} {T : Finset L} (hT : ∀ f ∈ T, f ∈ A)
    (hT0 : ∃ f ∈ T, f ≠ 0) : IsCoherentIdeal (spec A) (fun R => spanIn R (T : Set L)) := by
  intro A' _ hsub
  refine ⟨(T : Set L), T.finite_toSet, ?_, ?_, fun _ _ => rfl⟩
  · intro f hf
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms k).mem_local.2 fun R hR => CoherentIdeal.le_of_mem_spec (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms k) (hsub hR) (hT f hf)
  · obtain ⟨f, hf, h0⟩ := hT0
    exact ⟨f, hf, h0⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RankZeroPieces.exists_isAdmissibleIdeal_mem_of_pos_valuation (F : EquivariantBoundaryVariety k L 0) (η : LocalSeminorm k L) (A : Subalgebra k L) (h : L) (hη : η.R = ⊤)
    (hπ : idealNorm F.X F.π η < 1) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAX : spec A ⊆ F.X) (hc : ∃ R ∈ spec A, η.IsCentredAt R)
    (hh : h ∈ A) (hh0 : h ≠ 0) (hv : 0 < η.v h) :
    ∃ J₀ : IdealSheaf k L, F.IsAdmissibleIdeal F.X J₀ ∧ ∀ R ∈ F.X, η.IsCentredAt R → h ∈ J₀ R ∧ ∀ f ∈ J₀ R, η.v f ≤ η.v h := by
  classical
  obtain ⟨S, hSf, hSA, ⟨s0, hs0, -⟩, hS⟩ := F.idl A hA hAX
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hv hπ
  set T₀ : Finset L := insert h (hSf.toFinset.image (· ^ M)) with hT₀
  have hsT : ∀ s ∈ S, s ^ M ∈ T₀ := fun s hs =>
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨s, (Set.Finite.mem_toFinset hSf).2 hs, rfl⟩)
  have hT₀A : ∀ f ∈ T₀, f ∈ A := by
    intro f hf
    rw [hT₀, Finset.mem_insert, Finset.mem_image] at hf
    rcases hf with rfl | ⟨s, hs, rfl⟩
    · exact hh
    · exact pow_mem (hSA ((Set.Finite.mem_toFinset hSf).1 hs)) M
  have hJ' : IsCoherentIdeal (spec A) (fun R => spanIn R (T₀ : Set L)) :=
    isCoherentIdeal_spanIn hT₀A ⟨h, Finset.mem_insert_self _ _, hh0⟩
  have hAv : IsNormalVariety (spec A) := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.varietyProperties k).spec_var hA
  obtain ⟨hJ0, hJeq, hcos, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.extensionByClosure k) F.var hAv hJ'
  have hmod := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties k).var ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties k).self F).1
  have hpI : IsCoherentIdeal F.X (pullback F.X F.π) := hmod.2.2.2.1.1
  refine ⟨extendByClosure (spec A) (fun R => spanIn R (T₀ : Set L)), ⟨hJ0, isHomogeneousIdeal_of_rank_zero F.G hJ0, hcos _ hpI ?_⟩, ?_⟩
  · intro R hR
    rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties k).pull_self F.var hpI (hAX hR), (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.idealSheafProperties k).pull_self F.var F.idl (hAX hR), hS R hR]
    intro x hx
    exact CoherentIdeal.mem_and_exists_pow_mem_of_mem_span R (Submodule.span R (spanIn R (T₀ : Set L)))
      (fun s hs => ⟨CoherentIdeal.le_of_mem_spec (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms k) hR (hSA hs), M, Submodule.subset_span (Submodule.subset_span (hsT s hs))⟩) x hx
  · obtain ⟨R₀, hR₀, hc₀⟩ := hc
    intro R hR hcR
    have e := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties k).cen_uniq F.var hR (hAX hR₀) hcR hc₀
    subst e
    rw [hJeq _ hR₀]
    refine ⟨Submodule.subset_span (Finset.mem_insert_self _ _), ?_⟩
    have hTR : (T₀ : Set L) ⊆ R := fun f hf => CoherentIdeal.le_of_mem_spec (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms k) hR₀ (hT₀A f hf)
    obtain ⟨⟨g, hg, hgv⟩, hle⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties k).norm (J := fun R => spanIn R (T₀ : Set L)) hAv hR₀ hcR
      T₀.finite_toSet ⟨h, Finset.mem_insert_self _ _⟩ hTR rfl
    intro f hf
    refine (hle f hf).trans ?_
    rw [hgv]
    rw [Finset.mem_coe, hT₀, Finset.mem_insert, Finset.mem_image] at hg
    rcases hg with rfl | ⟨s, hs, rfl⟩
    · exact le_rfl
    · have hs' := (Set.Finite.mem_toFinset hSf).1 hs
      rw [toFun_pow η (hη ▸ Algebra.mem_top) M]
      have h1 := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties k).norm (J := F.π) F.var (hAX hR₀) hcR hSf ⟨s0, hs0⟩
        (fun x hx => CoherentIdeal.le_of_mem_spec (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms k) hR₀ (hSA hx)) (hS _ hR₀)).2 s (by rw [hS _ hR₀]; exact Submodule.subset_span hs')
      exact (pow_le_pow_left₀ (η.nonneg s) h1 M).trans hM.le

end RankZeroPieces

section
variable {k K : Type u} [CommRing k] [IsDomain k] [IsLocalRing k] [IsNoetherianRing k] [CharZero k] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k)] [Field K] [Algebra k K]
  [FaithfulSMul k K]
variable {mm : ℕ} {tt : Fin mm → k}
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)
variable [Fact (BoundaryContainsParameters B.F tt)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.existsAdmissibleIdealOfFunction : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.ExistsAdmissibleIdealOfFunction T := by
  have : FaithfulSMul k (T.Kf 0) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RankZeroPieces.faithfulSMul_extension (K := K)
  intro η A h _ hη hπ hA hAX hc hh hh0 hv
  exact RankZeroPieces.exists_isAdmissibleIdeal_mem_of_pos_valuation (T.X' 0).F η A h hη hπ hA hAX hc hh hh0 hv

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
