import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointUnitsAlgebraMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneratorLocalizationMemSpace
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneratorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.EmbeddingGenericPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Submodule
universe u
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t} {X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.GenericTorsorPoint D} {f : D.Hp.K} {hf : f ∈ X.ξ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.exists_point_space_residueMap_extension {K' : Type u} [Field K'] [Algebra Λ K'] (ρ : localizationAtForm X f hf →ₐ[Λ] K')
    (hker : ∀ x, ρ x = 0 ↔ ¬ IsUnitIn (localizationAtForm X f hf) (x : D.Hp.K)) :
    ∃ (ηY : Subalgebra Λ D.S.KY) (_ : ηY ∈ D.S.FY.X) (ηYle : ηY ≤ D.ym.η) (ρY : ηY →ₐ[Λ] K'),
      (∀ x : ηY, ∃ h : algebraMap D.H.K D.Hp.K (D.ym.ρ ⟨x, ηYle x.2⟩) ∈ localizationAtForm X f hf, ρY x = ρ ⟨_, h⟩) ∧
      (∀ x : ηY, ρY x = 0 ↔ ¬ IsUnitIn ηY (x : D.S.KY)) ∧ D.S.e.η ≤ ηY := by
  obtain ⟨⟨s, -, -, hs, hY⟩, -⟩ := D.S.FY.var
  have he := D.S.e.mem
  rw [hY, Set.mem_iUnion₂] at he
  obtain ⟨Cc, hC, heC⟩ := he
  have hCX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Cc ⊆ D.S.FY.X := fun R hR => by
    rw [hY, Set.mem_iUnion₂]; exact ⟨Cc, hC, hR⟩
  have hCe : Cc ≤ D.S.e.η := NormalAffineChart.le_of_mem_spec heC
  have hCy : Cc ≤ D.ym.η := hCe.trans embeddingGenericPoint_le_genericPoint
  have hCη : ∀ c : Cc, (IsScalarTower.toAlgHom Λ D.H.K D.Hp.K) (D.ym.ρ (Subalgebra.inclusion hCy c)) ∈ localizationAtForm X f hf :=
    fun c => point_le_localization X hf (algebraMap_mem_point X (residueMap_mem_genericPoint_of_mem (hCe c.2)))
  let g : Cc →ₐ[Λ] localizationAtForm X f hf :=
    ((IsScalarTower.toAlgHom Λ D.H.K D.Hp.K).comp (D.ym.ρ.comp (Subalgebra.inclusion hCy))).codRestrict _ hCη
  let ψ : Cc →ₐ[Λ] K' := ρ.comp g
  let Q : Ideal Cc := RingHom.ker ψ
  have hQ : Q.IsPrime := RingHom.ker_isPrime ψ
  have hQmem : ∀ c : Cc, c ∈ Q ↔ ¬ IsUnitIn (localizationAtForm X f hf) (g c : D.Hp.K) := fun c => by
    rw [RingHom.mem_ker]; exact hker (g c)
  have hgU : ∀ c : Cc, c ∉ Q → IsUnitIn (localizationAtForm X f hf) (g c : D.Hp.K) := fun c hc => by
    by_contra h; exact hc ((hQmem c).2 h)
  have hQunit : ∀ c : Cc, c ∉ Q → IsUnitIn D.ym.η (c : D.S.KY) := fun c hc => by
    by_contra h
    have h0 : D.ym.ρ (Subalgebra.inclusion hCy c) = 0 := (D.ym.ker _).2 h
    apply (hgU c hc).2.1
    show algebraMap D.H.K D.Hp.K (D.ym.ρ (Subalgebra.inclusion hCy c)) = 0
    rw [h0, map_zero]
  have hle : localizationAt Cc Q ≤ D.ym.η := by
    refine Algebra.adjoin_le (Set.union_subset hCy ?_)
    rintro _ ⟨b, hb, rfl⟩
    exact (hQunit b hb).2.2
  have key : ∀ x : localizationAt Cc Q, ∃ a b : Cc, b ∉ Q ∧ (x : D.S.KY) = a / b ∧
      algebraMap D.H.K D.Hp.K (D.ym.ρ ⟨x, hle x.2⟩) = (g a : D.Hp.K) / g b := by
    intro x
    obtain ⟨a, b, hb, hx⟩ := (mem_localizationAt hQ).1 x.2
    have hb0 : (b : D.S.KY) ≠ 0 := (hQunit b hb).2.1
    have hmul : (⟨x, hle x.2⟩ : D.ym.η) * Subalgebra.inclusion hCy b = Subalgebra.inclusion hCy a :=
      Subtype.ext (by
        show (x : D.S.KY) * b = a
        rw [hx, div_mul_cancel₀ _ hb0])
    have hρ := congrArg D.ym.ρ hmul
    rw [map_mul] at hρ
    have hgb := (hgU b hb).2.1
    have hρb : D.ym.ρ (Subalgebra.inclusion hCy b) ≠ 0 := fun h => hgb (by
      show algebraMap D.H.K D.Hp.K (D.ym.ρ (Subalgebra.inclusion hCy b)) = 0
      rw [h, map_zero])
    refine ⟨a, b, hb, hx, ?_⟩
    rw [eq_div_of_mul_eq hρb hρ, map_div₀]
    rfl
  have hmemY : ∀ x : localizationAt Cc Q,
      (IsScalarTower.toAlgHom Λ D.H.K D.Hp.K) (D.ym.ρ (Subalgebra.inclusion hle x)) ∈ localizationAtForm X f hf := by
    intro x
    obtain ⟨a, b, hb, -, he⟩ := key x
    show algebraMap D.H.K D.Hp.K (D.ym.ρ ⟨x, hle x.2⟩) ∈ localizationAtForm X f hf
    rw [he, div_eq_mul_inv]
    exact mul_mem (g a).2 (hgU b hb).2.2
  let gY : localizationAt Cc Q →ₐ[Λ] localizationAtForm X f hf :=
    ((IsScalarTower.toAlgHom Λ D.H.K D.Hp.K).comp (D.ym.ρ.comp (Subalgebra.inclusion hle))).codRestrict _ hmemY
  refine ⟨localizationAt Cc Q, hCX ⟨Q, hQ, rfl⟩, hle, ρ.comp gY, fun x => ⟨hmemY x, rfl⟩, fun x => ?_, ?_⟩
  · obtain ⟨a, b, hb, hx, he⟩ := key x
    have e1 : IsUnitIn (localizationAtForm X f hf) (gY x : D.Hp.K) ↔ IsUnitIn (localizationAtForm X f hf) (g a : D.Hp.K) := by
      show IsUnitIn (localizationAtForm X f hf) (algebraMap D.H.K D.Hp.K (D.ym.ρ ⟨x, hle x.2⟩)) ↔ _
      rw [he]; exact isUnitIn_div_iff (g a).2 (hgU b hb)
    have e2 : IsUnitIn (localizationAt Cc Q) (x : D.S.KY) ↔ IsUnitIn (localizationAt Cc Q) (a : D.S.KY) := by
      rw [hx]; exact isUnitIn_div_iff (le_localizationAt _ _ a.2) ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hQ b).2 hb)
    have e3 : IsUnitIn (localizationAt Cc Q) (a : D.S.KY) ↔ a ∉ Q := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hQ a
    show ρ (gY x) = 0 ↔ _
    rw [hker, e1, e2, e3, hQmem, not_not]
  · intro x hx
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (NormalAffineChart.mem_spec_iff.1 heC).2.2 x hx
    have hbQ : (⟨b, hb⟩ : Cc) ∉ Q := by
      rw [hQmem, not_not]
      exact NormalAffineChart.IsUnitIn.mono (point_le_localization X hf) (isUnitIn_point_of_isUnitIn_embedding X hbU)
    exact (mem_localizationAt hQ).2 ⟨⟨a, ha⟩, ⟨b, hb⟩, hbQ, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension
