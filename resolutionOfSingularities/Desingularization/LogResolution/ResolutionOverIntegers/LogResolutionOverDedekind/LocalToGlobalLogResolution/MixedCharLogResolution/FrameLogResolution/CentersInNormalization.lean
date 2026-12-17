import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousChartOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

section
variable {K KH : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH]

theorem exists_center_le_localizationAt {W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH}
    (hker : ∀ x : O, ρ x = 0 ↔ ¬ IsUnitIn O (x : K)) {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hAW : spec A ⊆ W) (hAO : A ≤ O)
    {B : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH} (hB : (A.comap O.val).map ρ ≤ B) (q : Ideal B) [q.IsPrime] :
    ∃ RY ∈ W, RY ≤ O ∧ ∀ y : O, (y : K) ∈ RY → ρ y ∈ localizationAt B q := by
  let g : A →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH := ρ.comp (Subalgebra.inclusion hAO)
  have hgB : ∀ a : A, g a ∈ B := fun a =>
    hB ⟨⟨a, hAO a.2⟩, a.2, rfl⟩
  let g' : A →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] B := g.codRestrict B hgB
  let P : Ideal A := q.comap g'.toRingHom
  have _hP : P.IsPrime := Ideal.comap_isPrime _ _
  have hinv : ∀ b : A, b ∉ P → IsUnitIn O (b : K) := by
    intro b hb
    by_contra hU
    apply hb
    have h0 : g b = 0 := (hker ⟨b, hAO b.2⟩).2 hU
    have : g' b = 0 := Subtype.ext h0
    show g' b ∈ q
    rw [this]; exact q.zero_mem
  have hRO : localizationAt A P ≤ O := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAO hx
    · exact (hinv b hb).2.2
  refine ⟨localizationAt A P, hAW ⟨P, inferInstance, rfl⟩, hRO, ?_⟩
  have hT : localizationAt A P ≤ ((localizationAt B q).comap ρ).map O.val := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · refine ⟨⟨x, hAO hx⟩, ?_, rfl⟩
      show ρ ⟨x, hAO hx⟩ ∈ localizationAt B q
      exact Algebra.subset_adjoin (Or.inl (hgB ⟨x, hx⟩))
    · have hU := hinv b hb
      refine ⟨⟨(b : K)⁻¹, hU.2.2⟩, ?_, rfl⟩
      show ρ ⟨(b : K)⁻¹, hU.2.2⟩ ∈ localizationAt B q
      have hmul : ρ ⟨(b : K)⁻¹, hU.2.2⟩ * g b = 1 := by
        show ρ _ * ρ ⟨b, hAO b.2⟩ = 1
        rw [← map_mul]
        have : (⟨(b : K)⁻¹, hU.2.2⟩ : O) * ⟨b, hAO b.2⟩ = 1 :=
          Subtype.ext (by simp [inv_mul_cancel₀ hU.2.1])
        rw [this, map_one]
      have hgb : g b = ((g' b : B) : KH) := rfl
      have hne : g' b ∉ q := hb
      rw [eq_inv_of_mul_eq_one_left hmul, hgb]
      exact Algebra.subset_adjoin (Or.inr ⟨g' b, hne, rfl⟩)
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hT hy
  have hzy' : z = y := Subtype.ext hzy
  have hz' : ρ z ∈ localizationAt B q := hz
  rw [← hzy']; exact hz'

theorem exists_center_of_mem_spec_normalization {W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH}
    (hker : ∀ x : O, ρ x = 0 ↔ ¬ IsUnitIn O (x : K)) {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hAW : spec A ⊆ W) (hAO : A ≤ O)
    {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH} (hS : S ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((A.comap O.val).map ρ))) :
    ∃ RY ∈ W, RY ≤ O ∧ ∀ y : O, (y : K) ∈ RY → ρ y ∈ S := by
  obtain ⟨q, hq, rfl⟩ := hS
  exact exists_center_le_localizationAt p hker hAW hAO (RadiusTorsor.le_normalization _) q

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
