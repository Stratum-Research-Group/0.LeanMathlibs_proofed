import Desingularization.FunctorialResolution.NormalizedBlowupCharts.AffineBlowupNormalization
import Desingularization.FunctorialResolution.AffineCharts.ReesEvaluation
import Desingularization.FunctorialResolution.TotalFractions.TotalFractionRings
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Blowup Desingularization.FunctorialResolution.AffineCharts

universe u

noncomputable section

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

variable {A : Type u} [CommRing A]

abbrev chartSubalgebra (𝔞 : Ideal A) (f : A) :
    Subalgebra A (Localization.Away (algebraMap A (FractionRing A) f)) :=
  Algebra.adjoin A {x | ∃ g ∈ 𝔞, x = algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) g *
    IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f)}

theorem chartSubalgebra_eq_adjoin (𝔞 : Ideal A) (f : A) {m : ℕ} (c : Fin m → A) (hc : Ideal.span (Set.range c) = 𝔞) :
    _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f = Algebra.adjoin A (Set.range fun l =>
      algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) (c l) *
      IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f)) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ⟨g, hg, rfl⟩
    rw [← hc] at hg
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact Algebra.subset_adjoin ⟨l, rfl⟩
    | zero => simp
    | add y z _ _ hy hz =>
      rw [map_add, add_mul]
      exact add_mem hy hz
    | smul r y _ hy =>
      rw [smul_eq_mul, map_mul, mul_assoc, ← Algebra.smul_def]
      exact Subalgebra.smul_mem _ hy r
  · apply Algebra.adjoin_le
    rintro x ⟨l, rfl⟩
    apply Algebra.subset_adjoin
    refine ⟨c l, ?_, rfl⟩
    rw [← hc]
    exact Ideal.subset_span ⟨l, rfl⟩

private theorem chartSubalgebra_exists_den {K L : Type*} [CommRing K] [CommRing L] [Algebra A K]
    [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] (f : A)
    [IsLocalization.Away (algebraMap A K f) L] (z : L) :
    ∃ a t : A, IsUnit (algebraMap A L t) ∧ z * algebraMap A L t = algebraMap A L a := by
  obtain ⟨⟨w, ⟨_, n, rfl⟩⟩, hw⟩ := IsLocalization.surj (Submonoid.powers (algebraMap A K f)) z
  obtain ⟨⟨a, t, htm⟩, ht⟩ := IsLocalization.surj (nonZeroDivisors A) w
  simp only at hw ht
  have e1 : algebraMap A L (f ^ n * t) =
      algebraMap K L (algebraMap A K f) ^ n * algebraMap K L (algebraMap A K t) := by
    rw [IsScalarTower.algebraMap_apply A K L, map_mul, map_mul, map_pow, map_pow]
  refine ⟨a, f ^ n * t, ?_, ?_⟩
  · rw [e1]
    exact ((IsLocalization.Away.algebraMap_isUnit (algebraMap A K f)).pow n).mul
      ((IsLocalization.map_units K ⟨t, htm⟩).map (algebraMap K L))
  · have e2 : algebraMap A L a = algebraMap K L w * algebraMap K L (algebraMap A K t) := by
      rw [IsScalarTower.algebraMap_apply A K L, ← ht, map_mul]
    rw [e1, e2, ← hw, map_pow]
    ring

theorem isFractionRing_chartSubalgebra [IsReduced A] [IsNoetherianRing A] (𝔞 : Ideal A) (f : A) :
    IsFractionRing (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f) (Localization.Away (algebraMap A (FractionRing A) f)) := by
  have : IsArtinianRing (FractionRing A) :=
    (Desingularization.FunctorialResolution.TotalFractions.total_fractions A).1
  have : IsArtinianRing (Localization.Away (algebraMap A (FractionRing A) f)) :=
    IsArtinianRing.localization_artinian (Submonoid.powers (algebraMap A (FractionRing A) f)) _
  have hnzd : ∀ s : chartSubalgebra 𝔞 f,
      IsUnit (s : Localization.Away (algebraMap A (FractionRing A) f)) →
        s ∈ nonZeroDivisors (chartSubalgebra 𝔞 f) := by
    intro s hs
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply Subtype.ext
    have hx' := congrArg Subtype.val hx
    simp only [Subalgebra.coe_mul, Subalgebra.coe_zero] at hx'
    simpa using (hs.mul_left_eq_zero).1 hx'
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    apply IsArtinianRing.isUnit_of_mem_nonZeroDivisors
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    simp only [Subalgebra.algebraMap_eq, RingHom.coe_comp, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply] at hy
    obtain ⟨a, t, ht, hat⟩ := chartSubalgebra_exists_den (K := FractionRing A) f y
    have hb : algebraMap A (chartSubalgebra 𝔞 f) a * s = 0 := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_zero]
      rw [← hat, mul_right_comm, show y * (s : Localization.Away (algebraMap A (FractionRing A) f)) = 0 from hy,
        zero_mul]
    have hb0 := (mem_nonZeroDivisors_iff_right.1 hs) _ hb
    have h0 : algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) a = 0 := by
      have := congrArg Subtype.val hb0
      simpa only [Subalgebra.coe_algebraMap, Subalgebra.coe_zero] using this
    rw [← hat] at h0
    exact (ht.mul_left_eq_zero).1 h0
  · intro z
    obtain ⟨a, t, ht, hat⟩ := chartSubalgebra_exists_den (K := FractionRing A) f z
    refine ⟨⟨algebraMap A _ a, ⟨algebraMap A _ t, hnzd _ ?_⟩⟩, ?_⟩
    · simpa only [Subalgebra.coe_algebraMap] using ht
    · simpa [Subalgebra.algebraMap_eq] using hat
  · intro x y h
    refine ⟨1, ?_⟩
    simp only [Subalgebra.algebraMap_eq, RingHom.coe_comp, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [Subtype.ext h]

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
