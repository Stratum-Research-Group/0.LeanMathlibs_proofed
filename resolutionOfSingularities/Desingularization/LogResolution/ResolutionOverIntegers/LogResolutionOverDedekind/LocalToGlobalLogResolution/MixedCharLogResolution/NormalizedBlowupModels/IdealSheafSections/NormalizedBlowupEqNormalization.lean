import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.NormalizedBlowupConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace NormalizedBlowupEqNormalizationBlowup
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isIntegral_of_le {A B : Subalgebra k K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) : IsIntegral B x := by
  let _ : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

theorem le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A := fun y hy =>
  mem_normalization.2 (isIntegral_algebraMap (R := A) (x := (⟨y, hy⟩ : A)))

theorem normalization_mono {A B : Subalgebra k K} (h : A ≤ B) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B := fun _ hx =>
  mem_normalization.2 (isIntegral_of_le h (mem_normalization.1 hx))

theorem isIntegral_of_isIntegral_normalization {A : Subalgebra k K} {x : K} (hx : IsIntegral (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) x) : IsIntegral A x := by
  let _ : Algebra A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) := (Subalgebra.inclusion (le_normalization A)).toRingHom.toAlgebra
  have : IsScalarTower A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) :=
    ⟨fun y => (isIntegral_algebraMap_iff (B := K)).1 (mem_normalization.1 y.2)⟩
  exact isIntegral_trans x hx

theorem exists_mul_isIntegral_of_isIntegral_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} (hx : IsIntegral (localizationAt A p) x) :
    ∃ m : A, m ∉ p ∧ IsIntegral A ((m : K) * x) := by
  let _ : Algebra A (localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  have : IsScalarTower A (localizationAt A p) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization p.primeCompl (localizationAt A p) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · have u := isUnitIn_localizationAt y.2
      exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
    · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt hp).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val h :)]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  exact ⟨m, m.2, hm⟩

theorem exists_mul_isIntegral_of_mem_spec {A R : Subalgebra k K} (hR : R ∈ spec A) {x : K} (hx : IsIntegral R x) :
    ∃ m ∈ A, IsUnitIn R m ∧ IsIntegral A (m * x) := by
  obtain ⟨p, hp, rfl⟩ := hR
  obtain ⟨m, hm, h⟩ := exists_mul_isIntegral_of_isIntegral_localizationAt hp hx
  exact ⟨m, m.2, isUnitIn_localizationAt hm, h⟩

theorem mem_of_isIntegral_of_mem_spec_normalization {A R : Subalgebra k K} (hR : R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A)) {x : K} (hx : IsIntegral R x) :
    x ∈ R := by
  obtain ⟨m, -, hu, h⟩ := exists_mul_isIntegral_of_mem_spec hR hx
  have hm : m * x ∈ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.le_of_mem_spec hR (mem_normalization.2 (isIntegral_of_isIntegral_normalization h))
  rw [← inv_mul_cancel_left₀ hu.2.1 x]
  exact mul_mem hu.2.2 hm

end NormalizedBlowupEqNormalizationBlowup

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizedBlowupEqNormalizationBlowup in
theorem normalizedBlowupEqNormalizationBlowup (k : Type u) [CommRing k] : NormalizedBlowupEqNormalizationBlowup k := by
  intro K _ _ W J _ _
  ext R'
  constructor
  · rintro ⟨R, hRW, j, hj, j0, N, rfl, hR'N, hdom⟩
    set B := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R) with hB
    have hL : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra R' := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_iff.1 hR'N).1
    have hBR' : B ≤ R' := (le_normalization B).trans (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.le_of_mem_spec hR'N)
    obtain ⟨R'', ⟨hR''B, hdom'⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.existsUnique_mem_spec_dominates hL hBR'
    have hRB : R ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hB'' : B ≤ R'' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.le_of_mem_spec hR''B
    refine ⟨R'', ⟨R, hRW, j, hj, j0, hR''B, ?_⟩, ?_, hdom'⟩
    · exact ⟨hRB.trans hB'', fun f hf =>
        ⟨hB'' (hRB hf.1), fun hu => (hdom.2 hf).2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mono hdom'.1 hu)⟩⟩
    · refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_iff.2 ⟨hL, fun x hx => mem_of_isIntegral_of_mem_spec_normalization hR'N (isIntegral_of_le hdom'.1 (mem_normalization.1 hx)),
        fun x hx => ?_⟩
      obtain ⟨a, ha, b, hb, hu, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_iff.1 hR'N).2.2 x hx
      exact ⟨a, normalization_mono hB'' ha, b, normalization_mono hB'' hb, hu, rfl⟩
  · rintro ⟨R'', ⟨R, hRW, j, hj, j0, hR''B, hd1⟩, hR', hd2⟩
    refine ⟨R, hRW, j, hj, j0, _, rfl, ?_, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.dominates_trans hd2 hd1⟩
    have hBR'' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.le_of_mem_spec hR''B
    obtain ⟨hL, hle, hloc⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_iff.1 hR'
    refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_iff.2 ⟨hL, (normalization_mono hBR'').trans hle, fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc x hx
    obtain ⟨s, hs, su, hsa⟩ := exists_mul_isIntegral_of_mem_spec hR''B (mem_normalization.1 ha)
    obtain ⟨t, ht, tu, htb⟩ := exists_mul_isIntegral_of_mem_spec hR''B (mem_normalization.1 hb)
    refine ⟨s * a * t, mul_mem (mem_normalization.2 hsa) (le_normalization _ ht),
      t * b * s, mul_mem (mem_normalization.2 htb) (le_normalization _ hs), ?_, ?_⟩
    · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mul (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mono hd2.1 tu) hu)
        (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mono hd2.1 su)
    · rw [show s * a * t = a * (s * t) by ring, show t * b * s = b * (s * t) by ring,
        mul_div_mul_right _ _ (mul_ne_zero su.2.1 tu.2.1)]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
