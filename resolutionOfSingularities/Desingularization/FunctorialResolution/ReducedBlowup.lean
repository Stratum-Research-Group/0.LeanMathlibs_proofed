import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme

universe u

namespace Desingularization.FunctorialResolution

theorem isReduced_sections_of_le {Z : Scheme.{u}} (W : Z.Opens) [IsReduced (W : Scheme.{u})]
    (B : Z.Opens) (hB : B ≤ W) : _root_.IsReduced Γ(Z, B) := by
  haveI : IsReduced (B : Scheme.{u}) := isReduced_of_isOpenImmersion (Z.homOfLE hB)
  exact isReduced_of_injective (Scheme.Opens.topIso B).commRingCatIsoToRingEquiv.symm
    (RingEquiv.injective _)

theorem isReduced_of_isBlowup : Desingularization.FunctorialResolution.Ingredients.BlowupOfReducedIsReducedAndDense.{u} := by
  intro X Z π I hπ hX
  have hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf π I := hπ
  haveI := Desingularization.Blowup.blowupIsIsoOffCenter X Z π I hb
  haveI : IsReduced (π ⁻¹ᵁ I.support.compl : Scheme.{u}) :=
    isReduced_of_isOpenImmersion (π ∣_ I.support.compl)
  have key : ∀ x : Z, ∃ (V : Z.affineOpens) (f : Γ(Z, V.1)), x ∈ V.1 ∧
      f ∈ nonZeroDivisors Γ(Z, V.1) ∧ Z.basicOpen f ≤ π ⁻¹ᵁ I.support.compl := by
    intro x
    obtain ⟨V, f, hxV, hf, hI⟩ := hπ.1 x
    refine ⟨V, f, hxV, hf, fun y hy => ?_⟩
    have hyV : y ∈ V.1 := Z.basicOpen_le f hy
    have hy' : y ∉ (I.comap π).support := by
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem hyV, hI, Scheme.zeroLocus_span,
        Scheme.zeroLocus_singleton]
      exact fun h => h hy
    rw [Scheme.IdealSheafData.support_comap] at hy'
    exact hy'
  have hsec : ∀ (V : Z.affineOpens) (f : Γ(Z, V.1)), f ∈ nonZeroDivisors Γ(Z, V.1) →
      Z.basicOpen f ≤ π ⁻¹ᵁ I.support.compl → _root_.IsReduced Γ(Z, V.1) := by
    intro V f hf hle
    haveI := isReduced_sections_of_le (π ⁻¹ᵁ I.support.compl) (Z.basicOpen f) hle
    haveI := V.2.isLocalization_basicOpen f
    exact isReduced_of_injective (algebraMap Γ(Z, V.1) Γ(Z, Z.basicOpen f))
      (IsLocalization.injective (M := Submonoid.powers f) _ (Submonoid.powers_le.mpr hf))
  haveI hZ : IsReduced Z := by
    haveI : ∀ x : Z, _root_.IsReduced (Z.presheaf.stalk x) := by
      intro x
      obtain ⟨V, f, hxV, hf, hle⟩ := key x
      haveI := hsec V f hf hle
      letI : Algebra Γ(Z, V.1) (Z.presheaf.stalk x) :=
        Z.presheaf.algebra_section_stalk ⟨x, hxV⟩
      haveI := V.2.isLocalization_stalk ⟨x, hxV⟩
      exact isReduced_localizationPreserves (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl
        (Z.presheaf.stalk x) inferInstance
    exact isReduced_of_isReduced_stalk Z
  refine ⟨hZ, ?_⟩
  rw [dense_iff_inter_open]
  rintro O hO ⟨x, hxO⟩
  obtain ⟨V, f, hxV, hf, hle⟩ := key x
  obtain ⟨g, hgO, hxg⟩ := V.2.exists_basicOpen_le (V := ⟨O, hO⟩) ⟨x, hxO⟩ hxV
  by_contra hemp
  have hbot : Z.basicOpen (f * g) = ⊥ := by
    rw [Scheme.basicOpen_mul, eq_bot_iff]
    intro y hy
    exact (hemp ⟨y, hgO hy.2, hle hy.1⟩).elim
  rw [basicOpen_eq_bot_iff] at hbot
  have hg : g = 0 :=
    (mul_right_mem_nonZeroDivisors_eq_zero_iff hf).mp (by rw [mul_comm]; exact hbot)
  rw [hg, Scheme.basicOpen_zero] at hxg
  exact hxg

end Desingularization.FunctorialResolution
