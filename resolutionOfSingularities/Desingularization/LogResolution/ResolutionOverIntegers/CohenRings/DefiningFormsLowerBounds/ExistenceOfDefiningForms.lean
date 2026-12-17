import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FormsDataExistence
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.KernelRegularParameters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.EquivariantResolutionOfWindows.DefiningForms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartMonomial Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MaximalIdealSquare
universe u
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem exists_definingForms (hb : ChartAxioms Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) : ∃ c, Nonempty (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DefiningForms S c) := by
  obtain ⟨hle, hwR, -⟩ := S.hover
  have hwYL : S.wY ∈ S.FY.normSphere := S.near.1 (Set.mem_singleton _)
  have hYX : S.wY.R ∈ S.FY.X := hwYL.1.1
  have h1Y : (1 : S.KY) ∈ S.FY.π S.wY.R := hwYL.1.2.1
  have hXX : S.w.R ∈ S.F.X := S.hw.1.1
  have h1X : (1 : S.K) ∈ S.F.π S.w.R := S.hw.1.2.1
  have regY : IsRegularLocalRing S.wY.R := isRegularLocalRing_of_isLogRegular_of_one_mem hb (isChartPoint_of_mem S.FY.var hYX) h1Y (S.FY.reg _ hYX h1Y)
  have regX : IsRegularLocalRing ((S.wY.R.comap S.e.η.val).map S.e.ρ) := by
    rw [← hwR]; exact isRegularLocalRing_of_isLogRegular_of_one_mem hb (isChartPoint_of_mem S.F.var hXX) h1X (S.F.reg _ hXX h1X)
  obtain ⟨c, g, hg, hind⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ker_generated_by_part_of_regular_system_of_parameters _ _ (restrictResidue S.e.η S.e.ρ S.wY.R hle) (restrictResidue_surjective _ _ _ hle)
  have hg0' : ∀ i, g i ≠ 0 := ne_zero_of_linearIndependent_mod_maximalIdeal_sq g hind
  obtain ⟨a, hRa⟩ := Set.mem_iUnion.1 (S.isOpenInProjectiveSpace.2.1.1 hYX)
  obtain ⟨q, hq, hRq⟩ := hRa
  have hs := S.isOpenInProjectiveSpace.1
  have hsub : ∀ x ∈ projectiveChart (k := Λ) S.s a, x ∈ S.wY.R := fun x hx => by
    rw [hRq]; exact Algebra.subset_adjoin (Or.inl hx)
  have hfr : ∀ i, ∃ (G b : projectiveChart (k := Λ) S.s a), b ∉ q ∧ ((g i : S.wY.R) : S.KY) = G / b := fun i => by
    have hmem : ∀ x, x ∈ S.wY.R → x ∈ localizationAt (projectiveChart (k := Λ) S.s a) q := fun x hx => hRq ▸ hx
    exact (NormalizedBlowupLocalization.mem_localizationAt_iff hq).1 (hmem _ (g i).2)
  choose G b hbq hgG using hfr
  let h : Fin c → S.wY.R := fun i => ⟨b i, hsub _ (b i).2⟩
  have hhU : ∀ i, IsUnitIn S.wY.R ((h i : S.wY.R) : S.KY) := fun i => by
    show IsUnitIn S.wY.R ((b i : _) : S.KY); rw [hRq]; exact NormalizedBlowupLocalization.isUnitIn_localizationAt (hbq i)
  have hGe : ∀ i, ((h i * g i : S.wY.R) : S.KY) = G i := fun i => by
    show (b i : S.KY) * (g i : S.KY) = G i
    rw [hgG i]; field_simp [NormalizedBlowupLocalization.coe_ne_zero_of_not_mem (hbq i)]
  obtain ⟨d, P, hP⟩ := exists_forall_isHomogeneous_aeval_eq_pow_mul (Λ := Λ) (hs a) (fun i => (G i : S.KY)) (fun i => (G i).2)
  have hP' : ∀ i, MvPolynomial.aeval S.s (P i) = S.s a ^ d * ((h i * g i : S.wY.R) : S.KY) := fun i => by
    rw [hGe]; exact (hP i).2
  have hRa' : ∀ j, S.s j / S.s a ∈ S.wY.R := fun j => hsub _ (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hker : ∀ i, h i * g i ∈ RingHom.ker (restrictResidue S.e.η S.e.ρ S.wY.R hle) := fun i =>
    Ideal.mul_mem_left _ _ (hg ▸ Ideal.subset_span ⟨i, rfl⟩)
  refine ⟨c, ⟨{ d := d, P := P, hom := fun i => (hP i).1, nz := ?_, onX := ?_, gen := ?_, indep := ?_ }⟩⟩
  · intro i
    rw [hP' i]
    have hb0 : ((b i : projectiveChart (k := Λ) S.s a) : S.KY) ≠ 0 := NormalizedBlowupLocalization.coe_ne_zero_of_not_mem (hbq i)
    have hg1 : ((g i : S.wY.R) : S.KY) ≠ 0 := fun h0 => hg0' i (Subtype.ext h0)
    exact mul_ne_zero (pow_ne_zero _ (hs a)) (mul_ne_zero hb0 hg1)
  · intro i x hx
    exact apply_eq_zero_of_mem_formIdeal hs (hP' i) S.e.ρ (hle (h i * g i).2) ((mem_ker_restrictResidue_iff _ _ _ hle _).1 (hker i)) x hx
  · have e2 : (⋃ i, formIdeal S.s d (P i) S.wY.R) = ⋃ i, spanIn S.wY.R {((h i * g i : S.wY.R) : S.KY)} := by
      congr 1; funext i; exact formIdeal_eq_spanIn_singleton hs (hP' i) _ hRa'
    rw [e2, spanIn_iUnion_unit_mul_eq_image_span S.wY.R g h (fun i => (isUnitIn_coe_iff _).1 (hhU i)) _ (fun i => rfl), hg]
    ext x; constructor
    · rintro ⟨x', hx', rfl⟩
      exact ⟨x'.2, (S.e.ker ⟨x', hle x'.2⟩).1 ((mem_ker_restrictResidue_iff _ _ _ hle x').1 hx')⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨⟨x, hx1⟩, (mem_ker_restrictResidue_iff _ _ _ hle _).2 ((S.e.ker ⟨x, hle hx1⟩).2 hx2), rfl⟩
  · intro a' hRb l hl hsum k
    let t : S.wY.R := ⟨S.s a / S.s a', hRb a⟩
    let t' : S.wY.R := ⟨S.s a' / S.s a, hRa' a'⟩
    have htt : t * t' = 1 := Subtype.ext (by
      show S.s a / S.s a' * (S.s a' / S.s a) = 1
      field_simp [hs a, hs a'])
    have htU : IsUnit t := isUnit_iff_exists_inv.2 ⟨t', htt⟩
    let L : Fin c → S.wY.R := fun k => ⟨l k, hl k⟩ * t ^ d * h k
    have hE : ∀ k, l k * (MvPolynomial.aeval S.s (P k) / S.s a' ^ d) = ((L k * g k : S.wY.R) : S.KY) := by
      intro k
      rw [hP' k]
      simp only [L, t, Subalgebra.coe_mul, Subalgebra.coe_pow]
      have e : S.s a' ^ d * (S.s a ^ d / S.s a' ^ d) = S.s a ^ d := by field_simp [pow_ne_zero d (hs a')]
      field_simp [pow_ne_zero d (hs a')]
      rw [div_pow, mul_assoc (l k * ((h k : S.wY.R) : S.KY) * ((g k : S.wY.R) : S.KY)), e]; ring
    have hsum' : ((∑ k, L k * g k : S.wY.R) : S.KY) ∈
        spanIn S.wY.R {z | ∃ x ∈ nonUnitsIn S.wY.R, ∃ y ∈ nonUnitsIn S.wY.R, z = x * y} := by
      rw [AddSubmonoidClass.coe_finsetSum]; simp only [← hE]; exact hsum
    rw [mem_spanIn_mul_nonUnitsIn_iff_mem_maximalIdeal_sq] at hsum'
    have hLk := hind L hsum' k
    have : (⟨l k, hl k⟩ : S.wY.R) ∈ IsLocalRing.maximalIdeal S.wY.R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hLk ⊢
      intro hu; exact hLk ((hu.mul (htU.pow d)).mul ((isUnitIn_coe_iff _).1 (hhU k)))
    exact (mem_nonUnitsIn_iff_mem_maximalIdeal ⟨l k, hl k⟩).2 this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.EquivariantResolutionOfWindows.DefiningForms

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.EquivariantResolutionOfWindows
universe u
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem existsLocalDefiningForms : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ExistsLocalDefiningForms Λ p κ red s t φ :=
  fun hB S => DefiningForms.exists_definingForms (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) S

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.EquivariantResolutionOfWindows
