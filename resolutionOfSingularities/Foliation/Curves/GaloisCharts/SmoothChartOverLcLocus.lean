import Foliation.Curves.GaloisCharts.LocalEquationUnitOverLcLocus
import Foliation.Curves.GaloisCharts.CommonBasicOpen
import Foliation.Curves.GaloisCharts.GaloisChartEtaleWhereUnit
import Foliation.Curves.GaloisCharts.ResolutionIsoOverSmoothLocusProof
import Foliation.Compat.Regularity.IntegrallyClosedOfRegular

namespace Foliation.Curves.GaloisCharts

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels GlobalStep

universe u

set_option linter.style.haveILetI false

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem smooth_awaySubalgebra_of_smooth {B : Subalgebra k K} [Algebra.Smooth k B] {f : K} (hf : f ∈ B) (hf0 : f ≠ 0) :
    Algebra.Smooth k (awaySubalgebra k B f) := by
  letI := algebraAwaySubalgebra k B f
  haveI : IsLocalization.Away (⟨f, hf⟩ : B) (awaySubalgebra k B f) := isLocalization_awaySubalgebra_base k B ⟨f, hf⟩ hf0
  haveI : IsScalarTower k B (awaySubalgebra k B f) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Smooth B (awaySubalgebra k B f) := Algebra.Smooth.of_isLocalization_Away (⟨f, hf⟩ : B)
  exact Algebra.Smooth.comp k B (awaySubalgebra k B f)

theorem integralClosureIn_awaySubalgebra_eq_awaySubalgebra_integralClosureIn {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (A : Subalgebra k K) {f : K} (hf : f ∈ A) (hf0 : f ≠ 0) :
    integralClosureIn k (awaySubalgebra k A f) L = awaySubalgebra k (integralClosureIn k A L) (algebraMap K L f) := by
  apply le_antisymm
  · intro x hx
    have hxi : IsIntegral (awaySubalgebra k A f) x := hx
    letI := algebraAwaySubalgebra k A f
    haveI : IsLocalization.Away (⟨f, hf⟩ : A) (awaySubalgebra k A f) := isLocalization_awaySubalgebra_base k A ⟨f, hf⟩ hf0
    haveI : IsScalarTower A (awaySubalgebra k A f) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    obtain ⟨⟨_, n, rfl⟩, hm⟩ :=
      IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨f, hf⟩ : A)) x hxi
    rw [Submonoid.smul_def, Algebra.smul_def] at hm
    have hsm : algebraMap A L ((⟨f, hf⟩ : A) ^ n) = algebraMap K L f ^ n := by
      rw [map_pow]; rfl
    rw [hsm] at hm
    have hmem : algebraMap K L f ^ n * x ∈ integralClosureIn k A L := hm
    have hinv : (algebraMap K L f)⁻¹ ∈ awaySubalgebra k (integralClosureIn k A L) (algebraMap K L f) :=
      inv_mem_awaySubalgebra_base k _ _
    have hf0' : algebraMap K L f ≠ 0 := (map_ne_zero _).2 hf0
    have hx' : x = algebraMap K L f ^ n * x * ((algebraMap K L f)⁻¹) ^ n := by
      rw [mul_comm (algebraMap K L f ^ n) x, mul_assoc, ← mul_pow, mul_inv_cancel₀ hf0', one_pow, mul_one]
    rw [hx']
    exact mul_mem (base_le_awaySubalgebra k _ _ hmem) (pow_mem hinv n)
  · apply Algebra.adjoin_le
    rintro x (rfl | hx)
    · show IsIntegral (awaySubalgebra k A f) _
      have : (algebraMap K L f)⁻¹ = algebraMap (awaySubalgebra k A f) L ⟨f⁻¹, inv_mem_awaySubalgebra_base k A f⟩ := by
        show _ = algebraMap K L f⁻¹
        rw [map_inv₀]
      rw [this]; exact isIntegral_algebraMap
    · have hxi : IsIntegral A x := hx
      letI := algebraAwaySubalgebra k A f
      haveI : IsScalarTower A (awaySubalgebra k A f) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      exact hxi.tower_top

theorem exists_fraction_adjoin_of_adjoin_eq_top {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (A₀ : Subalgebra k K) (hfr : HasFractionField k A₀) {g ζ : L} (hadj : IntermediateField.adjoin K {g, ζ} = ⊤) :
    ∀ x : L, ∃ a ∈ Algebra.adjoin A₀ ({g, ζ} : Set L), ∃ b ∈ Algebra.adjoin A₀ ({g, ζ} : Set L),
      b ≠ 0 ∧ x = a / b := by
  let S0 : Subalgebra A₀ L := Algebra.adjoin A₀ ({g, ζ} : Set L)
  have hmap : ∀ a : K, a ∈ A₀ → algebraMap K L a ∈ S0 := fun a ha => by
    have e : algebraMap A₀ L ⟨a, ha⟩ = algebraMap K L a := rfl
    rw [← e]; exact S0.algebraMap_mem _
  let S : Subalgebra k L := S0.restrictScalars k
  have h := fractionField_eq_top_of_base_and_generators (K := K) S ({g, ζ} : Set L)
      (fun c => by
        obtain ⟨a, ha, b, hb', hb0, rfl⟩ := hfr c
        exact ⟨algebraMap K L a, hmap a ha, algebraMap K L b, hmap b hb', (map_ne_zero _).2 hb0,
          by rw [map_div₀]⟩)
      (fun z hz => ⟨z, (Algebra.subset_adjoin hz : z ∈ S0), 1, S.one_mem, one_ne_zero, (div_one z).symm⟩) hadj
  intro x
  obtain ⟨a, ha, b, hb, hb0, e⟩ := h x
  exact ⟨a, ha, b, hb, hb0, e⟩

theorem smooth_integralClosureIn_of_etale {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (A₀ : Subalgebra k K) [Algebra.Smooth k A₀] [Algebra.Etale A₀ (integralClosure A₀ L)] :
    Algebra.Smooth k (integralClosureIn k A₀ L) := by
  have : Algebra.Smooth k (integralClosure A₀ L) := Algebra.Smooth.comp k A₀ (integralClosure A₀ L)
  exact this

theorem exists_smooth_awaySubalgebra_integralClosureIn_of_lcLocus [CharZero k] {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    {D : Derivation k K K} (hD : D ≠ 0) {sX sW : ℕ} {AX : Fin sX → Subalgebra k K}
    {AW : Fin sW → Subalgebra k K} {m : ℕ} (hW : IsPartialResolutionSetup k D AW AX m) (hXs : ∀ j, Algebra.Smooth k (AX j))
    {A : Subalgebra k K} {G l : K} (hA : IsDeltaEquationPiece k D AW AX m A G l) {g ζ : L}
    (hch : IsGaloisChart k A m G g ζ (integralClosureIn k A L))
    {OX : Subalgebra k K} (hOX : IsLocalRingOfModel k AX OX) (hlc : InLogCanonicalLocus k D OX)
    (hOA : IsLocalRingOfPiece k A OX) :
    ∃ h ∈ A, h ≠ 0 ∧ h⁻¹ ∈ OX ∧ Algebra.Smooth k (awaySubalgebra k (integralClosureIn k A L) (algebraMap K L h)) := by
  have hb := subalgebraSpectrumProperties k
  obtain ⟨hGO, hGiO⟩ := pieceEquation_isUnit_of_lcLocus hD hW hA hOX hlc hOA
  have hG0 : G ≠ 0 := (hA.2.2.2.2.1 OX hOA).1
  obtain ⟨j, hOXj⟩ := (isLocalRingOfModel_iff_mem_spec AX OX).1 hOX
  have hn : IsNormalModel k AX := fun R hR =>
    haveI := hW.2.1 R hR
    Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing R
  have hcj : IsAffineChart (AX j) := isChart_of_isNormalModel hW.1.1 hn j
  have hicj : IsIntegrallyClosed (AX j) := (hb.chart hcj).2.2.1
  obtain ⟨f₁, f₂, A₀, hf₁, hf₂, hf₁0, hf₂0, hf₁i, -, hA₁, hA₂, hGA₀, hGiA₀, -, hA₀fr, hA₀ic⟩ :=
    existsCommonBasicOpen k K A (AX j) OX hA.1 hA.2.1 hA.2.2.1 hcj.1 hcj.2.1 hicj hOA
      ((isLocalRingOfPiece_iff_mem_spec' _ _).2 hOXj) G hGO hG0 hGiO
  have hsm0 : Algebra.Smooth k A₀ := by
    haveI := hXs j
    rw [← hA₂]; exact smooth_awaySubalgebra_of_smooth hf₂ hf₂0
  obtain ⟨-, -, hm, hgm, hζ, hadj, -⟩ := hch
  have hA₀L : ∀ x : A₀, algebraMap A₀ L x = algebraMap K L (x : K) := fun _ => rfl
  have hinj : Function.Injective (algebraMap A₀ L) := by
    intro x y h; rw [hA₀L, hA₀L] at h; exact Subtype.ext ((algebraMap K L).injective h)
  have hmu : IsUnit (m : A₀) := by
    have hmk : (m : k) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    simpa using (isUnit_iff_ne_zero.2 hmk).map (algebraMap k A₀)
  have hGu : IsUnit (⟨G, hGA₀⟩ : A₀) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨G⁻¹, hGiA₀⟩, Subtype.ext ?_⟩
    show G * G⁻¹ = 1
    exact mul_inv_cancel₀ hG0
  haveI : IsIntegrallyClosed A₀ := hA₀ic
  have hgen := exists_fraction_adjoin_of_adjoin_eq_top A₀ hA₀fr hadj
  have het : Algebra.Etale A₀ (integralClosure A₀ L) :=
    adjoinRootAndUnityEtaleIntegralClosure A₀ L hinj m hmu ⟨G, hGA₀⟩ hGu g ζ hgm hζ.pow_eq_one hgen
  haveI := hsm0; haveI := het
  have hsmI : Algebra.Smooth k (integralClosureIn k A₀ L) := smooth_integralClosureIn_of_etale A₀
  have heq : integralClosureIn k A₀ L = awaySubalgebra k (integralClosureIn k A L) (algebraMap K L f₁) := by
    rw [← hA₁]; exact integralClosureIn_awaySubalgebra_eq_awaySubalgebra_integralClosureIn A hf₁ hf₁0
  refine ⟨f₁, hf₁, hf₁0, hf₁i, ?_⟩
  rw [← heq]; exact hsmI

end Foliation.Curves.GaloisCharts
