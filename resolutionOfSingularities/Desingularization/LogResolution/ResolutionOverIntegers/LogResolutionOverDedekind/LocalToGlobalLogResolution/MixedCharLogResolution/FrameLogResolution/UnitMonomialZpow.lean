import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MonoidAdjoinDifferences
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitFace
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NonnegOrthant
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationAwayRange
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem unitMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e (-a) = (unitMonomial e a)⁻¹ := by
  simp [unitMonomial, zpow_neg, Finset.prod_inv_distrib]

theorem unitMonomial_zsmul {r : ℕ} (e : Fin r → Kˣ) (s : ℤ) (a : Fin r → ℤ) : unitMonomial e (s • a) = (unitMonomial e a) ^ s := by
  simp only [unitMonomial, Pi.smul_apply, smul_eq_mul]
  rw [← Units.val_zpow_eq_zpow_val, ← Finset.prod_zpow]
  congr 2
  funext i
  rw [← zpow_mul, mul_comm]

theorem unitMonomial_add_zsmul_add_zsmul {r : ℕ} (e : Fin r → Kˣ) (b α q₀ : Fin r → ℤ) (s t : ℤ) :
    unitMonomial e (b + s • α + t • q₀) = unitMonomial e b * unitMonomial e α ^ s * unitMonomial e q₀ ^ t := by
  rw [unitMonomial_add, unitMonomial_add, unitMonomial_zsmul, unitMonomial_zsmul]

theorem zpow_mem_of_isUnitIn {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (s : ℤ) : x ^ s ∈ R := by
  rcases s with n | n
  · rw [Int.ofNat_eq_coe, zpow_natCast]; exact R.pow_mem hx.1 n
  · rw [zpow_negSucc, ← inv_pow]; exact R.pow_mem hx.2.2 _

theorem isUnitIn_of_dominates {R' R'' : Subalgebra k K} (hd : Dominates R' R'') {x : K} (hx : x ∈ R'')
    (hu : IsUnitIn R' x) : IsUnitIn R'' x := by
  by_contra h
  exact (hd.2 ⟨hx, h⟩).2 hu

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem mem_spec_of_isUnitIn_unitMonomial (hB : ChartAxioms k) {A₂ A' : Subalgebra k K} {r : ℕ} {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α q₀ : Fin r → ℤ} (hle : A₂ ≤ A')
    (hA' : A' = Algebra.adjoin k ((A₂ : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}))
    (hQA : ∀ q ∈ Q, unitMonomial e q ∈ A₂) (hα : α ∈ Q) (hq₀ : q₀ ∈ Q)
    (hcov : ∀ a ∈ Q', ∃ b ∈ Q, ∃ s t : ℤ, a = b + s • α + t • q₀) (hneg : ∃ a ∈ Q', ∃ s : ℤ, -q₀ = a + s • α)
    {R' : Subalgebra k K} (hR' : R' ∈ spec A') (hu : IsUnitIn R' (unitMonomial e α)) : R' ∈ spec A₂ := by
  have hA'R' : A' ≤ R' := (hB.spec_iff.1 hR').2.1
  have hloc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR').1
  obtain ⟨R'', ⟨hR'', hdom⟩, -⟩ := hB.centre hloc (hle.trans hA'R')
  have hR''le : A₂ ≤ R'' := (hB.spec_iff.1 hR'').2.1
  have huα : IsUnitIn R'' (unitMonomial e α) := isUnitIn_of_dominates hdom (hR''le (hQA α hα)) hu
  have hq₀R' : IsUnitIn R' (unitMonomial e q₀) := by
    obtain ⟨a, ha, s, hs⟩ := hneg
    have ha' : unitMonomial e a ∈ R' := hA'R' (by rw [hA']; exact Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))
    have hinv : (unitMonomial e q₀)⁻¹ = unitMonomial e a * unitMonomial e α ^ s := by
      rw [← unitMonomial_neg, hs, unitMonomial_add, unitMonomial_zsmul]
    refine ⟨hA'R' (hle (hQA q₀ hq₀)), Units.ne_zero _, ?_⟩
    rw [hinv]; exact R'.mul_mem ha' (zpow_mem_of_isUnitIn hu s)
  have huq : IsUnitIn R'' (unitMonomial e q₀) := isUnitIn_of_dominates hdom (hR''le (hQA q₀ hq₀)) hq₀R'
  have hA'R'' : A' ≤ R'' := by
    rw [hA']
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨q, hq, rfl⟩)
    · exact hR''le hx
    · obtain ⟨b, hb, s, t, rfl⟩ := hcov q hq
      rw [unitMonomial_add_zsmul_add_zsmul]
      exact R''.mul_mem (R''.mul_mem (hR''le (hQA b hb)) (zpow_mem_of_isUnitIn huα s)) (zpow_mem_of_isUnitIn huq t)
  have hR''A' : R'' ∈ spec A' := hB.mid hR'' hle hA'R''
  have heq : R' = R'' := (hB.centre hloc hA'R').unique ⟨hR', dominates_refl R'⟩ ⟨hR''A', hdom⟩
  rw [heq]; exact hR''

theorem mem_radicalIn_singleton_of_forall_mem_spec {R : Subalgebra k K} {x g : K} (hx : x ∈ R) (hg : g ∈ R)
    (h : ∀ R₂ ∈ spec R, g ∈ nonUnitsIn R₂ → x ∈ nonUnitsIn R₂) : x ∈ radicalIn R {g} := by
  by_contra hn
  have hn' : (⟨x, hx⟩ : R) ∉ (Ideal.span {(⟨g, hg⟩ : R)}).radical := by
    intro h'; exact hn ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.mem_radicalIn_singleton_iff (⟨g, hg⟩ : R) ⟨x, hx⟩).2 h')
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf] at hn'
  push_neg at hn'
  obtain ⟨P, ⟨hgP, hP⟩, hxP⟩ := hn'
  have hR₂ : localizationAt R P ∈ spec R := ⟨P, hP, rfl⟩
  have hgP' : (⟨g, hg⟩ : R) ∈ P := hgP (Ideal.subset_span rfl)
  have hgN : g ∈ nonUnitsIn (localizationAt R P) := by
    refine ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion.mem_localizationAt_of_mem hg, fun hu => ?_⟩
    exact ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.isUnitIn_localizationAt_iff hP (⟨g, hg⟩ : R)).1 hu) hgP'
  exact (h _ hR₂ hgN).2 ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.isUnitIn_localizationAt_iff hP (⟨x, hx⟩ : R)).2 hxP)

theorem spanIn_mono {B R : Subalgebra k K} (h : B ≤ R) {X Y : Set K} (hXY : X ⊆ Y) :
    spanIn B X ⊆ spanIn R Y := by
  intro x hx
  have hx' : x ∈ Submodule.span B X := hx
  clear hx
  show x ∈ Submodule.span R Y
  induction hx' using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span (hXY hz)
  | zero => exact Submodule.zero_mem _
  | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
  | smul a z _ hz =>
    have e : (a • z : K) = ((⟨a.1, h a.2⟩ : R) • z) := rfl
    rw [e]; exact Submodule.smul_mem _ _ hz

theorem spanIn_spanIn (R : Subalgebra k K) (X : Set K) : spanIn R (spanIn R X) = spanIn R X := by
  unfold spanIn; rw [Submodule.span_eq]

theorem spanIn_subset_radicalIn_singleton {R : Subalgebra k K} {X : Set K} {g : K} (hX : X ⊆ radicalIn R {g}) :
    spanIn R X ⊆ radicalIn R {g} := by
  intro x hx
  have hx' : x ∈ Submodule.span R X := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem z hz => exact hX hz
  | zero => exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.zero_mem_radicalIn
  | add z w _ _ hz hw => exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.add_mem_radicalIn hz hw
  | smul a z _ hz =>
    rw [Subalgebra.smul_def]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension.mul_mem_radicalIn a.2 hz

theorem mem_radicalIn_of_pow_mem {R : Subalgebra k K} {I : Set K} {f : K} (hf : f ∈ R) {n : ℕ}
    (hn : f ^ n ∈ radicalIn R I) : f ∈ radicalIn R I := by
  obtain ⟨-, m, hm⟩ := hn
  exact ⟨hf, n * m, by rw [pow_mul]; exact hm⟩

theorem allDivisorsIdeal_mono {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {R R' : Subalgebra k K} (h : R ≤ R') :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R ⊆ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R' :=
  fun f hf => ⟨h hf.1, fun O hO hRO => hf.2 O hO (h.trans hRO)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences
