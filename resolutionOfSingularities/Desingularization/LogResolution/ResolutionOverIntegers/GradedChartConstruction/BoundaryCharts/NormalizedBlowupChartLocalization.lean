import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.UnitFractions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u

namespace UnitFractions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Polynomial

variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

def unitSubmonoid (D R : Subalgebra k L) : Submonoid L where
  carrier := {s | s ∈ D ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R s}
  mul_mem' := fun ha hb => ⟨D.mul_mem ha.1 hb.1, isUnitIn_mul ha.2 hb.2⟩
  one_mem' := ⟨D.one_mem, isUnitIn_one R⟩

theorem mem_unitFractions_normalization_of_isIntegral {A1 C0 D0 R : Subalgebra k L} {d : L} (hdC : d ∈ C0) (hdU : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R d)
    (hA1 : ∀ a ∈ A1, ∃ n : ℕ, d ^ n * a ∈ C0)
    (hC0 : ∀ c ∈ C0, ∃ s ∈ D0, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R s ∧ s * c ∈ D0) {x : L} (hx : IsIntegral A1 x) :
    x ∈ unitFractions (normalization D0) R := by
  obtain ⟨e, ⟨n, rfl⟩, he⟩ := exists_isIntegral_mul_of_isIntegral (C := A1) (D := C0) (Submonoid.powers d)
    (fun s hs => by obtain ⟨m, rfl⟩ := hs; exact C0.pow_mem hdC m)
    (fun a ha => by obtain ⟨m, hm⟩ := hA1 a ha; exact ⟨d ^ m, ⟨m, rfl⟩, hm⟩) hx
  obtain ⟨s, ⟨hsD, hsU⟩, hs⟩ := exists_isIntegral_mul_of_isIntegral (C := C0) (D := D0) (unitSubmonoid D0 R) (fun s h => h.1)
    (fun c hc => by obtain ⟨s, h1, h2, h3⟩ := hC0 c hc; exact ⟨s, ⟨h1, h2⟩, h3⟩) he
  obtain ⟨s', hs'D, hs'U, hs'e⟩ := hC0 (d ^ n) (C0.pow_mem hdC n)
  have hwU : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (s * (s' * d ^ n)) := isUnitIn_mul hsU (isUnitIn_mul hs'U (isUnitIn_pow hdU n))
  refine ⟨s' * (s * (d ^ n * x)), (normalization D0).mul_mem (IntegralClosureLocalization.le_normalization D0 hs'D)
    (IntegralClosureLocalization.mem_normalization_iff.2 hs), s * (s' * d ^ n), IntegralClosureLocalization.le_normalization D0 (D0.mul_mem hsD hs'e), hwU, ?_⟩
  have e : s' * (s * (d ^ n * x)) = x * (s * (s' * d ^ n)) := by ring
  rw [e, mul_div_cancel_right₀ _ hwU.2.1]

end UnitFractions

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UnitFractions Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators in
theorem normalizedBlowupChartLocalization (k : Type u) [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupCharts.NormalizedBlowupChartLocalization k := by
  intro L _ _ baseAlgebra T R1 r f J j hA0T hTfrac _hloc hdom hfA0 hf0 hJ hjJ hj0 hfR1 hR1
  generalize hA1def : Algebra.adjoin k ((T : Set L) ∪ (fun x => x / j) '' J) = A1 at hR1
  obtain ⟨P, hP, rfl⟩ := hR1
  have hgen : ∀ y ∈ (T : Set L) ∪ (fun x => x / j) '' J, y ∈ A1 := fun y hy => hA1def ▸ Algebra.subset_adjoin hy
  set C0 := Algebra.adjoin k ((T : Set L) ∪ Set.range fun i => f i / f 0) with hC0def
  set D0 := Algebra.adjoin k ((baseAlgebra : Set L) ∪ Set.range fun i => f i / f 0) with hD0def
  set R := localizationAt (normalization A1) P with hRdef
  have hBR : normalization A1 ≤ R := TrivialSeminorm.le_localizationAt _ P
  have hRICl : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsIntegrallyClosedIn k R := integrallyClosedLocalization k L (normalization A1) P hP (integrallyClosedNormalization k L A1)
  have hTC0 : T ≤ C0 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hfC0 : ∀ i, f i / f 0 ∈ C0 := fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hC0R : C0 ≤ R := Algebra.adjoin_le (by
    rintro x (hx | ⟨i, rfl⟩)
    · exact hdom.1 hx
    · exact hfR1 i)
  have hD0R : D0 ≤ R := Algebra.adjoin_le (by
    rintro x (hx | ⟨i, rfl⟩)
    · exact hdom.1 (hA0T hx)
    · exact hfR1 i)
  have hChartLe : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart baseAlgebra f ≤ R := fun x hx =>
    hRICl x (IntegralClosureLocalization.isIntegral_of_le hD0R (IntegralClosureLocalization.mem_normalization_iff.1 hx))
  have hJC : ∀ g ∈ J, g / f 0 ∈ C0 := by
    intro g hg
    rw [hJ] at hg
    change g ∈ Submodule.span T (Set.range f) at hg
    induction hg using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hfC0 i
    | zero => rw [zero_div]; exact C0.zero_mem
    | add x y _ _ a b => rw [add_div]; exact C0.add_mem a b
    | smul t x _ a => rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact C0.mul_mem (hTC0 t.2) a
  have hf0J : f 0 ∈ J := by
    rw [hJ]; exact Submodule.subset_span ⟨0, rfl⟩
  have hdC : j / f 0 ∈ C0 := hJC j hjJ
  have hdU : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (j / f 0) := ⟨hC0R hdC, div_ne_zero hj0 hf0, by
    rw [inv_div]
    exact hBR (IntegralClosureLocalization.le_normalization A1 (hgen _ (Or.inr ⟨f 0, hf0J, rfl⟩)))⟩
  have hA1 : ∀ a ∈ A1, ∃ n : ℕ, (j / f 0) ^ n * a ∈ C0 := by
    intro a ha
    rw [← hA1def] at ha
    obtain ⟨s, ⟨n, rfl⟩, hs⟩ := exists_mul_mem_of_mem_adjoin (D := C0) (Submonoid.powers (j / f 0))
      (fun s hs => by obtain ⟨m, rfl⟩ := hs; exact C0.pow_mem hdC m) (by
        rintro x (hx | ⟨g, hg, rfl⟩)
        · exact ⟨1, Submonoid.one_mem _, by rw [one_mul]; exact hTC0 hx⟩
        · refine ⟨j / f 0, Submonoid.mem_powers _, ?_⟩
          have e : j / f 0 * (g / j) = g / f 0 := by field_simp
          rw [e]; exact hJC g hg) ha
    exact ⟨n, hs⟩
  have hC0 : ∀ c ∈ C0, ∃ s ∈ D0, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R s ∧ s * c ∈ D0 := by
    intro c hc
    obtain ⟨s, ⟨h1, h2⟩, h3⟩ := exists_mul_mem_of_mem_adjoin (D := D0) (unitSubmonoid D0 R) (fun s h => h.1) (by
      rintro x (hx | ⟨i, rfl⟩)
      · obtain ⟨a, ha, s, hs, hsu, rfl⟩ := hTfrac hx
        have hs0 : s ≠ 0 := hsu.2.1
        refine ⟨s, ⟨Algebra.subset_adjoin (Or.inl hs), hdom.1 hsu.1, hs0, hdom.1 hsu.2.2⟩, ?_⟩
        have e : s * (a / s) = a := by field_simp
        rw [e]; exact Algebra.subset_adjoin (Or.inl ha)
      · exact ⟨1, ⟨D0.one_mem, isUnitIn_one R⟩, by rw [one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩) hc
    exact ⟨s, h1, h2, h3⟩
  have hNormalizationUnitFractions : ∀ x ∈ normalization A1, x ∈ unitFractions (Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart baseAlgebra f) R := fun x hx =>
    mem_unitFractions_normalization_of_isIntegral hdC hdU hA1 hC0 (IntegralClosureLocalization.mem_normalization_iff.1 hx)
  have hRF : R ≤ unitFractions (Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart baseAlgebra f) R := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨b, hb, rfl⟩)
    · exact hNormalizationUnitFractions y hy
    · obtain ⟨b1, hb1, w1, hw1, hw1u, he⟩ := hNormalizationUnitFractions b b.2
      have hbU : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (b : L) := TrivialSeminorm.isUnitIn_localizationAt hb
      have hb1e : b1 = (b : L) * w1 := by rw [he, div_mul_cancel₀ _ hw1u.2.1]
      refine ⟨w1, hw1, b1, hb1, by rw [hb1e]; exact isUnitIn_mul hbU hw1u, ?_⟩
      rw [he, inv_div]
  exact ⟨hChartLe, fun h hh => hRF hh⟩

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
