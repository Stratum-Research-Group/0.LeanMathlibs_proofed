import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp only [unitMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem unitMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial]

theorem unitMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 :=
  Units.ne_zero _

theorem unitMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e (-a) = (unitMonomial e a)⁻¹ := by
  have h := unitMonomial_add e a (-a)
  rw [add_neg_cancel, unitMonomial_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (m : ℕ) : unitMonomial e (m • a) = unitMonomial e a ^ m := by
  induction m with
  | zero => simp [unitMonomial_zero]
  | succ m ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {x y : K} : y ∈ spanIn R {x} ↔ ∃ a ∈ R, y = a * x := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem radicalIn_subset_of_pow_eq_mul {R : Subalgebra k K} {x x' : K} (N : ℕ) (w : K) (hw : w ∈ R) (h : x ^ N = w * x') :
    radicalIn R {x} ⊆ radicalIn R {x'} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨a, ha, hfa⟩ := mem_spanIn_singleton_iff.1 hn
  refine ⟨hf, n * N, mem_spanIn_singleton_iff.2 ⟨a ^ N * w, R.mul_mem (R.pow_mem ha N) hw, ?_⟩⟩
  rw [pow_mul, hfa, mul_pow, h]
  ring

theorem le_of_mem_spec {A R : Subalgebra k K} (hR : R ∈ spec A) : A ≤ R := by
  obtain ⟨P, -, rfl⟩ := hR
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem unitMonomial_mem_chart {p : ℕ} {A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α β : Fin r → ℤ} (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {q : Fin r → ℤ} (hq : q ∈ Q) : unitMonomial e q ∈ A :=
  T.emem q hq

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents
