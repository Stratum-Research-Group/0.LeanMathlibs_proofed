import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SncMonomialLattice
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
namespace NormalizedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_subset_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : spanIn R A ⊆ spanIn S A := by
  intro x (hx' : x ∈ Submodule.span R A)
  show x ∈ Submodule.span S A
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span S A).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span S A).add_mem hx hy
  | smul r x _ hx => exact (Submodule.span S A).smul_mem (⟨r, h r.2⟩ : S) hx

theorem spanIn_subset_of_subset {R : Subalgebra k K} {A : Set K} (h : A ⊆ R) : spanIn R A ⊆ R := by
  intro x (hx' : x ∈ Submodule.span R A)
  induction hx' using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => simpa [Algebra.smul_def] using R.mul_mem r.2 hx

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨le_trans h2.1 h1.1, fun _ hx => h1.2 (h2.2 hx)⟩

theorem liesOver_trans {W W' W'' : PointSpace k K} (h1 : LiesOver W W') (h2 : LiesOver W' W'') : LiesOver W W'' := by
  intro R hR
  obtain ⟨R', hR', h⟩ := h1 R hR
  obtain ⟨R'', hR'', h'⟩ := h2 R' hR'
  exact ⟨R'', hR'', dominates_trans h h'⟩

theorem monomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (a - b) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e b := by
  simp only [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial, Pi.sub_apply, zpow_sub]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]

theorem monomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e a ≠ 0 := by
  simp only [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial]; exact Units.ne_zero _

theorem adjoin_le_adjoin_of_forall_eq_mul (R : Subalgebra k K) {X Y : Set K} (h : ∀ x ∈ X, ∃ u ∈ R, ∃ y ∈ Y, x = u * y) :
    Algebra.adjoin k ((R : Set K) ∪ X) ≤ Algebra.adjoin k ((R : Set K) ∪ Y) := by
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · obtain ⟨u, hu, y, hy, rfl⟩ := h x hx
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hu)) (Algebra.subset_adjoin (Or.inr hy))

theorem div_mem_of_isUnitIn {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact R.mul_mem hx.1 hy.2.2

theorem normalizedBlowupChart_eq {R : Subalgebra k K} {T : Set K} {s : K} {r : ℕ} (e : Fin r → Kˣ) (a : K → Fin r → ℤ)
    (hsT : s ∈ T) (hu : ∀ t ∈ T, IsUnitIn R (t / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (a t))) (g : ℕ → K) (n : ℕ) (hg0 : g 0 = s)
    (hgT : ∀ i, g i ∈ T) (hTg : ∀ t ∈ T, ∃ i ∈ Set.Iic n, g i = t) :
    normalizedBlowupChart R T s = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (Algebra.adjoin k ((R : Set K) ∪
      (fun i => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (a (g i) - a (g 0))) '' Set.Iic n)) := by
  unfold normalizedBlowupChart
  have hs := hu s hsT
  have hs0 : s ≠ 0 := by intro h; apply hs.2.1; rw [h, zero_div]
  congr 1
  apply le_antisymm
  · apply adjoin_le_adjoin_of_forall_eq_mul
    rintro x ⟨t, ht, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hTg t ht
    have ht' := hu (g i) ht
    refine ⟨(g i / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (a (g i))) / (s / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (a s)), div_mem_of_isUnitIn ht' hs, _, ⟨i, hi, rfl⟩, ?_⟩
    simp only [hg0, monomial_sub]
    have h1 := monomial_ne_zero e (a (g i))
    have h2 := monomial_ne_zero e (a s)
    field_simp
  · apply adjoin_le_adjoin_of_forall_eq_mul
    rintro x ⟨i, hi, rfl⟩
    have ht' := hu (g i) (hgT i)
    have hgi : g i ≠ 0 := by intro h; apply ht'.2.1; rw [h, zero_div]
    refine ⟨(s / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (a s)) / (g i / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial e (a (g i))), div_mem_of_isUnitIn hs ht', _, ⟨g i, hgT i, rfl⟩, ?_⟩
    simp only [hg0, monomial_sub]
    have h1 := monomial_ne_zero e (a (g i))
    have h2 := monomial_ne_zero e (a s)
    field_simp

end NormalizedBlowupChart
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
