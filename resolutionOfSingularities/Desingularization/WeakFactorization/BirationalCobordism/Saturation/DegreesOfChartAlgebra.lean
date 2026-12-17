import Desingularization.WeakFactorization.BirationalCobordism.Saturation.CoherenceOfWeightedPowers
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.BirationalCobordism.Saturation
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism
universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem le_normalize (B : Subalgebra k L) : B ≤ Desingularization.LogRegularModels.normalization B := by
  intro x hx
  rw [Desingularization.LogRegularModels.normalization]
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := B) (A := L) (x := ⟨x, hx⟩))

theorem parameter_ne_zero (F : GradedExtension k K L) : F.gradingElement ≠ 0 := by
  intro h
  apply F.transcendental
  rw [h]
  exact isAlgebraic_zero

theorem exists_ne_zero_mem_sections {Y : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y J) {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V)
    (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) : ∃ s ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V J, s ≠ 0 := by
  obtain ⟨S, -, hSV, ⟨f, hfS, hf0⟩, hJS⟩ := hJ V hV hVY
  refine ⟨f, ⟨hSV hfS, fun R hR => ?_⟩, hf0⟩
  rw [hJS R hR, _root_.Desingularization.LogRegularModels.spanIn]
  exact Submodule.subset_span hfS

theorem exists_eq_of_isProductOfSections {i : K →ₐ[k] L} {z : L} {V : Subalgebra k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d e : ℕ} {h : L}
    (hP : IsProductOfSections i z V E n d e h) : ∃ H : K, H ≠ 0 ∧ h = i H * z ^ e := by
  obtain ⟨a, -, hsum, g, -, hg0, rfl⟩ := hP
  refine ⟨∏ l, g l, Finset.prod_ne_zero_iff.mpr fun l _ => hg0 l, ?_⟩
  rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum, hsum]

theorem homogeneous_div_mem_chartAlgebra {i : K →ₐ[k] L} {z : L} {V : Subalgebra k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d : ℕ} {h : L}
    {e' : ℕ} (he' : e' ≤ n * d) {g : K} (hg : g ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V (coefficientPower E n d e')) :
    (i g * z ^ e') / h ∈ chartAlgebra i z V E n d h := by
  unfold chartAlgebra
  exact le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨i g * z ^ e', ⟨e', he', g, hg, rfl⟩, rfl⟩))

theorem map_mem_chartAlgebra {i : K →ₐ[k] L} {z : L} {V : Subalgebra k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d : ℕ} {h : L}
    {x : K} (hx : x ∈ V) : i x ∈ chartAlgebra i z V E n d h := by
  unfold chartAlgebra
  exact le_normalize _ (Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩)))

private theorem degree_one_of_sections {i : K →ₐ[k] L} {z : L} (hz : z ≠ 0) {V : Subalgebra k K}
    {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d e : ℕ} {h : L}
    (hP : IsProductOfSections i z V E n d e h) (he1 : e + 1 ≤ n * d) (he0 : 1 ≤ e)
    (hup : ∃ g ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V (coefficientPower E n d (e + 1)), g ≠ 0)
    (hdown : ∃ g ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V (coefficientPower E n d (e - 1)), g ≠ 0) :
    (∃ x : K, x ≠ 0 ∧ i x * z ∈ chartAlgebra i z V E n d h) ∧
      ∃ y : K, y ≠ 0 ∧ i y * z⁻¹ ∈ chartAlgebra i z V E n d h := by
  obtain ⟨H, hH0, rfl⟩ := exists_eq_of_isProductOfSections hP
  have hiH : i H ≠ 0 := (map_ne_zero i).mpr hH0
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  obtain ⟨g, hg, hg0⟩ := hup
  obtain ⟨g', hg', hg'0⟩ := hdown
  refine ⟨⟨g / H, div_ne_zero hg0 hH0, ?_⟩, ⟨g' / H, div_ne_zero hg'0 hH0, ?_⟩⟩
  · have hmem := homogeneous_div_mem_chartAlgebra (i := i) (z := z) (h := i H * z ^ (m + 1)) he1 hg
    have hval : i (g / H) * z = i g * z ^ (m + 1 + 1) / (i H * z ^ (m + 1)) := by
      rw [map_div₀]
      field_simp
      ring
    rw [hval]
    exact hmem
  · have hg'm : g' ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V (coefficientPower E n d m) := by
      simpa using hg'
    have hmem := homogeneous_div_mem_chartAlgebra (i := i) (z := z) (h := i H * z ^ (m + 1)) (e' := m) (by omega) hg'm
    have hval : i (g' / H) * z⁻¹ = i g' * z ^ m / (i H * z ^ (m + 1)) := by
      rw [map_div₀]
      field_simp
      ring
    rw [hval]
    exact hmem

private theorem exists_section_of_common {V : Subalgebra k K}
    {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d : ℕ} {f : K}
    (hfV : f ∈ V) (hf0 : f ≠ 0) (hfE : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, ∀ a ≤ n, f ∈ E a R)
    {e' : ℕ} (he' : e' ≤ n * d) :
    ∃ g ∈ Desingularization.WeakFactorization.BirationalCobordism.sections V (coefficientPower E n d e'), g ≠ 0 := by
  obtain ⟨a, ha, hsum⟩ := exists_composition_bounded n d e' he'
  refine ⟨f ^ d, ⟨pow_mem hfV d, fun R hR => ?_⟩, pow_ne_zero _ hf0⟩
  simp only [coefficientPower, _root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
  apply Submodule.subset_span
  exact ⟨a, ha, hsum, fun _ => f, fun l => hfE R hR _ (ha l), by simp⟩

theorem exists_mem_of_every_degree (F : GradedExtension k K L) {A : Subalgebra k L} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxA : F.embedding x * F.gradingElement ∈ A) (hyA : F.embedding y * F.gradingElement⁻¹ ∈ A) (l : ℤ) : ∃ f : K, f ≠ 0 ∧ F.embedding f * F.gradingElement ^ l ∈ A := by
  rcases l with m | m
  · refine ⟨x ^ m, pow_ne_zero _ hx, ?_⟩
    have heq : F.embedding (x ^ m) * F.gradingElement ^ (Int.ofNat m) =
        (F.embedding x * F.gradingElement) ^ m := by
      rw [map_pow, Int.ofNat_eq_natCast, zpow_natCast, mul_pow]
    rw [heq]
    exact pow_mem hxA m
  · refine ⟨y ^ (m + 1), pow_ne_zero _ hy, ?_⟩
    have heq : F.embedding (y ^ (m + 1)) * F.gradingElement ^ (Int.negSucc m) =
        (F.embedding y * F.gradingElement⁻¹) ^ (m + 1) := by
      rw [map_pow, zpow_negSucc, mul_pow, inv_pow]
    rw [heq]
    exact pow_mem hyA _

end

variable (k : Type u) [Field k]

theorem exists_degree_one_and_neg_one {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
    {Y : _root_.Desingularization.LogRegularModels.Model k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d e : ℕ} (hE : ∀ e', e' ≤ n * d → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (coefficientPower E n d e'))
    {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V) (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {h : L} (he1 : e + 1 ≤ n * d) (he0 : 1 ≤ e)
    (hP : IsProductOfSections F.embedding F.gradingElement V E n d e h) :
    (∃ x : K, x ≠ 0 ∧ F.embedding x * F.gradingElement ∈ chartAlgebra F.embedding F.gradingElement V E n d h) ∧
      ∃ y : K, y ≠ 0 ∧ F.embedding y * F.gradingElement⁻¹ ∈ chartAlgebra F.embedding F.gradingElement V E n d h := by
  exact degree_one_of_sections (parameter_ne_zero F) hP he1 he0
    (exists_ne_zero_mem_sections (hE _ he1) hV hVY)
    (exists_ne_zero_mem_sections (hE _ (by omega)) hV hVY)

theorem degreeIdealsNonzero {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
    (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L) :
    DegreeIdealsNonzero k F Y I a₀ b₀ J0 Jinf D := by
  unfold DegreeIdealsNonzero
  intro hC a ha1 ha d e hd he charts hcharts hcover l R0 hR0
  rw [hcover] at hR0
  simp only [Set.mem_iUnion] at hR0
  obtain ⟨A, hA, hR0A⟩ := hR0
  obtain ⟨V, hV, hVY, h, hP, rfl⟩ := hcharts hA
  obtain ⟨N, hN⟩ := hC.cosupport
  obtain ⟨S, -, hSV, ⟨f, hfS, hf0⟩, hIS⟩ := hC.is_ideal V hV hVY
  have hfE : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, ∀ b ≤ a₀ + b₀ + 1,
      f ^ N ∈ interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) b R := by
    intro R hR b _
    have hRY : R ∈ Y := hVY hR
    have mono : ∀ J : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K,
        (∀ c, ∀ R ∈ Y, J c R ⊆ J (c + 1) R) → ∀ c, J 0 R ⊆ J c R := by
      intro J hJ c
      induction c with
      | zero => exact Set.Subset.refl _
      | succ c ih => exact ih.trans (hJ c R hRY)
    have hfI : f ^ N ∈ Desingularization.SemistableReduction.BallPresentations.powIdeal I N R := by
      rw [Desingularization.SemistableReduction.BallPresentations.powIdeal.eq_1, SetLike.mem_coe]
      apply Submodule.pow_mem_pow
      apply Submodule.subset_span
      rw [hIS R hR, _root_.Desingularization.LogRegularModels.spanIn]
      exact Submodule.subset_span hfS
    rw [interpolatedIdeals.eq_1]
    exact ⟨mono J0 hC.monomial_at_zero b ((hN R hRY).1 hfI),
      mono Jinf hC.monomial_at_infinity _ ((hN R hRY).2 hfI)⟩
  have he0 : 1 ≤ e := by
    subst he
    exact Nat.mul_pos (by omega) hd
  have he1 : e + 1 ≤ (a₀ + b₀ + 1) * d := by
    subst he
    have h1 := Nat.mul_le_mul_right d (show a + 1 ≤ a₀ + b₀ + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  obtain ⟨⟨x, hx0, hxA⟩, ⟨y, hy0, hyA⟩⟩ := degree_one_of_sections (parameter_ne_zero F) hP he1 he0
    (exists_section_of_common (pow_mem (hSV hfS) N) (pow_ne_zero _ hf0) hfE he1)
    (exists_section_of_common (pow_mem (hSV hfS) N) (pow_ne_zero _ hf0) hfE (by omega))
  obtain ⟨g, hg0, hgA⟩ := exists_mem_of_every_degree F hx0 hy0 hxA hyA l
  refine ⟨g, ?_, hg0⟩
  rw [weightIdeal.eq_1, _root_.Desingularization.LogRegularModels.spanIn.eq_1]
  exact Submodule.subset_span ⟨_, hA, hR0A, Algebra.subset_adjoin (Or.inr hgA)⟩

end Desingularization.WeakFactorization.BirationalCobordism.Saturation
