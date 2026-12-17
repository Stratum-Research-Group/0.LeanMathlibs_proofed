import Desingularization.WeakFactorization.BirationalCobordism.HomogeneousUnitsOfNormalization
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies

universe u

variable {k : Type u} [Field k]

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]

private lemma unitsec_isUnitIn_of_mul_inv {R : Subalgebra k L} {w u : L} (hw : w ∈ R) (hu : u⁻¹ ∈ R)
    (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (w * u⁻¹)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R w := by
  rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1] at h ⊢
  obtain ⟨-, h0, hinv⟩ := h
  have hw0 : w ≠ 0 := left_ne_zero_of_mul h0
  have hu0 : u ≠ 0 := fun hu0 => h0 (by simp [hu0])
  refine ⟨hw, hw0, ?_⟩
  have hwu : w⁻¹ = (w * u⁻¹)⁻¹ * u⁻¹ := by
    rw [mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
  rw [hwu]
  exact R.mul_mem hinv hu

private lemma unitsec_isUnitIn_or_of_add {R : Subalgebra k L}
    (hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {a b : L}
    (ha : a ∈ R) (hb : b ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (a + b)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R a ∨
      _root_.Desingularization.LogRegularModels.IsUnitIn R b := by
  rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1] at h
  obtain ⟨-, h0, hinv⟩ := h
  rw [Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra.eq_1] at hRl
  rcases hRl (a * (a + b)⁻¹) (R.mul_mem ha hinv) with h1 | h1
  · exact Or.inl (unitsec_isUnitIn_of_mul_inv ha hinv h1)
  · right
    have hsub : 1 - a * (a + b)⁻¹ = b * (a + b)⁻¹ := by
      calc 1 - a * (a + b)⁻¹ = (a + b) * (a + b)⁻¹ - a * (a + b)⁻¹ := by rw [mul_inv_cancel₀ h0]
        _ = b * (a + b)⁻¹ := by ring
    rw [hsub] at h1
    exact unitsec_isUnitIn_of_mul_inv hb hinv h1

private lemma unitsec_exists_isUnitIn_of_sum {R : Subalgebra k L}
    (hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {ι : Type*}
    (t : Finset ι) (y : ι → L) (hy : ∀ i ∈ t, y i ∈ R)
    (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (∑ i ∈ t, y i)) :
    ∃ i ∈ t, _root_.Desingularization.LogRegularModels.IsUnitIn R (y i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, _root_.Desingularization.LogRegularModels.IsUnitIn.eq_1] at h
    exact absurd rfl h.2.1
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj] at h
    have htR : ∑ i ∈ t, y i ∈ R :=
      Subalgebra.sum_mem R fun i hi => hy i (Finset.mem_insert_of_mem hi)
    rcases unitsec_isUnitIn_or_of_add hRl (hy j (Finset.mem_insert_self j t)) htR h with h1 | h1
    · exact ⟨j, Finset.mem_insert_self j t, h1⟩
    · obtain ⟨i, hi, hu⟩ := ih (fun i hi => hy i (Finset.mem_insert_of_mem hi)) h1
      exact ⟨i, Finset.mem_insert_of_mem hi, hu⟩

private lemma unitsec_isUnitIn_left_of_mul {R : Subalgebra k L} {x y : L} (hx : x ∈ R) (hy : y ∈ R)
    (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1] at h ⊢
  obtain ⟨-, h0, hinv⟩ := h
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
  refine ⟨hx, hx0, ?_⟩
  have hxy : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, mul_comm x⁻¹, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]
  rw [hxy]
  exact R.mul_mem hy hinv

theorem exists_unit_section_of_homogeneous_unit (F : GradedExtension k K L) (V : Subalgebra k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d a : ℕ) (H : K) (hH0 : H ≠ 0)
    {R : Subalgebra k L} (hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    (hCR : Algebra.adjoin k ((V.map F.embedding : Set L) ∪
      (fun f => f / (F.embedding H * F.gradingElement ^ (a * d))) '' homogeneousSections F.embedding F.gradingElement V E n d) ≤ R) {x : L}
    (hx : x ∈ Algebra.adjoin k ((V.map F.embedding : Set L) ∪
      (fun f => f / (F.embedding H * F.gradingElement ^ (a * d))) '' homogeneousSections F.embedding F.gradingElement V E n d))
    (hxu : _root_.Desingularization.LogRegularModels.IsUnitIn R x) {m' : ℤ} (hxm : x ∈ F.homogeneousPart m') (s : ℤ) (hs : 0 < s * m') :
    ∃ e g, g ∈ sections V (coefficientPower E n d e) ∧ e ≤ n * d ∧
      _root_.Desingularization.LogRegularModels.IsUnitIn R (F.embedding g * F.gradingElement ^ e / (F.embedding H * F.gradingElement ^ (a * d))) ∧ 0 < s * ((e : ℤ) - a * d) := by
  classical
  by_contra hG
  set S : Set L := (V.map F.embedding : Set L) ∪
    (fun f => f / (F.embedding H * F.gradingElement ^ (a * d))) ''
      homogeneousSections F.embedding F.gradingElement V E n d with hS
  have hemb : ∀ g : K, F.embedding g ∈ F.homogeneousPart 0 := by
    intro g
    rw [GradedExtension.homogeneousPart.eq_1, F.mem_grading_iff, HasMuWeight.eq_1]
    exact ⟨g, by simp⟩
  have hz1 : F.gradingElement ∈ F.homogeneousPart 1 := by
    rw [GradedExtension.homogeneousPart.eq_1, F.mem_grading_iff, HasMuWeight.eq_1]
    exact ⟨1, by simp⟩
  have hinvdeg : ∀ {y : L} {δ : ℤ}, y ∈ F.homogeneousPart δ → y⁻¹ ∈ F.homogeneousPart (-δ) := by
    intro y δ hy
    rw [GradedExtension.homogeneousPart.eq_1] at hy ⊢
    exact F.grading.inv _ y hy
  have h1deg : (1 : L) ∈ F.homogeneousPart 0 := by simpa using hemb 1
  have key : ∀ m ∈ Submonoid.closure S, m ∈ R ∧ ∃ δ : ℤ, m ∈ F.homogeneousPart δ ∧
      (0 < s * δ → ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R m) := by
    intro m hm
    induction hm using Submonoid.closure_induction with
    | mem m hmS =>
      have hmR : m ∈ R := hCR (Algebra.subset_adjoin hmS)
      rcases hmS with hV | ⟨f, hf, rfl⟩
      · obtain ⟨v, -, rfl⟩ := Subalgebra.mem_map.mp hV
        exact ⟨hmR, 0, hemb v, fun h => by simp at h⟩
      · obtain ⟨e, he, g, hg, rfl⟩ := hf
        refine ⟨hmR, (e : ℤ) - a * d, ?_, fun hpos hunit => hG ⟨e, g, hg, he, hunit, hpos⟩⟩
        have hnum := mul_mem_degree F (hemb g) (pow_mem_degree F hz1 e)
        have hden := hinvdeg (mul_mem_degree F (hemb H) (pow_mem_degree F hz1 (a * d)))
        have hq := mul_mem_degree F hnum hden
        have hdeg : (0 + (e : ℤ) * 1) + -(0 + ((a * d : ℕ) : ℤ) * 1) = (e : ℤ) - a * d := by
          push_cast; ring
        rw [hdeg, ← div_eq_mul_inv] at hq
        exact hq
    | one => exact ⟨R.one_mem, 0, h1deg, fun h => by simp at h⟩
    | mul x y _ _ hx hy =>
      obtain ⟨hxR, δ₁, hx₁, hxu⟩ := hx
      obtain ⟨hyR, δ₂, hy₂, hyu⟩ := hy
      refine ⟨R.mul_mem hxR hyR, δ₁ + δ₂, mul_mem_degree F hx₁ hy₂, fun hpos hu => ?_⟩
      by_cases h₁ : 0 < s * δ₁
      · exact hxu h₁ (unitsec_isUnitIn_left_of_mul hxR hyR hu)
      · have h₂ : 0 < s * δ₂ := by rw [mul_add] at hpos; linarith
        rw [mul_comm] at hu
        exact hyu h₂ (unitsec_isUnitIn_left_of_mul hyR hxR hu)
  have hxspan : x ∈ Submodule.span k (Submonoid.closure S : Set L) := by
    rw [← Algebra.adjoin_eq_span]
    exact hx
  obtain ⟨N, c, mm, hsum⟩ := Submodule.mem_span_set'.mp hxspan
  have hk : ∀ i, (mm i : L) ∈ R ∧ ∃ δ : ℤ, (mm i : L) ∈ F.homogeneousPart δ ∧
      (0 < s * δ → ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (mm i : L)) :=
    fun i => key _ (mm i).2
  choose hmR δ hδ hδu using hk
  have hyR : ∀ i, c i • (mm i : L) ∈ R := fun i => R.smul_mem (hmR i) (c i)
  have hyδ : ∀ i, c i • (mm i : L) ∈ F.grading.pc (fun _ => δ i) := fun i => by
    have h := Submodule.smul_mem _ (c i) (hδ i)
    rwa [GradedExtension.homogeneousPart.eq_1] at h
  have hx0 : -x ∈ F.grading.pc (fun _ => m') := by
    have h := Submodule.neg_mem _ hxm
    rwa [GradedExtension.homogeneousPart.eq_1] at h
  have hfilt := homogeneous_component_sum_eq_zero F.grading Finset.univ (fun i => c i • (mm i : L))
    (fun i => fun _ => δ i) (fun i _ => hyδ i) (fun _ => m') hx0 (by simp [hsum])
  have hxeq := neg_add_eq_zero.mp hfilt
  rw [hxeq] at hxu
  obtain ⟨i, hi, hiu⟩ := unitsec_exists_isUnitIn_of_sum hRl _ _ (fun i _ => hyR i) hxu
  have hδi : δ i = m' := congrFun (Finset.mem_filter.mp hi).2 0
  rw [Algebra.smul_def, mul_comm] at hiu
  exact hδu i (by rw [hδi]; exact hs) (unitsec_isUnitIn_left_of_mul (hmR i) (R.algebraMap_mem _) hiu)

end

end Desingularization.WeakFactorization.BirationalCobordism
