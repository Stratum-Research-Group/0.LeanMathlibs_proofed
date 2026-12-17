import Desingularization.SemistableReduction.LocalDominatingModels.WeightSubmodules
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.TorusWeightIsMonomial
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {π : Desingularization.LogRegularModels.IdealSheaf k K'} {R' : Subalgebra k K'} {M : Set K'}

theorem mem_monomials_of_mem_monomialsOfWeight (hπ : π R' ⊆ R') (hM : ∀ m ∈ M, m ∈ Desingularization.LogRegularModels.monomials π R') {n : ℤ} {m : K'} (hm : m ∈ monomialsOfWeight i μ M n) :
    m ∈ Desingularization.LogRegularModels.monomials π R' :=
  mem_monomials_of_mem_closure hπ hM m hm.1

theorem mem_nonUnits_of_mem_spanIn (hadd : Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.nonUnits R') = Desingularization.LogRegularModels.nonUnits R') {T : Set K'} {x : K'} (hT : ∀ t ∈ T, t ∈ Desingularization.LogRegularModels.nonUnits R')
    (hx : x ∈ Desingularization.LogRegularModels.spanIn R' T) : x ∈ Desingularization.LogRegularModels.nonUnits R' := by
  rw [← hadd]
  exact Submodule.span_mono hT hx

theorem mem_span_monomials_of_hasWeight (hμ : Transcendental i.fieldRange μ) (hπ : π R' ⊆ R') (hadd : Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.nonUnits R') = Desingularization.LogRegularModels.nonUnits R')
    (hM : ∀ m ∈ M, m ∈ Desingularization.LogRegularModels.monomials π R' ∧ ∃ g, ∃ n : ℤ, m = i g * μ ^ n)
    (hD : BirationalAlgebra.IsLocalizationOf (Algebra.adjoin k ((Set.range i ∩ (R' : Set K')) ∪ M)) R') (l : ℤ) {f : K'}
    (hfR : f ∈ R') (hf : HasWeight i μ l f) :
    f ∈ Submodule.span R' {x | x ∈ R' ∧ HasWeight i μ l x ∧ x ∈ Desingularization.LogRegularModels.monomials π R'} := by
  classical
  have hμ0 : μ ≠ 0 := by rintro rfl; exact hμ isAlgebraic_zero
  have hMm : ∀ m ∈ M, m ∈ Desingularization.LogRegularModels.monomials π R' := fun m hm => (hM m hm).1
  have hMw : ∀ m ∈ M, ∃ g, ∃ n : ℤ, m = i g * μ ^ n := fun m hm => (hM m hm).2
  have hTR : ∀ {n : ℤ} {m : K'}, m ∈ monomialsOfWeight i μ M n → m ∈ R' := fun hm => (mem_monomials_of_mem_monomialsOfWeight hπ hMm hm).1
  have hWR : ∀ {n : ℤ} {x : K'}, x ∈ weightSubmodule i μ R' M n → x ∈ R' := by
    intro n x hx
    have := mem_spanIn_weightMonomials_of_mem_weightSubmodule hx
    change x ∈ Submodule.span R' _ at this
    clear hx
    induction this using Submodule.span_induction with
    | mem y hy => exact hTR hy
    | zero => exact R'.zero_mem
    | add y z _ _ hy hz => exact R'.add_mem hy hz
    | smul a y _ hy => rw [Subalgebra.smul_def]; exact R'.mul_mem a.2 hy
  obtain ⟨a, ha, b, hb, hbu, hfab⟩ := hD.2 f hfR
  have hb0 : b ≠ 0 := hbu.2.1
  have hfb : f * b = a := by rw [hfab]; field_simp
  obtain ⟨fa, hfa, hsa⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (mem_iSup_weightSubmodule_of_mem_adjoin hμ0 hMw ha)
  obtain ⟨fb, hfbn, hsb⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (mem_iSup_weightSubmodule_of_mem_adjoin hμ0 hMw hb)
  obtain ⟨n, hnu⟩ : ∃ n, Desingularization.LogRegularModels.IsUnitIn R' (fb n) := by
    by_contra hne
    push Not at hne
    have : b ∈ Desingularization.LogRegularModels.nonUnits R' := by
      refine mem_nonUnits_of_mem_spanIn hadd (T := Set.range fb) (fun t ⟨n, hn⟩ => hn ▸ ⟨hWR (hfbn n), hne n⟩) ?_
      rw [← hsb, Finsupp.sum]
      exact Submodule.sum_mem _ (fun n _ => Submodule.subset_span ⟨n, rfl⟩)
    exact this.2 hbu
  have hcomp : f * fb n = fa (n + l) := by
    let S := fb.support.image (· + l) ∪ fa.support
    let e : ℤ → K' := fun t => f * fb (t - l) - fa t
    have he : ∀ t ∈ S, HasWeight i μ t (e t) := by
      intro t _
      have h1 := hasWeight_mul hμ0 hf (hasWeight_of_mem_weightSubmodule (hfbn (t - l)))
      rw [show l + (t - l) = t by ring] at h1
      exact hasWeight_sub h1 (hasWeight_of_mem_weightSubmodule (hfa t))
    have hsum : ∑ t ∈ S, e t = 0 := by
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ t ∈ S, fb (t - l) = b := by
        rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := fa.support))]
        · rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
          rw [← hsb, Finsupp.sum]
          exact Finset.sum_congr rfl (fun x _ => by simp)
        · intro t _ ht
          by_contra h
          exact ht (Finset.mem_image.2 ⟨t - l, Finsupp.mem_support_iff.2 h, by ring⟩)
      have h2 : ∑ t ∈ S, fa t = a := by
        rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := fb.support.image (· + l)))
          (fun t _ ht => Finsupp.notMem_support_iff.1 ht)]
        rw [← hsa, Finsupp.sum]
      rw [h1, h2, hfb, sub_self]
    have hmem : n + l ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨n, Finsupp.mem_support_iff.2 hnu.2.1, rfl⟩)
    have := hasWeight_eq_zero_of_sum_eq_zero hμ S e he hsum (n + l) hmem
    simp only [e, add_sub_cancel_right] at this
    exact sub_eq_zero.1 this
  obtain ⟨m, hmT, hmu⟩ : ∃ m ∈ monomialsOfWeight i μ M n, Desingularization.LogRegularModels.IsUnitIn R' m := by
    by_contra hne
    push Not at hne
    exact (mem_nonUnits_of_mem_spanIn hadd (fun x hx => ⟨hTR hx, hne x hx⟩) (mem_spanIn_weightMonomials_of_mem_weightSubmodule (hfbn n))).2 hnu
  have hspan : f * fb n ∈ Submodule.span R' (monomialsOfWeight i μ M (n + l)) := by
    rw [hcomp]; exact mem_spanIn_weightMonomials_of_mem_weightSubmodule (hfa (n + l))
  have hdiv' : ∀ y ∈ Submodule.span R' (monomialsOfWeight i μ M (n + l)),
      y * m⁻¹ ∈ Submodule.span R' {x | x ∈ R' ∧ HasWeight i μ l x ∧ x ∈ Desingularization.LogRegularModels.monomials π R'} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem t ht =>
      refine Submodule.subset_span ⟨R'.mul_mem (hTR ht) hmu.2.2, hasWeight_mul_inv hμ0 ht.2 hmT.2 hmu.2.1,
        mul_inv_mem_monomials (mem_monomials_of_mem_monomialsOfWeight hπ hMm ht) hmu⟩
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ hx
  have hdiv := hdiv' _ hspan
  have hfe : f = (m * (fb n)⁻¹) * (f * fb n * m⁻¹) := by
    have := hmu.2.1
    have := hnu.2.1
    field_simp
  rw [hfe]
  have : (m * (fb n)⁻¹) * (f * fb n * m⁻¹) =
      (⟨m * (fb n)⁻¹, R'.mul_mem (hTR hmT) hnu.2.2⟩ : R') • (f * fb n * m⁻¹) := by
    rw [Subalgebra.smul_def]; rfl
  rw [this]
  exact Submodule.smul_mem _ _ hdiv

theorem isMonomialIdeal_weightIdeal (hμ : Transcendental i.fieldRange μ) (hπ : π R' ⊆ R') (hadd : Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.nonUnits R') = Desingularization.LogRegularModels.nonUnits R')
    (hM : ∀ m ∈ M, m ∈ Desingularization.LogRegularModels.monomials π R' ∧ ∃ g, ∃ n : ℤ, m = i g * μ ^ n)
    (hD : BirationalAlgebra.IsLocalizationOf (Algebra.adjoin k ((Set.range i ∩ (R' : Set K')) ∪ M)) R') (l : ℕ) :
    Desingularization.LogRegularModels.IsMonomialIdeal π (weightIdeal i μ l) R' := by
  unfold Desingularization.LogRegularModels.IsMonomialIdeal weightIdeal
  apply Set.Subset.antisymm
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro f ⟨hfR, g, rfl⟩
    have hf : HasWeight i μ (l : ℤ) (i g * μ ^ l) := ⟨g, by rw [zpow_natCast]⟩
    refine Submodule.span_mono ?_ (mem_span_monomials_of_hasWeight hμ hπ hadd hM hD (l : ℤ) hfR hf)
    rintro x ⟨hxR, ⟨g', hg'⟩, hxm⟩
    refine ⟨Submodule.subset_span ⟨hxR, g', ?_⟩, hxm⟩
    rw [hg', zpow_natCast]
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    intro x hx
    exact hx.1

end Desingularization.SemistableReduction.Cubes.TorusWeightIsMonomial
