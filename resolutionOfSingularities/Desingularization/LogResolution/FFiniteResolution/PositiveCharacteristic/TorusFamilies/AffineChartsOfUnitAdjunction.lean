import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalizedUnitAdjunction
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma apply_mem_adjoinElemAndUnit {i : K →ₐ[k] K'} {C : Subalgebra k K} {μ u : K'} {x : K} (hx : x ∈ C) : i x ∈ adjoinElemAndUnit i C μ u :=
  Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)

lemma exists_mul_mem_adjoinElemAndUnit {i : K →ₐ[k] K'} {C : Subalgebra k K}
    (hCfrac : ∀ x : K, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b) (μ u : K') {r : K'}
    (hr : r ∈ Algebra.adjoin k (Set.range i ∪ {μ})) : ∃ d ∈ C, d ≠ 0 ∧ i d * r ∈ adjoinElemAndUnit i C μ u := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨y, rfl⟩ | hx
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hCfrac y
      refine ⟨b, hb, hb0, ?_⟩
      have : b * (a / b) = a := by field_simp
      rw [← map_mul, this]; exact apply_mem_adjoinElemAndUnit ha
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨1, C.one_mem, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))⟩
  | algebraMap r =>
    exact ⟨1, C.one_mem, one_ne_zero, by rw [map_one, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hd₁0, h₁⟩ := hx
    obtain ⟨d₂, hd₂, hd₂0, h₂⟩ := hy
    refine ⟨d₁ * d₂, C.mul_mem hd₁ hd₂, mul_ne_zero hd₁0 hd₂0, ?_⟩
    have : i (d₁ * d₂) * (x + y) = i d₂ * (i d₁ * x) + i d₁ * (i d₂ * y) := by rw [map_mul]; ring
    rw [this]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (apply_mem_adjoinElemAndUnit hd₂) h₁) (Subalgebra.mul_mem _ (apply_mem_adjoinElemAndUnit hd₁) h₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hd₁0, h₁⟩ := hx
    obtain ⟨d₂, hd₂, hd₂0, h₂⟩ := hy
    refine ⟨d₁ * d₂, C.mul_mem hd₁ hd₂, mul_ne_zero hd₁0 hd₂0, ?_⟩
    have : i (d₁ * d₂) * (x * y) = (i d₁ * x) * (i d₂ * y) := by rw [map_mul]; ring
    rw [this]
    exact Subalgebra.mul_mem _ h₁ h₂

lemma isFractionSubalgebra_adjoinElemAndUnit {i : K →ₐ[k] K'} {C : Subalgebra k K}
    (hCfrac : ∀ x : K, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b) {μ : K'}
    (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (u : K') : IsFractionSubalgebra (adjoinElemAndUnit i C μ u) := by
  intro x
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ {μ}) := by rw [hgen]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  obtain ⟨d₁, hd₁, hd₁0, h₁⟩ := exists_mul_mem_adjoinElemAndUnit hCfrac μ u hr
  obtain ⟨d₂, hd₂, hd₂0, h₂⟩ := exists_mul_mem_adjoinElemAndUnit hCfrac μ u hs
  by_cases hs0 : s = 0
  · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by rw [hs0, div_zero, zero_div]⟩
  · have hi1 : i d₁ ≠ 0 := (map_ne_zero i).mpr hd₁0
    have hi2 : i d₂ ≠ 0 := (map_ne_zero i).mpr hd₂0
    refine ⟨i d₂ * (i d₁ * r), Subalgebra.mul_mem _ (apply_mem_adjoinElemAndUnit hd₂) h₁, i d₁ * (i d₂ * s),
      Subalgebra.mul_mem _ (apply_mem_adjoinElemAndUnit hd₁) h₂, mul_ne_zero hi1 (mul_ne_zero hi2 hs0), ?_⟩
    field_simp

lemma mem_component_of_hasWeight {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading k K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {x : K'} (e : ℤ) (h : HasWeight i μ e x) :
    x ∈ G.pc (fun _ => e) := by
  rw [← SetLike.mem_coe, hGpc]; exact h

lemma isWeightInvariant_of_isGradedSubalgebra {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading k K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {E : Subalgebra k K'} (hE : G.IsGradedSubalgebra E) :
    IsWeightInvariant i μ E := by
  intro f hf
  have h := hE hf
  refine Submodule.iSup_induction _ (motive := fun x => x ∈ Submodule.span k {g | g ∈ E ∧ IsWeightHomogeneous i μ g})
    h ?_ (zero_mem _) (fun x y hx hy => add_mem hx hy)
  intro l x hx
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
  apply Submodule.subset_span
  refine ⟨h2, l 0, ?_⟩
  rw [← SetLike.mem_coe, hGpc l] at h1
  exact h1

lemma isGradedSubalgebra_bot {j : ℕ} (G : TorusGrading k K' j) : G.IsGradedSubalgebra (⊥ : Subalgebra k K') := by
  intro x hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
  · rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c G.one
  · exact (⊥ : Subalgebra k K').algebraMap_mem c

lemma isInvariant_adjoin_of_forall_homogeneous (hGrad : GradedSubalgebraProperties k) {j : ℕ} (G : TorusGrading k K' j) {S : Set K'} (hS : ∀ f ∈ S, IsHomogeneous G f) :
    G.IsGradedSubalgebra (Algebra.adjoin k S) := by
  have h := hGrad.adjoin (isGradedSubalgebra_bot G) hS
  have he : Algebra.adjoin k (((⊥ : Subalgebra k K') : Set K') ∪ S) = Algebra.adjoin k S := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra k K') ≤ _) hx)
        Algebra.subset_adjoin)
    · exact Algebra.adjoin_mono Set.subset_union_right
  rwa [he] at h

lemma isAffineChart_normalizedAdjoinUnit (hB : SubalgebraSpecProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hGrad : GradedSubalgebraProperties k) {i : K →ₐ[k] K'} {μ : K'}
    (ht : Transcendental i.fieldRange μ) (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    {M : ℕ} (hM : 0 < M) (G : TorusGrading k K' 1) (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x})
    {C : Subalgebra k K} (hC : GlobalPresentations.IsAffineChart C) {c : K} (hc : c ≠ 0) (hcinv : c⁻¹ ∈ C) :
    GlobalPresentations.IsAffineChart (normalizedAdjoinUnit i C (μ ^ M * i c)) ∧ G.IsGradedSubalgebra (normalizedAdjoinUnit i C (μ ^ M * i c)) ∧ IsUnitIn (normalizedAdjoinUnit i C (μ ^ M * i c)) (μ ^ M * i c) := by
  have hμ : μ ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hu0 : μ ^ M * i c ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) ((map_ne_zero i).mpr hc)
  have hfg := adjoinElemAndUnit_fg (i := i) hC.1 μ (μ ^ M * i c)
  have hfr := isFractionSubalgebra_adjoinElemAndUnit (i := i) hC.2.1 hgen (μ ^ M * i c)
  have hinv : G.IsGradedSubalgebra (adjoinElemAndUnit i C μ (μ ^ M * i c)) := by
    apply isInvariant_adjoin_of_forall_homogeneous hGrad
    rintro x (⟨y, -, rfl⟩ | rfl | rfl | rfl)
    · exact ⟨_, mem_component_of_hasWeight G hGpc 0 ⟨y, by rw [zpow_zero, mul_one]⟩⟩
    · exact ⟨_, mem_component_of_hasWeight G hGpc 1 ⟨1, by rw [map_one, zpow_one, one_mul]⟩⟩
    · exact ⟨_, mem_component_of_hasWeight G hGpc (M : ℤ) ⟨c, by rw [zpow_natCast, mul_comm]⟩⟩
    · exact ⟨_, G.inv _ _ (mem_component_of_hasWeight G hGpc (M : ℤ) ⟨c, by rw [zpow_natCast, mul_comm]⟩)⟩
  rw [normalizedAdjoinUnit_eq_normalization hB hM hc hcinv]
  refine ⟨(hNF hfg hfr).1, hNI hinv hfg hfr, ?_, hu0, ?_⟩
  · exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl))))
  · exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))))
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma comap_normalizedAdjoinUnit_eq_and_mem_spec (hB : SubalgebraSpecProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hGrad : GradedSubalgebraProperties k) (hGL : InvariantChartDescends k)
    {i : K →ₐ[k] K'} {μ : K'}
    (ht : Transcendental i.fieldRange μ) (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    {M : ℕ} (hM : 0 < M) (G : TorusGrading k K' 1) (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x})
    {C : Subalgebra k K} (hC : GlobalPresentations.IsAffineChart C) {c : K} (hc : c ≠ 0) (hcinv : c⁻¹ ∈ C) :
    (normalizedAdjoinUnit i C (μ ^ M * i c)).comap i = C ∧ ∀ P ∈ spec (normalizedAdjoinUnit i C (μ ^ M * i c)), P.comap i ∈ spec C := by
  obtain ⟨hch, hinv, hu⟩ := isAffineChart_normalizedAdjoinUnit hB hNF hNI hGrad ht hgen hM G hGpc hC hc hcinv
  obtain ⟨-, -, h3, h4⟩ := hGL K K' i μ (normalizedAdjoinUnit i C (μ ^ M * i c)) M c ht hgen hM hch (isWeightInvariant_of_isGradedSubalgebra G hGpc hinv) hu
  have hcm : (normalizedAdjoinUnit i C (μ ^ M * i c)).comap i = C := by
    have := h4 C
    rw [normalization_eq_self hB hC.2.2] at this
    exact this
  refine ⟨hcm, fun P hP => ?_⟩
  have := h3 P hP
  rwa [hcm] at this
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
