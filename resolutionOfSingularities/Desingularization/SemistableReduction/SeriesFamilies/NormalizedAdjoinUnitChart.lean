import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.NormalizedAdjoinUnit
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma map_mem_adjoinParamUnit {i : K →ₐ[k] K'} {C : Subalgebra k K} {μ u : K'} {x : K} (hx : x ∈ C) : i x ∈ adjoinParamUnit i C μ u :=
  Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)

lemma exists_mul_mem_adjoinParamUnit {i : K →ₐ[k] K'} {C : Subalgebra k K}
    (hCfrac : ∀ x : K, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b) (μ u : K') {r : K'}
    (hr : r ∈ Algebra.adjoin k (Set.range i ∪ {μ})) : ∃ d ∈ C, d ≠ 0 ∧ i d * r ∈ adjoinParamUnit i C μ u := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨y, rfl⟩ | hx
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hCfrac y
      refine ⟨b, hb, hb0, ?_⟩
      have : b * (a / b) = a := by field_simp
      rw [← map_mul, this]; exact map_mem_adjoinParamUnit ha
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
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (map_mem_adjoinParamUnit hd₂) h₁) (Subalgebra.mul_mem _ (map_mem_adjoinParamUnit hd₁) h₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, hd₁, hd₁0, h₁⟩ := hx
    obtain ⟨d₂, hd₂, hd₂0, h₂⟩ := hy
    refine ⟨d₁ * d₂, C.mul_mem hd₁ hd₂, mul_ne_zero hd₁0 hd₂0, ?_⟩
    have : i (d₁ * d₂) * (x * y) = (i d₁ * x) * (i d₂ * y) := by rw [map_mul]; ring
    rw [this]
    exact Subalgebra.mul_mem _ h₁ h₂

lemma spansFractionField_adjoinParamUnit {i : K →ₐ[k] K'} {C : Subalgebra k K}
    (hCfrac : ∀ x : K, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b) {μ : K'}
    (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (u : K') : SpansFractionField (adjoinParamUnit i C μ u) := by
  intro x
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ {μ}) := by rw [hgen]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  obtain ⟨d₁, hd₁, hd₁0, h₁⟩ := exists_mul_mem_adjoinParamUnit hCfrac μ u hr
  obtain ⟨d₂, hd₂, hd₂0, h₂⟩ := exists_mul_mem_adjoinParamUnit hCfrac μ u hs
  by_cases hs0 : s = 0
  · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by rw [hs0, div_zero, zero_div]⟩
  · have hi1 : i d₁ ≠ 0 := (map_ne_zero i).mpr hd₁0
    have hi2 : i d₂ ≠ 0 := (map_ne_zero i).mpr hd₂0
    refine ⟨i d₂ * (i d₁ * r), Subalgebra.mul_mem _ (map_mem_adjoinParamUnit hd₂) h₁, i d₁ * (i d₂ * s),
      Subalgebra.mul_mem _ (map_mem_adjoinParamUnit hd₁) h₂, mul_ne_zero hi1 (mul_ne_zero hi2 hs0), ?_⟩
    field_simp

lemma mem_homogeneousComponent_of_hasMuWeight {i : K →ₐ[k] K'} {μ : K'} (G : Desingularization.LogRegularModels.TorusGrading k K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasMuWeight i μ (l 0) x}) {x : K'} (e : ℤ) (h : HasMuWeight i μ e x) :
    x ∈ G.pc (fun _ => e) := by
  rw [← SetLike.mem_coe, hGpc]; exact h

lemma isMuInvariant_of_gradingInv {i : K →ₐ[k] K'} {μ : K'} (G : Desingularization.LogRegularModels.TorusGrading k K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasMuWeight i μ (l 0) x}) {E : Subalgebra k K'} (hE : G.IsInvariant E) :
    IsMuInvariant i μ E := by
  intro f hf
  have h := hE hf
  refine Submodule.iSup_induction _ (motive := fun x => x ∈ Submodule.span k {g | g ∈ E ∧ IsMuHomogeneous i μ g})
    h ?_ (zero_mem _) (fun x y hx hy => add_mem hx hy)
  intro l x hx
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
  apply Submodule.subset_span
  refine ⟨h2, l 0, ?_⟩
  rw [← SetLike.mem_coe, hGpc l] at h1
  exact h1

lemma gradingInv_bot {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K' j) : G.IsInvariant (⊥ : Subalgebra k K') := by
  intro x hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
  · rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c G.one
  · exact (⊥ : Subalgebra k K').algebraMap_mem c

lemma isInvariant_adjoin_of_isHomogeneous (hGrad : GradingProperties k) {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K' j) {S : Set K'} (hS : ∀ f ∈ S, IsHomogeneous G f) :
    G.IsInvariant (Algebra.adjoin k S) := by
  have h := hGrad.adjoin (gradingInv_bot G) hS
  have he : Algebra.adjoin k (((⊥ : Subalgebra k K') : Set K') ∪ S) = Algebra.adjoin k S := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra k K') ≤ _) hx)
        Algebra.subset_adjoin)
    · exact Algebra.adjoin_mono Set.subset_union_right
  rwa [he] at h

lemma isChart_normalizedAdjoinUnit (hB : SubalgebraSpectrumProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hGrad : GradingProperties k) {i : K →ₐ[k] K'} {μ : K'}
    (ht : Transcendental i.fieldRange μ) (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    {M : ℕ} (hM : 0 < M) (G : Desingularization.LogRegularModels.TorusGrading k K' 1) (hGpc : ∀ l, (G.pc l : Set K') = {x | HasMuWeight i μ (l 0) x})
    {C : Subalgebra k K} (hC : Desingularization.LogRegularModels.IsAffineChart C) {c : K} (hc : c ≠ 0) (hcinv : c⁻¹ ∈ C) :
    Desingularization.LogRegularModels.IsAffineChart (normalizedAdjoinUnit i C (μ ^ M * i c)) ∧ G.IsInvariant (normalizedAdjoinUnit i C (μ ^ M * i c)) ∧ Desingularization.LogRegularModels.IsUnitIn (normalizedAdjoinUnit i C (μ ^ M * i c)) (μ ^ M * i c) := by
  have hμ : μ ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hu0 : μ ^ M * i c ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) ((map_ne_zero i).mpr hc)
  have hfg := adjoinParamUnit_fg (i := i) hC.1 μ (μ ^ M * i c)
  have hfr := spansFractionField_adjoinParamUnit (i := i) hC.2.1 hgen (μ ^ M * i c)
  have hinv : G.IsInvariant (adjoinParamUnit i C μ (μ ^ M * i c)) := by
    apply isInvariant_adjoin_of_isHomogeneous hGrad
    rintro x (⟨y, -, rfl⟩ | rfl | rfl | rfl)
    · exact ⟨_, mem_homogeneousComponent_of_hasMuWeight G hGpc 0 ⟨y, by rw [zpow_zero, mul_one]⟩⟩
    · exact ⟨_, mem_homogeneousComponent_of_hasMuWeight G hGpc 1 ⟨1, by rw [map_one, zpow_one, one_mul]⟩⟩
    · exact ⟨_, mem_homogeneousComponent_of_hasMuWeight G hGpc (M : ℤ) ⟨c, by rw [zpow_natCast, mul_comm]⟩⟩
    · exact ⟨_, G.inv _ _ (mem_homogeneousComponent_of_hasMuWeight G hGpc (M : ℤ) ⟨c, by rw [zpow_natCast, mul_comm]⟩)⟩
  rw [normalizedAdjoinUnit_eq_normalize_adjoinParamUnit hB hM hc hcinv]
  refine ⟨(hNF hfg hfr).1, hNI hinv hfg hfr, ?_, hu0, ?_⟩
  · exact le_normalize _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl))))
  · exact le_normalize _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))))
end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma comap_normalizedAdjoinUnit_eq_and_comap_mem_spec (hB : SubalgebraSpectrumProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hGrad : GradingProperties k) (hGL : MuInvariantChartDescends k)
    {i : K →ₐ[k] K'} {μ : K'}
    (ht : Transcendental i.fieldRange μ) (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    {M : ℕ} (hM : 0 < M) (G : Desingularization.LogRegularModels.TorusGrading k K' 1) (hGpc : ∀ l, (G.pc l : Set K') = {x | HasMuWeight i μ (l 0) x})
    {C : Subalgebra k K} (hC : Desingularization.LogRegularModels.IsAffineChart C) {c : K} (hc : c ≠ 0) (hcinv : c⁻¹ ∈ C) :
    (normalizedAdjoinUnit i C (μ ^ M * i c)).comap i = C ∧ ∀ P ∈ Desingularization.LogRegularModels.spec (normalizedAdjoinUnit i C (μ ^ M * i c)), P.comap i ∈ Desingularization.LogRegularModels.spec C := by
  obtain ⟨hch, hinv, hu⟩ := isChart_normalizedAdjoinUnit hB hNF hNI hGrad ht hgen hM G hGpc hC hc hcinv
  obtain ⟨-, -, h3, h4⟩ := hGL K K' i μ (normalizedAdjoinUnit i C (μ ^ M * i c)) M c ht hgen hM hch (isMuInvariant_of_gradingInv G hGpc hinv) hu
  have hcm : (normalizedAdjoinUnit i C (μ ^ M * i c)).comap i = C := by
    have := h4 C
    rw [normalize_eq_self_of_isNormal hB hC.2.2] at this
    exact this
  refine ⟨hcm, fun P hP => ?_⟩
  have := h3 P hP
  rwa [hcm] at this
end
end Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
