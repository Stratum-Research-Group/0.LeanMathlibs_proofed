import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousCommonDenominator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem residue_eq_zero_of_sum_eq_zero (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hT : TorusPresentationProperties vk) {j : ℕ} {G : TorusGrading vk K j} {O ξ : Subalgebra vk.integer K}
    {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) (hO : G.IsHomogeneousSubalgebra O) (hξ : ξ ∈ spec O) {p : LocalPresentation vk K}
    (hp : IsTorusPresentation G p) (hkeep : MapsCoeffsInto p.τ (nonunitsIn ξ)) (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → ξ)
    (hc : ∀ l, (c l : K) ∈ G.pc l) (hsum : ∑ l ∈ s, ρ (c l) = 0) : ∀ l ∈ s, ρ (c l) = 0 := by
  classical
  obtain ⟨hloc, hOξ, -⟩ := hB.spec_iff.1 hξ
  obtain ⟨h, hhO, ⟨m, hm⟩, hU, hs⟩ := exists_homogeneous_common_denominator hG hO hξ s c hc
  have hIO : {f | f ∈ O ∧ f ∈ nonunitsIn ξ} ⊆ (O : Set K) := fun f hf => hf.1
  have hIs := span_inter_nonunitsIn_eq hB hOξ hloc
  have hKO : MapsCoeffsInto p.τ (O : Set K) :=
    hT.keeps hp hO ⟨le_rfl, fun x hx => ⟨x, hx, 1, O.one_mem, isUnitIn_one O, by simp⟩⟩
  have hKI : MapsCoeffsInto p.τ {f | f ∈ O ∧ f ∈ nonunitsIn ξ} := fun f hf d => ⟨hKO f hf.1 d, hkeep f hf.2 d⟩
  have hhom := hT.hom_of_keeps hp hO hIO hIs hKI
  let hh : ξ := ⟨h, hOξ hhO⟩
  have hne : ρ hh ≠ 0 := ne_zero_of_isUnitIn hρ hU
  have hcl : ∀ l', h * (c (l' - m) : K) ∈ G.pc l' := by
    intro l'
    have := G.mul _ _ _ _ hm (hc (l' - m))
    have e : m + (l' - m) = l' := by abel
    rwa [e] at this
  have hY : ∑ l' ∈ s.map (addRightEmbedding m), h * (c (l' - m) : K) ∈
      span O {f | f ∈ {f | f ∈ O ∧ f ∈ nonunitsIn ξ} ∧ IsHomogeneous G f} := by
    rw [← hhom, Finset.sum_map]
    simp only [addRightEmbedding_apply, add_sub_cancel_right]
    refine ⟨sum_mem fun l hl => hs l hl, ?_⟩
    have e : (↑(hh * ∑ l ∈ s, c l) : K) = ∑ l ∈ s, h * (c l : K) := by
      simp [hh, Finset.mul_sum]
    rw [← e]
    refine ⟨(hh * ∑ l ∈ s, c l).2, (hρ.2 _).1 ?_⟩
    rw [map_mul, map_sum, hsum, mul_zero]
  have hcomp := hG.comp (s.map (addRightEmbedding m)) (fun l' => h * (c (l' - m) : K)) hO
    (by intro f hf; exact hf.2) hcl hY
  intro l hl
  have := hcomp (l + m) (Finset.mem_map_of_mem _ hl)
  rw [← hhom] at this
  simp only [add_sub_cancel_right] at this
  have e : (↑(hh * c l) : K) = h * (c l : K) := rfl
  have h0 : ρ (hh * c l) = 0 := (hρ.2 _).2 (by rw [e]; exact this.2.2)
  rw [map_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left hne

theorem iSupIndep_imageGradingPiece_of_sum_eq_zero {j : ℕ} {G : TorusGrading vk K j} {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ)
    (hkey : ∀ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → ξ), (∀ l, (c l : K) ∈ G.pc l) →
      ∑ l ∈ s, ρ (c l) = 0 → ∀ l ∈ s, ρ (c l) = 0) :
    iSupIndep (imageGradingPiece G ξ ρ) := by
  classical
  apply iSupIndep_of_dfinsupp_lsum_injective
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hc : ∀ l, ∃ f : ξ, (f : K) ∈ G.pc l ∧ ρ f = (v l : K') := fun l => (mem_imageGradingPiece_iff hρ).1 (v l).2
  choose c hc1 hc2 using hc
  have hsum : ∑ l ∈ v.support, ρ (c l) = 0 := by
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply] at hv
    simpa [DFinsupp.sum, hc2] using hv
  ext l
  by_cases hl : l ∈ v.support
  · have := hkey _ c hc1 hsum l hl
    rw [hc2] at this; simp [this]
  · simpa using hl

theorem apply_mem_iSup_imagePiece_inf_residueImage (hG : GradedSubalgebraProperties vk) {j : ℕ} {G : TorusGrading vk K j} {O ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}
    (hO : G.IsHomogeneousSubalgebra O) (hOξ : O ≤ ξ) (f : ξ) (hf : (f : K) ∈ O) :
    ρ f ∈ ⨆ l, (imageGradingPiece G ξ ρ l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule (residueImage ρ O) := by
  obtain ⟨s, c, hc, he⟩ := hG.decomp hO hf
  have hf' : f = ∑ l ∈ s, (⟨c l, hOξ (hc l).2⟩ : ξ) := by apply Subtype.ext; simp [he]
  rw [hf', map_sum]
  refine Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem l ⟨Submodule.subset_span ⟨_, (hc l).1, rfl⟩, ?_⟩
  exact Subalgebra.mem_map.2 ⟨⟨c l, hOξ (hc l).2⟩, (hc l).2, rfl⟩

theorem exists_eq_div_mem_iSup_imagePiece_of_isResidueMap (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) {j : ℕ} {G : TorusGrading vk K j} {O ξ : Subalgebra vk.integer K}
    {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) (hO : G.IsHomogeneousSubalgebra O) (hξ : ξ ∈ spec O) (x : K') :
    ∃ a ∈ ⨆ l, imageGradingPiece G ξ ρ l, ∃ b ∈ ⨆ l, imageGradingPiece G ξ ρ l, b ≠ 0 ∧ x = a / b := by
  obtain ⟨-, hOξ, hfr⟩ := hB.spec_iff.1 hξ
  obtain ⟨g, rfl⟩ := hρ.1 x
  obtain ⟨a, ha, b, hb, hbu, he⟩ := hfr g g.2
  have mono : ∀ y, y ∈ ⨆ l, (imageGradingPiece G ξ ρ l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule (residueImage ρ O) → y ∈ ⨆ l, imageGradingPiece G ξ ρ l := by
    intro y hy
    have hle : (⨆ l, (imageGradingPiece G ξ ρ l).restrictScalars vk.integer ⊓ Subalgebra.toSubmodule (residueImage ρ O)) ≤
        (⨆ l, imageGradingPiece G ξ ρ l).restrictScalars vk.integer :=
      iSup_le fun l z hz => Submodule.mem_iSup_of_mem (p := imageGradingPiece G ξ ρ) l hz.1
    exact hle hy
  have hb0 : ρ ⟨b, hOξ hb⟩ ≠ 0 := ne_zero_of_isUnitIn hρ hbu
  refine ⟨ρ ⟨a, hOξ ha⟩, mono _ (apply_mem_iSup_imagePiece_inf_residueImage hG hO hOξ _ ha), ρ ⟨b, hOξ hb⟩, mono _ (apply_mem_iSup_imagePiece_inf_residueImage hG hO hOξ _ hb),
    hb0, ?_⟩
  rw [eq_div_iff hb0, ← map_mul]
  congr 1; apply Subtype.ext; simp [he, div_mul_cancel₀ _ hbu.2.1]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame
