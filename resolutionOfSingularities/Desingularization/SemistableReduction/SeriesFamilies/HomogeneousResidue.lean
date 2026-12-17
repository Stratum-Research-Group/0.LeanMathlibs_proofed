import Desingularization.SemistableReduction.SeriesFamilies.HomogeneousDenominator
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.ExistsRestrictedFrame
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem residue_eq_zero_of_sum_eq_zero (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hT : HasTorusPresentations k) {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j} {O ξ : Subalgebra k K}
    {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hO : G.IsInvariant O) (hξ : ξ ∈ Desingularization.LogRegularModels.spec O) {p : LocalPresentation k K}
    (hp : IsTorusPresentation G p) (hkeep : PreservesCoeffs p.τ (Desingularization.LogRegularModels.nonUnits ξ)) (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → ξ)
    (hc : ∀ l, (c l : K) ∈ G.pc l) (hsum : ∑ l ∈ s, ρ (c l) = 0) : ∀ l ∈ s, ρ (c l) = 0 := by
  classical
  obtain ⟨hloc, hOξ, -⟩ := hB.spec_iff.1 hξ
  obtain ⟨h, hhO, ⟨m, hm⟩, hU, hs⟩ := exists_homogeneous_common_denominator hG hO hξ s c hc
  have hIO : {f | f ∈ O ∧ f ∈ Desingularization.LogRegularModels.nonUnits ξ} ⊆ (O : Set K) := fun f hf => hf.1
  have hIs := spanIn_inter_nonUnits_eq hB hOξ hloc
  have hKO : PreservesCoeffs p.τ (O : Set K) :=
    hT.keeps hp hO ⟨le_rfl, fun x hx => ⟨x, hx, 1, O.one_mem, isUnitIn_one O, by simp⟩⟩
  have hKI : PreservesCoeffs p.τ {f | f ∈ O ∧ f ∈ Desingularization.LogRegularModels.nonUnits ξ} := fun f hf d => ⟨hKO f hf.1 d, hkeep f hf.2 d⟩
  have hhom := hT.hom_of_keeps hp hO hIO hIs hKI
  let hh : ξ := ⟨h, hOξ hhO⟩
  have hne : ρ hh ≠ 0 := residue_ne_zero_of_isUnitIn hρ hU
  have hcl : ∀ l', h * (c (l' - m) : K) ∈ G.pc l' := by
    intro l'
    have := G.mul _ _ _ _ hm (hc (l' - m))
    have e : m + (l' - m) = l' := by abel
    rwa [e] at this
  have hY : ∑ l' ∈ s.map (addRightEmbedding m), h * (c (l' - m) : K) ∈
      Desingularization.LogRegularModels.spanIn O {f | f ∈ {f | f ∈ O ∧ f ∈ Desingularization.LogRegularModels.nonUnits ξ} ∧ IsHomogeneous G f} := by
    rw [← hhom, Finset.sum_map]
    simp only [addRightEmbedding_apply, add_sub_cancel_right]
    refine ⟨sum_mem fun l hl => hs l hl, ?_⟩
    have e : (↑(hh * ∑ l ∈ s, c l) : K) = ∑ l ∈ s, h * (c l : K) := by
      simp [hh, Finset.mul_sum]
    rw [← e]
    refine ⟨(hh * ∑ l ∈ s, c l).2, (hρ.2 _).1 ?_⟩
    rw [map_mul, map_sum, hsum, mul_zero]
  have hcomp := hG.comp (s.map (addRightEmbedding m)) (fun l' => h * (c (l' - m) : K)) hO
    (fun f (hf : f ∈ {f : K | f ∈ {x : K | x ∈ O ∧ x ∈ nonUnits ξ} ∧ IsHomogeneous G f}) => hf.2) hcl hY
  intro l hl
  have := hcomp (l + m) (Finset.mem_map_of_mem _ hl)
  rw [← hhom] at this
  simp only [add_sub_cancel_right] at this
  have e : (↑(hh * c l) : K) = h * (c l : K) := rfl
  have h0 : ρ (hh * c l) = 0 := (hρ.2 _).2 (by rw [e]; exact this.2.2)
  rw [map_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left hne

theorem iSupIndep_imageGradingPiece_of_sum_eq_zero {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}
    (hkey : ∀ (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → ξ), (∀ l, (c l : K) ∈ G.pc l) →
      ∑ l ∈ s, ρ (c l) = 0 → ∀ l ∈ s, ρ (c l) = 0) :
    iSupIndep (imageGradingPiece G ξ ρ) := by
  classical
  apply iSupIndep_of_dfinsupp_lsum_injective
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hc : ∀ l, ∃ f : ξ, (f : K) ∈ G.pc l ∧ ρ f = (v l : K') := fun l => mem_imageGradingPiece_iff.1 (v l).2
  choose c hc1 hc2 using hc
  have hsum : ∑ l ∈ v.support, ρ (c l) = 0 := by
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply] at hv
    simpa [DFinsupp.sum, hc2] using hv
  ext l
  by_cases hl : l ∈ v.support
  · have := hkey _ c hc1 hsum l hl
    rw [hc2] at this; simp [this]
  · simpa using hl

theorem residue_mem_iSup_homogeneous_inf_image (hG : GradingProperties k) {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j} {O ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}
    (hO : G.IsInvariant O) (hOξ : O ≤ ξ) (f : ξ) (hf : (f : K) ∈ O) :
    ρ f ∈ ⨆ l, imageGradingPiece G ξ ρ l ⊓ Subalgebra.toSubmodule (residueImage ρ O) := by
  obtain ⟨s, c, hc, he⟩ := hG.decomp hO hf
  have hf' : f = ∑ l ∈ s, (⟨c l, hOξ (hc l).2⟩ : ξ) := by apply Subtype.ext; simp [he]
  rw [hf', map_sum]
  refine Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem l ⟨mem_imageGradingPiece_iff.2 ⟨_, (hc l).1, rfl⟩, ?_⟩
  exact Subalgebra.mem_map.2 ⟨⟨c l, hOξ (hc l).2⟩, (hc l).2, rfl⟩

theorem exists_eq_div_homogeneous_residue (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) {j : ℕ} {G : Desingularization.LogRegularModels.TorusGrading k K j} {O ξ : Subalgebra k K}
    {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hO : G.IsInvariant O) (hξ : ξ ∈ Desingularization.LogRegularModels.spec O) (x : K') :
    ∃ a ∈ ⨆ l, imageGradingPiece G ξ ρ l, ∃ b ∈ ⨆ l, imageGradingPiece G ξ ρ l, b ≠ 0 ∧ x = a / b := by
  obtain ⟨-, hOξ, hfr⟩ := hB.spec_iff.1 hξ
  obtain ⟨g, rfl⟩ := hρ.1 x
  obtain ⟨a, ha, b, hb, hbu, he⟩ := hfr g g.2
  have mono : ∀ y, y ∈ ⨆ l, imageGradingPiece G ξ ρ l ⊓ Subalgebra.toSubmodule (residueImage ρ O) → y ∈ ⨆ l, imageGradingPiece G ξ ρ l :=
    fun y hy => SetLike.le_def.1 (iSup_mono fun l => (inf_le_left : imageGradingPiece G ξ ρ l ⊓ Subalgebra.toSubmodule (residueImage ρ O) ≤ imageGradingPiece G ξ ρ l)) hy
  have hb0 : ρ ⟨b, hOξ hb⟩ ≠ 0 := residue_ne_zero_of_isUnitIn hρ hbu
  refine ⟨ρ ⟨a, hOξ ha⟩, mono _ (residue_mem_iSup_homogeneous_inf_image hG hO hOξ _ ha), ρ ⟨b, hOξ hb⟩, mono _ (residue_mem_iSup_homogeneous_inf_image hG hO hOξ _ hb),
    hb0, ?_⟩
  rw [eq_div_iff hb0, ← map_mul]
  congr 1; apply Subtype.ext; simp [he, div_mul_cancel₀ _ hbu.2.1]

end Desingularization.SemistableReduction.BallFamilies.ExistsRestrictedFrame
