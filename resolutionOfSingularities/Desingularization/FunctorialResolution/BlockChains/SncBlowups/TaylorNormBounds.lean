import Desingularization.SemistableReduction.SncBlowups.TaylorNormBounds
import Desingularization.FunctorialResolution.BlockChains.Patching.BoundsSameQIdeals
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussPointPrincipalizationDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Submodule
universe u
variable {k : Type u} [Field k]

variable {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {w : A.Point} {R₀ : Subalgebra k A.K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.modelBoundsTaylorNorm_of_isPrincipalSubmodule (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (C : IsUniqueCenterInTube A.F w R₀) {I J R} (hI : A.IsStable I) (hJ : A.IsStable J) (h : IsNormalizedBlowupCenterChart A.F I w R)
    (g : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R) (p : IsPrincipalSubmodule R (span R (J R₀))) : ModelBoundsTaylorNorm A.F I J w :=
  C.modelBoundsTaylorNorm_of_isMonomialSubmodule_of_blockChain H hI.1 hJ.1 h g (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp hJ.1 h.2 (C.le_of_isCenterInBlowup h) p)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.modelBoundsTaylorNorm_trans (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (C : IsUniqueCenterInTube A.F w R₀) {I I' J} (hI : A.IsStable I) (hI' : A.IsStable I') (hJ : A.IsStable J)
    (s₁ : ModelBoundsTaylorNorm A.F I I' w) (s₂ : ModelBoundsTaylorNorm A.F I' J w) : ModelBoundsTaylorNorm A.F I J w := by
  obtain ⟨R', h', -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hI'.1
  obtain ⟨L, V, hL, -, -, sL⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H A.pp A.c hI' hJ
  obtain ⟨T, hT, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hL.1
  have g' := C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H hI'.1 h' s₂
  obtain ⟨I₁, V₁, hI₁, -, -, s₀⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H A.pp A.c hI hI'
  have sL' : ModelBoundsTaylorNorm A.F I L w := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.modelBoundsTaylorNorm_trans H A.pp s₀ C hI.1 hI'.1 hI₁.1 hL.1 s₁ h' (sL.isMonomialSubmodule_span_of_blockChain H A.pp C hI'.1 h' g' hT)
  obtain ⟨I₂, V₂, hI₂, -, -, s₃⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H A.pp A.c hI hL
  exact _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.modelBoundsTaylorNorm_trans H A.pp s₃ C hI.1 hL.1 hI₂.1 hJ.1 sL' hT
    (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp hJ.1 hT.2 (C.le_of_isCenterInBlowup hT) (sL.isPrincipalSubmodule_of_modelBoundsTaylorNorm_of_blockChain H C hI'.1 hJ.1 h' hT s₂))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.modelBoundsTaylorNorm_unitIdeal (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (C : IsUniqueCenterInTube A.F w R₀) {I J} (hI : A.IsStable I) (s : ModelBoundsTaylorNorm A.F I J w) : ModelBoundsTaylorNorm A.F I A.unitIdeal w := by
  obtain ⟨R, h, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hI.1
  refine C.modelBoundsTaylorNorm_of_isMonomialSubmodule_of_blockChain H hI.1 (isAdmissibleIdeal_top (F := A.F)) h (C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H hI.1 h s)
    (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp (isAdmissibleIdeal_top (F := A.F)) h.2 (C.le_of_isCenterInBlowup h) ⟨1, le_antisymm (span_le.2 fun x hx =>
      mem_span_singleton.2 ⟨⟨x, C.le_of_isCenterInBlowup h hx⟩, mul_one x⟩) (span_mono (Set.singleton_subset_iff.2 (one_mem R₀)))⟩)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus.exists_mem_monomials_idealNorm_eq (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (C : IsUniqueCenterInTube A.F w R₀) {I J R} (hI : A.IsStable I) (hJ : A.IsStable J)
    (h : IsNormalizedBlowupCenterChart A.F I w R) (s : ModelBoundsTaylorNorm A.F I J w) : ∃ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R, A.idealNorm J w = w.v m := by
  obtain ⟨I', V, hI', -, -, st⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_isMonomialBlowupStep H A.pp A.c hI hJ
  obtain ⟨S, h', -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.existsUnique_isCenterInBlowup H C.tube hI'.1
  have g := C.isLogRegular_of_modelBoundsTaylorNorm_of_blockChain H hI.1 h s
  obtain ⟨-, -, B, d, b, m, hm, -, -⟩ := st w R₀ C R S h g h'
  obtain ⟨⟨f, hf, ef⟩, p, -⟩ := C.exists_eq_idealNorm_and_pos_and_le_of_blockChain H hJ.1
  have sub : ((span R (J R₀) : Submodule R A.K) : Set A.K) ⊆ R :=
    mem_of_mem_span_of_subset fun x hx => C.le_of_isCenterInBlowup h (subset_of_isCoherentIdeal A.F.inv hJ.1.1 C.mem hx)
  have bnd := H.see _ _ A.F _ R _ B ⟨I, hI.1, rfl⟩ h.1 sub m w C.tube h.2 _ p.le ((C.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe_of_blockChain H hI.1 h J).1 s)
  have JB : J R₀ ⊆ B := fun x hx => by
    obtain ⟨c, τ, t0, -, e⟩ := m
    have e' : B = _ := e
    rw [e']; exact subset_span ⟨x, subset_span hx, 0, by simp [t0]⟩
  obtain ⟨T, hT, eT⟩ := hm
  have fT : f ∈ span R T := eT ▸ subset_span (JB hf)
  obtain ⟨T₀, hT₀, hf0⟩ := Submodule.mem_span_finite_of_mem_span fT
  rcases T₀.eq_empty_or_nonempty with e0 | ne
  · subst e0
    simp at hf0
    subst hf0
    rw [toFun_zero C.cen] at ef; exact absurd ef.symm p.ne'
  obtain ⟨x, hx, mx⟩ := T₀.exists_max_image w.v ne
  have sT : (T₀ : Set A.K) ⊆ R := fun y hy => (hT (hT₀ hy)).1
  have l1 := (toFun_le_of_mem_span h.2 sT (w.nonneg x) mx f hf0).2
  have l2 := (toFun_le_of_mem_span h.2 b p.le bnd x (eT ▸ subset_span (hT₀ hx) : x ∈ span R B)).2
  exact ⟨x, hT (hT₀ hx), le_antisymm (by rw [show A.idealNorm J w = w.v f from ef.symm]; exact l1) l2⟩
end Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus
