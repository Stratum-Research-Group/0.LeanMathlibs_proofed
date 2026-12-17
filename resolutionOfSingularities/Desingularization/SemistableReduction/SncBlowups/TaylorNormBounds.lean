import Desingularization.SemistableReduction.SncBlowups.GaussPointPrincipalizationDefs
import Desingularization.SemistableReduction.Patching.BoundsSameQIdeals
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Submodule
universe u
variable {k : Type u} [Field k]

theorem normalizedBlowup_top {K : Type u} [Field K] [Algebra k K] {j} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (nv : NormalizedBlowupIsVariety k) :
    Desingularization.LogRegularModels.normalizedBlowup F.X (fun R => (R : Set K)) = F.X := by
  refine Set.Subset.antisymm ?_ (fun R hR =>
    (nv K j F F.X _ F.var F.inv (isAdmissibleIdeal_top (F := F)).1 (isAdmissibleIdeal_top (F := F)).2.1).2.2.2.1 R hR (one_mem _))
  rintro S ⟨R, hR, f, hf, f0, A, rfl, ⟨p, hp, rfl⟩, d⟩
  have un : ∀ x ∈ R, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt _ p) x → Desingularization.LogRegularModels.IsUnitIn R x := fun x hx u => by
    by_contra h; exact (d.2 ⟨hx, h⟩).2 u
  have uf : Desingularization.LogRegularModels.IsUnitIn R f := un f hf ⟨d.1 hf, f0, le_localizationAt _ p (mem_normalization_iff.2 (isIntegral_algebraMap
    (R := Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' R))
    (x := ⟨f⁻¹, Algebra.subset_adjoin (Or.inr ⟨1, one_mem R, one_div f⟩)⟩)))⟩
  have a0 : Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' R) ≤ R := Algebra.adjoin_le (by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hx
    · show y / f ∈ R
      rw [div_eq_mul_inv]; exact mul_mem hy uf.2.2)
  have hn : ∀ x : K, IsIntegral R x → x ∈ R := by
    obtain ⟨A, a, -, ⟨q, hq, rfl⟩, -⟩ := F.inv R hR
    exact mem_localizationAt_of_isIntegral hq a.2.2
  have a1 : Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun g => g / f) '' R)) ≤ R := fun x hx => hn x
    (IsIntegral.map_of_comp_eq (Subalgebra.inclusion a0).toRingHom (RingHom.id K) (by ext; rfl) (mem_normalization_iff.1 hx))
  have : Desingularization.LogRegularModels.localizationAt _ p = R := le_antisymm (Algebra.adjoin_le (by
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact a1 hx
    · exact (un b (a1 b.2) (isUnitIn_localizationAt hb)).2.2)) d.1
  rw [this]; exact hR

theorem powIdeal_zero {K : Type u} [Field K] [Algebra k K] (I : Desingularization.LogRegularModels.IdealSheaf k K) : powIdeal I 0 = fun (R : Subalgebra k K) => (R : Set K) := by
  funext R; ext x
  simp only [powIdeal, pow_zero, SetLike.mem_coe, Submodule.mem_one]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

variable {A : LocalizedFrame k} {w : A.Point} {R₀ : Subalgebra k A.K}

theorem modelBoundsTaylorNorm_of_isPrincipalSubmodule (H : Hypotheses k) (C : IsUniqueCenterInTube A.F w R₀) {I J R} (hI : A.IsStable I) (hJ : A.IsStable J) (h : IsNormalizedBlowupCenterChart A.F I w R)
    (g : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R) (p : IsPrincipalSubmodule R (span R (J R₀))) : ModelBoundsTaylorNorm A.F I J w :=
  C.modelBoundsTaylorNorm_of_isMonomialSubmodule H hI.1 hJ.1 h g (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp hJ.1 h.2 (C.le_of_isCenterInBlowup h) p)

theorem modelBoundsTaylorNorm_trans (H : Hypotheses k) (C : IsUniqueCenterInTube A.F w R₀) {I I' J} (hI : A.IsStable I) (hI' : A.IsStable I') (hJ : A.IsStable J)
    (s₁ : ModelBoundsTaylorNorm A.F I I' w) (s₂ : ModelBoundsTaylorNorm A.F I' J w) : ModelBoundsTaylorNorm A.F I J w := by
  obtain ⟨R', h', -⟩ := existsUnique_isCenterInBlowup H C.tube hI'.1
  obtain ⟨L, V, hL, -, -, sL⟩ := exists_isMonomialBlowupStep H A.pp A.c hI' hJ
  obtain ⟨T, hT, -⟩ := existsUnique_isCenterInBlowup H C.tube hL.1
  have g' := C.isLogRegular_of_modelBoundsTaylorNorm H hI'.1 h' s₂
  obtain ⟨I₁, V₁, hI₁, -, -, s₀⟩ := exists_isMonomialBlowupStep H A.pp A.c hI hI'
  have sL' : ModelBoundsTaylorNorm A.F I L w := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.modelBoundsTaylorNorm_trans H A.pp s₀ C hI.1 hI'.1 hI₁.1 hL.1 s₁ h' (sL.isMonomialSubmodule_span H A.pp C hI'.1 h' g' hT)
  obtain ⟨I₂, V₂, hI₂, -, -, s₃⟩ := exists_isMonomialBlowupStep H A.pp A.c hI hL
  exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.modelBoundsTaylorNorm_trans H A.pp s₃ C hI.1 hL.1 hI₂.1 hJ.1 sL' hT
    (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp hJ.1 hT.2 (C.le_of_isCenterInBlowup hT) (sL.isPrincipalSubmodule_of_modelBoundsTaylorNorm H C hI'.1 hJ.1 h' hT s₂))

theorem modelBoundsTaylorNorm_unitIdeal (H : Hypotheses k) (C : IsUniqueCenterInTube A.F w R₀) {I J} (hI : A.IsStable I) (s : ModelBoundsTaylorNorm A.F I J w) : ModelBoundsTaylorNorm A.F I A.unitIdeal w := by
  obtain ⟨R, h, -⟩ := existsUnique_isCenterInBlowup H C.tube hI.1
  refine C.modelBoundsTaylorNorm_of_isMonomialSubmodule H hI.1 (isAdmissibleIdeal_top (F := A.F)) h (C.isLogRegular_of_modelBoundsTaylorNorm H hI.1 h s)
    (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp (isAdmissibleIdeal_top (F := A.F)) h.2 (C.le_of_isCenterInBlowup h) ⟨1, le_antisymm (span_le.2 fun x hx =>
      mem_span_singleton.2 ⟨⟨x, C.le_of_isCenterInBlowup h hx⟩, mul_one x⟩) (span_mono (Set.singleton_subset_iff.2 (one_mem R₀)))⟩)

theorem exists_mem_monomials_idealNorm_eq (H : Hypotheses k) (C : IsUniqueCenterInTube A.F w R₀) {I J R} (hI : A.IsStable I) (hJ : A.IsStable J)
    (h : IsNormalizedBlowupCenterChart A.F I w R) (s : ModelBoundsTaylorNorm A.F I J w) : ∃ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R, A.idealNorm J w = w.v m := by
  obtain ⟨I', V, hI', -, -, st⟩ := exists_isMonomialBlowupStep H A.pp A.c hI hJ
  obtain ⟨S, h', -⟩ := existsUnique_isCenterInBlowup H C.tube hI'.1
  have g := C.isLogRegular_of_modelBoundsTaylorNorm H hI.1 h s
  obtain ⟨-, -, B, d, b, m, hm, -, -⟩ := st w R₀ C R S h g h'
  obtain ⟨⟨f, hf, ef⟩, p, -⟩ := C.exists_eq_idealNorm_and_pos_and_le H hJ.1
  have sub : ((span R (J R₀) : Submodule R A.K) : Set A.K) ⊆ R :=
    mem_of_mem_span_of_subset fun x hx => C.le_of_isCenterInBlowup h (subset_of_isCoherentIdeal A.F.inv hJ.1.1 C.mem hx)
  have bnd := H.see _ _ A.F _ R _ B ⟨I, hI.1, rfl⟩ h.1 sub m w C.tube h.2 _ p.le ((C.modelBoundsTaylorNorm_iff_gaussNormTaylorCoeffLe H hI.1 h J).1 s)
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
