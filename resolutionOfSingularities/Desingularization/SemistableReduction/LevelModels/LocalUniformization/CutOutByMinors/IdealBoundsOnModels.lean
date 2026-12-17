import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.SeeEquivalence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem normalizedBlowup_one {K : Type u} [Field K] [Algebra k K] {j} (F : EquivariantVarietyWithBoundary vk K j) (nv : BlowupOfVarietyIsVariety vk) :
    normalizedBlowup F.X (fun R => (R : Set K)) = F.X := by
  refine Set.Subset.antisymm ?_ (fun R hR =>
    (nv K j F F.X _ F.var F.inv (isAdmissibleIdeal_top (F := F)).1 (isAdmissibleIdeal_top (F := F)).2.1).2.2.2.1 R hR (one_mem _))
  rintro S ⟨R, hR, f, hf, f0, A, rfl, ⟨p, hp, rfl⟩, d⟩
  have un : ∀ x ∈ R, IsUnitIn (localizationAt _ p) x → IsUnitIn R x := fun x hx u => by
    by_contra h; exact (d.2 ⟨hx, h⟩).2 u
  have uf : IsUnitIn R f := un f hf ⟨d.1 hf, f0, le_localizationAt _ p (mem_normalization_iff.2 (isIntegral_algebraMap
    (R := Algebra.adjoin vk.integer ((R : Set K) ∪ (fun g => g / f) '' R))
    (x := ⟨f⁻¹, Algebra.subset_adjoin (Or.inr ⟨1, one_mem R, one_div f⟩)⟩)))⟩
  have a0 : Algebra.adjoin vk.integer ((R : Set K) ∪ (fun g => g / f) '' R) ≤ R := Algebra.adjoin_le (by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hx
    · show y / f ∈ R
      rw [div_eq_mul_inv]; exact mul_mem hy uf.2.2)
  have hn : ∀ x : K, IsIntegral R x → x ∈ R := by
    obtain ⟨A, a, -, ⟨q, hq, rfl⟩, -⟩ := F.inv R hR
    exact mem_localizationAt_of_isIntegral hq a.2.2
  have a1 : GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R : Set K) ∪ (fun g => g / f) '' R)) ≤ R := fun x hx => hn x
    (IsIntegral.map_of_comp_eq (Subalgebra.inclusion a0).toRingHom (RingHom.id K) (by ext; rfl) (mem_normalization_iff.1 hx))
  have : localizationAt _ p = R := le_antisymm (Algebra.adjoin_le (by
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact a1 hx
    · exact (un b (a1 b.2) (isUnitIn_localizationAt hb)).2.2)) d.1
  rw [this]; exact hR

theorem idealPow_zero {K : Type u} [Field K] [Algebra k K] (I : IdealSheaf vk K) : idealPow I 0 = fun (R : Subalgebra vk.integer K) => (R : Set K) := by
  funext R; ext x
  simp only [idealPow, pow_zero, SetLike.mem_coe, Submodule.mem_one]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

variable {A : LocalizedFrame vk} {w : A.Point} {R₀ : Subalgebra vk.integer A.K}

theorem modelBoundsIdealAt_of_isPrincipalSubmodule (H : StandingHypotheses vk) (C : HasUniqueCenterIn A.F w R₀) {I J R} (hI : A.IsStableIdeal I) (hJ : A.IsStableIdeal J) (h : IsCenterInBlowup A.F I w R)
    (g : HasLogCoordinates A.boundaryIdeal R) (p : IsPrincipalSubmodule R (Submodule.span R (J R₀))) : ModelBoundsIdealAt A.F I J w :=
  C.modelBoundsIdealAt_of_isMonomialSubmodule H hI.1 hJ.1 h g (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp hJ.1 h.2 (C.le_of_center h) p)

theorem modelBoundsIdealAt_trans (H : StandingHypotheses vk) (C : HasUniqueCenterIn A.F w R₀) {I I' J} (hI : A.IsStableIdeal I) (hI' : A.IsStableIdeal I') (hJ : A.IsStableIdeal J)
    (s₁ : ModelBoundsIdealAt A.F I I' w) (s₂ : ModelBoundsIdealAt A.F I' J w) : ModelBoundsIdealAt A.F I J w := by
  obtain ⟨R', h', -⟩ := existsUnique_isCenterInBlowup H C.tube hI'.1
  obtain ⟨L, V, hL, -, -, sL⟩ := exists_isMonomialBlowupStep H A.pp A.c hI' hJ
  obtain ⟨T, hT, -⟩ := existsUnique_isCenterInBlowup H C.tube hL.1
  have g' := C.good_pullback H hI'.1 h' s₂
  obtain ⟨I₁, V₁, hI₁, -, -, s₀⟩ := exists_isMonomialBlowupStep H A.pp A.c hI hI'
  have sL' : ModelBoundsIdealAt A.F I L w := modelBoundsIdealAt_trans_of_isMonomialSubmodule H A.pp s₀ C hI.1 hI'.1 hI₁.1 hL.1 s₁ h' (sL.isMonomialSubmodule_of_isCenterInBlowup H A.pp C hI'.1 h' g' hT)
  obtain ⟨I₂, V₂, hI₂, -, -, s₃⟩ := exists_isMonomialBlowupStep H A.pp A.c hI hL
  exact modelBoundsIdealAt_trans_of_isMonomialSubmodule H A.pp s₃ C hI.1 hL.1 hI₂.1 hJ.1 sL' hT
    (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp hJ.1 hT.2 (C.le_of_center hT) (sL.isPrincipalSubmodule_of_modelBoundsIdealAt H C hI'.1 hJ.1 h' hT s₂))

theorem modelBoundsIdealAt_unitIdeal (H : StandingHypotheses vk) (C : HasUniqueCenterIn A.F w R₀) {I J} (hI : A.IsStableIdeal I) (s : ModelBoundsIdealAt A.F I J w) : ModelBoundsIdealAt A.F I A.unitIdeal w := by
  obtain ⟨R, h, -⟩ := existsUnique_isCenterInBlowup H C.tube hI.1
  refine C.modelBoundsIdealAt_of_isMonomialSubmodule H hI.1 (isAdmissibleIdeal_top (F := A.F)) h (C.good_pullback H hI.1 h s)
    (C.isMonomialSubmodule_of_isPrincipalSubmodule A.pp (isAdmissibleIdeal_top (F := A.F)) h.2 (C.le_of_center h) ⟨1, le_antisymm (span_le.2 fun x hx =>
      mem_span_singleton.2 ⟨⟨x, C.le_of_center h hx⟩, mul_one x⟩) (span_mono (Set.singleton_subset_iff.2 (one_mem R₀)))⟩)

theorem exists_mem_monomials_idealNorm_eq (H : StandingHypotheses vk) (C : HasUniqueCenterIn A.F w R₀) {I J R} (hI : A.IsStableIdeal I) (hJ : A.IsStableIdeal J)
    (h : IsCenterInBlowup A.F I w R) (s : ModelBoundsIdealAt A.F I J w) : ∃ m ∈ monomials A.boundaryIdeal R, A.idealNorm J w = w.v m := by
  obtain ⟨I', V, hI', -, -, st⟩ := exists_isMonomialBlowupStep H A.pp A.c hI hJ
  obtain ⟨S, h', -⟩ := existsUnique_isCenterInBlowup H C.tube hI'.1
  have g := C.good_pullback H hI.1 h s
  obtain ⟨-, -, B, d, b, m, hm, -, -⟩ := st w R₀ C R S h g h'
  obtain ⟨⟨f, hf, ef⟩, p, -⟩ := C.exists_toFun_eq_idealNorm_and_le H hJ.1
  have sub : ((Submodule.span R (J R₀) : Submodule R A.K) : Set A.K) ⊆ R :=
    mem_of_mem_span_of_subset fun x hx => C.le_of_center h (apply_subset_of_isCoherentIdealSheaf A.F.inv hJ.1.1 C.mem hx)
  have bnd := H.see _ _ A.F _ R _ B ⟨I, hI.1, rfl⟩ h.1 sub m w C.tube h.2 _ p.le ((C.modelBoundsIdealAt_iff_taylorBoundedBy H hI.1 h J).1 s)
  have JB : J R₀ ⊆ B := fun x hx => by
    obtain ⟨c, τ, t0, -, e⟩ := m
    have e' : B = _ := e
    rw [e']; exact subset_span ⟨x, subset_span hx, 0, by simp [t0]⟩
  obtain ⟨T, hT, eT⟩ := hm
  have fT : f ∈ Submodule.span R T := eT ▸ subset_span (JB hf)
  obtain ⟨T₀, hT₀, hf0⟩ := Submodule.mem_span_finite_of_mem_span fT
  rcases T₀.eq_empty_or_nonempty with e0 | ne
  · subst e0
    simp at hf0
    subst hf0
    rw [toFun_zero C.cen] at ef; exact absurd ef.symm p.ne'
  obtain ⟨x, hx, mx⟩ := T₀.exists_max_image w.v ne
  have sT : (T₀ : Set A.K) ⊆ R := fun y hy => (hT (hT₀ hy)).1
  have l1 := (toFun_le_of_mem_span h.2 sT (w.nonneg x) mx f hf0).2
  have l2 := (toFun_le_of_mem_span h.2 b p.le bnd x (eT ▸ subset_span (hT₀ hx) : x ∈ Submodule.span R B)).2
  exact ⟨x, hT (hT₀ hx), le_antisymm (by rw [show A.idealNorm J w = w.v f from ef.symm]; exact l1) l2⟩
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties
