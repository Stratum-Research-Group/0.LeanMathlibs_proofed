import Foliation.Curves.GlobalStep.InvertibleIdealsInvariant

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep
open scoped Pointwise

universe u

def ChartsHaveCommonRefinement : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W V : Model k K),
    HasCoherentNonGoodLocus D X → IsPrincipalizingBlowupModel D X W → IsPreGood D X W V → ∀ R ∈ V,
    ∀ (L₁ : Type u) [Field L₁] [Algebra K L₁] [Algebra k L₁] [IsScalarTower k K L₁] (ch₁ : KummerChart D X W V L₁)
      (L₂ : Type u) [Field L₂] [Algebra K L₂] [Algebra k L₂] [IsScalarTower k K L₂] (ch₂ : KummerChart D X W V L₂),
      R ∈ spec ch₁.A → R ∈ spec ch₂.A →
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
        (ch : KummerChart D X W V L), R ∈ spec ch.A ∧ spec ch.A ⊆ spec ch₁.A ∧ spec ch.A ⊆ spec ch₂.A ∧
        (∃ ι : L₁ →ₐ[K] L, (∀ x ∈ ch₁.A', ι x ∈ ch.A') ∧
          ∃ u ∈ ch.A', u ≠ 0 ∧ u⁻¹ ∈ ch.A' ∧ ∀ x : L₁, ch.δ (ι x) = u * ι (ch₁.δ x)) ∧
        (∃ ι : L₂ →ₐ[K] L, (∀ x ∈ ch₂.A', ι x ∈ ch.A') ∧
          ∃ u ∈ ch.A', u ≠ 0 ∧ u⁻¹ ∈ ch.A' ∧ ∀ x : L₂, ch.δ (ι x) = u * ι (ch₂.δ x))

section Span
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem icl_eq_of_span_eq_valuationRings [Desingularization.PerfectBaseField k] {B : Subalgebra k F} {I J : Set F}
    (h : ∀ O : Subalgebra k F, IsValuationSubalgebra O → B ≤ O → Submodule.span O I = Submodule.span O J) :
    Desingularization.LogRegularModels.integralClosureIdeal B I = Desingularization.LogRegularModels.integralClosureIdeal B J := by
  ext f
  rw [(ChartProperties.integralClosureAxioms k).val, (ChartProperties.integralClosureAxioms k).val]
  refine forall_congr' fun O => imp_congr_right fun hO => imp_congr_right fun hBO => ?_
  unfold spanIn; rw [h O hO hBO]

theorem span_eq_of_icl_eq [Desingularization.PerfectBaseField k] {B : Subalgebra k F} {I J : Set F} (h : Desingularization.LogRegularModels.integralClosureIdeal B I = Desingularization.LogRegularModels.integralClosureIdeal B J)
    {O : Subalgebra k F} (hO : IsValuationSubalgebra O) (hBO : B ≤ O) : Submodule.span O I = Submodule.span O J := by
  have key : ∀ {I J : Set F}, Desingularization.LogRegularModels.integralClosureIdeal B I = Desingularization.LogRegularModels.integralClosureIdeal B J → Submodule.span O I ≤ Submodule.span O J := by
    intro I J h
    rw [Submodule.span_le]
    intro x hx
    have h1 : x ∈ Desingularization.LogRegularModels.integralClosureIdeal B I := (ChartProperties.integralClosureAxioms k).span.2.2.1 (Submodule.subset_span hx)
    rw [h] at h1
    exact ((ChartProperties.integralClosureAxioms k).val.1 h1) O hO hBO
  exact le_antisymm (key h) (key h.symm)

theorem span_idealCarrier_ideal_span {B O : Subalgebra k F} (hBO : B ≤ O) (G : Set B) :
    Submodule.span O (idealCarrier (Ideal.span G)) = Submodule.span O (Subtype.val '' G) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    refine Submodule.span_induction (p := fun (z : B) _ => (z : F) ∈ Submodule.span O (Subtype.val '' G))
      ?_ ?_ ?_ ?_ hz
    · intro y hy; exact Submodule.subset_span ⟨y, hy, rfl⟩
    · simp
    · intro a b _ _ ha hb; rw [Subalgebra.coe_add]; exact Submodule.add_mem _ ha hb
    · intro a b _ hb
      have : ((a • b : B) : F) = (⟨(a : F), hBO a.2⟩ : O) • (b : F) := by
        rw [smul_eq_mul, Subalgebra.coe_mul, Subalgebra.smul_def, smul_eq_mul]
      rw [this]; exact Submodule.smul_mem _ _ hb
  · apply Submodule.span_mono
    rintro _ ⟨y, hy, rfl⟩; exact ⟨y, Ideal.subset_span hy, rfl⟩

theorem span_image_eq_of_span_eq {F1 : Type u} [Field F1] [Algebra k F1] {O1 : Subalgebra k F1} {O : Subalgebra k F}
    (ι : F1 →+* F) (hι : ∀ x ∈ O1, ι x ∈ O) {X Y : Set F1}
    (h : Submodule.span O1 X = Submodule.span O1 Y) :
    Submodule.span O (ι '' X) = Submodule.span O (ι '' Y) := by
  have key : ∀ {X Y : Set F1}, Submodule.span O1 X ≤ Submodule.span O1 Y →
      Submodule.span O (ι '' X) ≤ Submodule.span O (ι '' Y) := by
    intro X Y h
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Submodule.span O1 Y := h (Submodule.subset_span hx)
    refine Submodule.span_induction (p := fun x _ => ι x ∈ Submodule.span O (ι '' Y)) ?_ ?_ ?_ ?_ hx'
    · intro y hy; exact Submodule.subset_span ⟨y, hy, rfl⟩
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro a b _ hb
      have : ι (a • b) = (⟨ι a, hι a a.2⟩ : O) • ι b := by
        rw [Subalgebra.smul_def, smul_eq_mul, map_mul, Subalgebra.smul_def, smul_eq_mul]
      rw [this]; exact Submodule.smul_mem _ _ hb
  exact le_antisymm (key h.le) (key h.ge)

theorem span_idealCarrier_sup {B O : Subalgebra k F} (I J : Ideal B) :
    Submodule.span O (idealCarrier (I ⊔ J)) = Submodule.span O (idealCarrier I) ⊔ Submodule.span O (idealCarrier J) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
    rw [Subalgebra.coe_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨y, hy, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨w, hw, rfl⟩))
  · exact sup_le (Submodule.span_mono (Set.image_mono (fun x hx => Submodule.mem_sup_left hx)))
      (Submodule.span_mono (Set.image_mono (fun x hx => Submodule.mem_sup_right hx)))

theorem span_idealCarrier_mul {B O : Subalgebra k F} (I J : Ideal B) :
    Submodule.span O (idealCarrier (I * J)) = Submodule.span O (idealCarrier I) * Submodule.span O (idealCarrier J) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    refine Submodule.mul_induction_on
      (C := fun (z : B) => (z : F) ∈ Submodule.span O (idealCarrier I) * Submodule.span O (idealCarrier J)) hz ?_ ?_
    · intro x hx y hy
      rw [Subalgebra.coe_mul]
      exact Submodule.mul_mem_mul (Submodule.subset_span ⟨x, hx, rfl⟩) (Submodule.subset_span ⟨y, hy, rfl⟩)
    · intro a b ha hb; rw [Subalgebra.coe_add]; exact Submodule.add_mem _ ha hb
  · rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨x * y, Ideal.mul_mem_mul hx hy, rfl⟩

end Span

section Gen
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isGeneratedOn_addIdeal {A : Subalgebra k K} {J₁ J₂ : IdealSheaf k K} {S₁ S₂ : Set K} (h₁ : IsGeneratedOn A J₁ S₁)
    (h₂ : IsGeneratedOn A J₂ S₂) : IsGeneratedOn A (addIdeal J₁ J₂) (S₁ ∪ S₂) := by
  refine ⟨Set.union_subset h₁.1 h₂.1, fun R hR => ?_⟩
  unfold addIdeal
  rw [h₁.2 R hR, h₂.2 R hR]
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

theorem isGeneratedOn_mulIdeal {A : Subalgebra k K} {J₁ J₂ : IdealSheaf k K} {S₁ S₂ : Set K} (h₁ : IsGeneratedOn A J₁ S₁)
    (h₂ : IsGeneratedOn A J₂ S₂) : IsGeneratedOn A (mulIdeal J₁ J₂) (S₁ * S₂) := by
  refine ⟨?_, fun R hR => ?_⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩; exact A.mul_mem (h₁.1 hx) (h₂.1 hy)
  unfold mulIdeal
  have e : {f | ∃ a ∈ J₁ R, ∃ b ∈ J₂ R, f = a * b} = J₁ R * J₂ R := by
    ext f; simp only [Set.mem_setOf_eq, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  rw [e, h₁.2 R hR, h₂.2 R hR]
  unfold spanIn
  rw [← Submodule.mul_eq_span_mul_set, Submodule.span_mul_span]

end Gen

section Ext
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem kummerChart_algebraMap_mem_integralClosure (ch : KummerChart D X W V L) {a : K} (ha : a ∈ ch.A) : algebraMap K L a ∈ ch.A' := by
  have : algebraMap ch.A L ⟨a, ha⟩ ∈ ch.A' := by
    rw [← SetLike.mem_coe, ch.A'_eq]; exact isIntegral_algebraMap
  exact this

theorem kummerChart_span_ext_eq (ch : KummerChart D X W V L) {J : IdealSheaf k K} {S : Set K} (hS : IsGeneratedOn ch.A J S)
    {O : Subalgebra k L} (hO : ch.A' ≤ O) :
    Submodule.span O (idealCarrier (ch.extendIdeal J)) = Submodule.span O (algebraMap K L '' S) := by
  unfold KummerChart.extendIdeal
  rw [span_idealCarrier_ideal_span hO]
  have e : Subtype.val '' {x : ch.A' | ∃ f ∈ sections ch.A J, (x : L) = algebraMap K L f} =
      algebraMap K L '' sections ch.A J := by
    ext y; constructor
    · rintro ⟨x, ⟨f, hf, hx⟩, rfl⟩; exact ⟨f, hf, hx.symm⟩
    · rintro ⟨f, hf, rfl⟩; exact ⟨⟨_, kummerChart_algebraMap_mem_integralClosure ch hf.1⟩, ⟨f, hf, rfl⟩, rfl⟩
  rw [e, ((ChartProperties.idealSheafAxioms k).sec_gen hS).1]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_induction (p := fun x _ => algebraMap K L x ∈ Submodule.span O (algebraMap K L '' S))
      ?_ ?_ ?_ ?_ hx
    · intro y hy; exact Submodule.subset_span ⟨y, hy, rfl⟩
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro a b _ hb
      have : algebraMap K L (a • b) = (⟨algebraMap K L a, hO (kummerChart_algebraMap_mem_integralClosure ch a.2)⟩ : O) • algebraMap K L b := by
        rw [Subalgebra.smul_def, smul_eq_mul, map_mul, Subalgebra.smul_def, smul_eq_mul]
      rw [this]; exact Submodule.smul_mem _ _ hb
  · exact Submodule.span_mono (Set.image_mono (fun x hx => Submodule.subset_span hx))

end Ext

theorem exists_dStable_ideal_on_refined_chart {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K}
    {X W V : Model k K} (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V)
    {L₁ : Type u} [Field L₁] [Algebra K L₁] [Algebra k L₁] [IsScalarTower k K L₁] (ch₁ : KummerChart D X W V L₁)
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L)
    (hsub : spec ch.A ⊆ spec ch₁.A) (ι : L₁ →ₐ[K] L) (hι : ∀ x ∈ ch₁.A', ι x ∈ ch.A') {u : L} (hu : u ∈ ch.A')
    (hδ : ∀ x, ch.δ (ι x) = u * ι (ch₁.δ x)) {c : IdealSheaf k K} (hc : IsCosupportedInNonGoodLocus D X V c) (c' : Ideal ch₁.A')
    (hst : IsDerivationStable ch₁.δ c') (hsame : PowSameIntegralClosure ch₁.A' 1 c' (ch₁.extendIdeal c)) :
    ∃ d : Ideal ch.A', IsDerivationStable ch.δ d ∧ ∃ S : Set K, IsGeneratedOn ch.A c S ∧
      ∀ O : Subalgebra k L, IsValuationSubalgebra O → ch.A' ≤ O →
        Submodule.span O (idealCarrier d) = Submodule.span O (algebraMap K L '' S) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hδA := (rootScaledDerivationPreservesKummerNormalisation k K D X W V hX.1 hX.2.2.1 hW hV ch.A ch.isChart ch.spec_subset ch.l ch.isGeneratorAt ch.m ch.G ch.m_pos ch.isDeltaLocalEquation
    ch.r ch.T ch.T_ne_zero ch.T_isUnit_off_nonGoodLocus L ch.g ch.t ch.g_pow ch.t_pow ch.adjoin_eq_top ch.δ ch.δ_eq ch.A' ch.A'_eq).1
  let G : Set ch.A' := {y | ∃ x ∈ c', (y : L) = ι x}
  refine ⟨Ideal.span G, ?_, ?_⟩
  · intro z hz
    refine Submodule.span_induction (p := fun (z : ch.A') _ => ∃ z' ∈ Ideal.span G, (z' : L) = ch.δ z)
      ?_ ?_ ?_ ?_ hz
    · rintro y ⟨x, hx, hy⟩
      obtain ⟨z1, hz1, e1⟩ := hst x hx
      have hg : (⟨ι z1, hι _ z1.2⟩ : ch.A') ∈ Ideal.span G := Ideal.subset_span ⟨z1, hz1, rfl⟩
      refine ⟨⟨u, hu⟩ * ⟨ι z1, hι _ z1.2⟩, Ideal.mul_mem_left _ _ hg, ?_⟩
      rw [hy, hδ, Subalgebra.coe_mul, ← e1]
    · exact ⟨0, Submodule.zero_mem _, by simp⟩
    · rintro a b - - ⟨z1, hz1, e1⟩ ⟨z2, hz2, e2⟩
      exact ⟨z1 + z2, Submodule.add_mem _ hz1 hz2, by rw [Subalgebra.coe_add, e1, e2, Subalgebra.coe_add, map_add]⟩
    · rintro a b hb' ⟨z1, hz1, e1⟩
      refine ⟨a * z1 + ⟨ch.δ a, hδA a a.2⟩ * b, Submodule.add_mem _ (Ideal.mul_mem_left _ _ hz1)
        (Ideal.mul_mem_left _ _ hb'), ?_⟩
      rw [smul_eq_mul, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, e1, Subalgebra.coe_mul,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
  · obtain ⟨S, -, hSA, -, hSgen⟩ := hc.1 ch₁.A ch₁.isChart ch₁.spec_subset
    have hle : ch₁.A ≤ ch.A := fun x hx => hb.mem_local.2 (fun R' hR' => (hb.spec_iff.1 (hsub hR')).2.1 hx)
    have hgen₁ : IsGeneratedOn ch₁.A c S := ⟨hSA, hSgen⟩
    refine ⟨S, ⟨fun x hx => hle (hSA hx), fun R' hR' => hSgen R' (hsub hR')⟩, fun O hO hAO => ?_⟩
    let ιk : L₁ →ₐ[k] L := ι.restrictScalars k
    let O₁ : Subalgebra k L₁ := O.comap ιk
    have hO₁ : IsValuationSubalgebra O₁ := by
      intro x
      rcases hO (ι x) with h | h
      · exact Or.inl h
      · right; show ι x⁻¹ ∈ O; rw [map_inv₀]; exact h
    have hAO₁ : ch₁.A' ≤ O₁ := fun x hx => hAO (hι x hx)
    have hιO : ∀ x ∈ O₁, (ι : L₁ →+* L) x ∈ O := fun x hx => hx
    have e1 : Submodule.span O (idealCarrier (Ideal.span G)) = Submodule.span O ((ι : L₁ →+* L) '' idealCarrier c') := by
      rw [span_idealCarrier_ideal_span hAO]
      congr 1
      ext y; constructor
      · rintro ⟨z, ⟨x, hx, hz⟩, rfl⟩; exact ⟨x, ⟨x, hx, rfl⟩, hz.symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟨ι x, hι _ x.2⟩, ⟨x, hx, rfl⟩, rfl⟩
    have e2 : Submodule.span O₁ (idealCarrier c') = Submodule.span O₁ (idealCarrier (ch₁.extendIdeal c)) := by
      unfold PowSameIntegralClosure at hsame; rw [pow_one] at hsame
      exact span_eq_of_icl_eq hsame hO₁ hAO₁
    have e3 := kummerChart_span_ext_eq ch₁ hgen₁ hAO₁
    have e4 : (ι : L₁ →+* L) '' (algebraMap K L₁ '' S) = algebraMap K L '' S := by
      rw [Set.image_image]; congr 1; ext x; exact ι.commutes x
    rw [e1, span_image_eq_of_span_eq (ι : L₁ →+* L) hιO e2, span_image_eq_of_span_eq (ι : L₁ →+* L) hιO e3, e4]

end Foliation.Curves.GlobalStep
