import Foliation.AllRanks.Global.Stages.OrbitPolynomialDecompositionSubgroups
import Foliation.AllRanks.Global.FieldCriterion.ClosedPointBelow
import Foliation.AllRanks.Global.FieldCriterion.DecompositionRingEtale

noncomputable section

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Compat.Torification Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem autImage_eq_self_of_forall_mem (K : IntermediateField k E) {B : Subalgebra k E} (σ : E ≃ₐ[K] E) (h1 : ∀ y ∈ B, σ y ∈ B)
    (h2 : ∀ y ∈ B, σ⁻¹ y ∈ B) : autImage K σ B = B := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩; exact h1 y hy
  · intro y hy
    refine ⟨σ⁻¹ y, h2 y hy, ?_⟩
    show σ (σ⁻¹ y) = y
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem exists_decompositionGroup_etale (hk : IsAlgClosed k) (hk0 : CharZero k) (hE : IsAlgClosed E) (K : IntermediateField k E)
    (hKE : Algebra.IsAlgebraic K E) {B₁ : Subalgebra k E} {S0 : Subgroup (E ≃ₐ[K] E)}
    (hst : ∀ σ ∈ S0, autImage K σ B₁ = B₁) (hN : IsNormalDomE B₁) (hint : ∀ y ∈ B₁, IsIntegral (fixedSubalgebra K B₁ S0) y)
    (hAfg : (fixedSubalgebra K B₁ S0).FG) (hKA : ∀ y ∈ K, y ∈ fracE (fixedSubalgebra K B₁ S0))
    (Qs : Ideal B₁) (hQs : Qs.IsMaximal) :
    ∃ Sx : Subgroup (E ≃ₐ[K] E), (∀ σ ∈ Sx, autImage K σ B₁ = B₁) ∧
      (∀ σ ∈ Sx, ∀ y ∈ B₁, (σ y ∈ idealSet Qs ↔ y ∈ idealSet Qs)) ∧ (∀ σ ∈ Sx, ∀ y ∈ fixedSubalgebra K B₁ S0, σ y = y) ∧
      ∃ h₁ ∈ fixedSubalgebra K B₁ Sx, h₁ ∉ idealSet Qs ∧ IsEtaleOver (fixedSubalgebra K B₁ S0) (awayE (fixedSubalgebra K B₁ Sx) h₁) := by
  haveI := hk
  haveI := hE
  set A := fixedSubalgebra K B₁ S0 with hAdef
  have hAB : A ≤ B₁ := inf_le_left
  set F₁ : IntermediateField k E := IntermediateField.adjoin k (A : Set E) with hF₁
  have hAF : A ≤ F₁.toSubalgebra := fun a ha => IntermediateField.subset_adjoin k _ ha
  have hKF : ∀ y ∈ K, y ∈ F₁ := by
    intro y hy
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hKA y hy
    exact F₁.div_mem (hAF ha) (hAF hb)
  have hFfrac : ∀ y ∈ F₁, y ∈ fracE A := fun y hy => Curves.LocalToGlobal.exists_div_of_mem_adjoin_subalgebra A hy

  have hR : ∀ σ : E ≃ₐ[K] E, (∀ y ∈ F₁, σ y = y) → ∀ y ∈ B₁, σ y ∈ B₁ := fun σ hσ y hy =>
    QuotientChartReduction.apply_mem_of_fixes_fixedSubalgebra K hKE hst σ.toAlgHom.toRingHom (fun z hz => hσ z (hAF hz)) hy

  have hAnorm : IsNormalDomE A := by
    refine ⟨hAfg, fun y hy hyint => ?_⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hy
    have hyB : a / b ∈ B₁ :=
      hN.2 _ ⟨a, hAB ha, b, hAB hb, hb0, rfl⟩ (isIntegral_mono_subalgebra hAB hyint)
    refine (mem_fixedSubalgebra_iff K B₁ S0 _).2 ⟨hyB, fun σ hσ => ?_⟩
    rw [map_div₀, ((mem_fixedSubalgebra_iff K B₁ S0 a).1 ha).2 σ hσ, ((mem_fixedSubalgebra_iff K B₁ S0 b).1 hb).2 σ hσ]

  obtain ⟨s, hs⟩ := hN.1
  let Ω : IntermediateField F₁ E := IntermediateField.adjoin F₁ (s : Set E)
  have hsB : ∀ t ∈ (s : Set E), t ∈ B₁ := fun t ht => hs ▸ Algebra.subset_adjoin ht
  haveI : FiniteDimensional F₁ Ω := by
    refine IntermediateField.finiteDimensional_adjoin (fun t ht => ?_)
    exact isIntegral_mono_subalgebra hAF (hint t (hsB t ht))
  haveI : Algebra.IsAlgebraic F₁ E := by
    refine ⟨fun e => ?_⟩
    have h1 : IsIntegral K.toSubalgebra e := (hKE.isAlgebraic e).isIntegral
    have h2 : IsIntegral F₁.toSubalgebra e :=
      isIntegral_mono_subalgebra (show K.toSubalgebra ≤ F₁.toSubalgebra from fun y hy => hKF y hy) h1
    exact (show IsIntegral F₁ e from h2).isAlgebraic
  haveI : IsAlgClosure F₁ E := ⟨hE, inferInstance⟩
  haveI : Normal F₁ E := IsAlgClosure.normal F₁ E
  have hBΩ : ∀ y ∈ B₁, y ∈ Ω := by
    intro y hy
    rw [← hs] at hy
    exact (Algebra.adjoin_le (show (s : Set E) ⊆ ((Ω.restrictScalars k).toSubalgebra : Set E) from
      fun t ht => IntermediateField.subset_adjoin F₁ _ ht)) hy
  haveI : Normal F₁ Ω := by
    refine IntermediateField.normal_iff_forall_map_le.2 (fun σ => ?_)
    rw [IntermediateField.adjoin_map]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hBΩ _ (QuotientChartReduction.apply_mem_of_fixes_fixedSubalgebra K hKE hst σ.toRingHom (fun z hz => σ.commutes ⟨z, hAF hz⟩) (hsB t ht))

  have hΩfrac : ∀ y ∈ Ω, y ∈ IntermediateField.adjoin k (B₁ : Set E) := by
    have hFL : F₁ ≤ IntermediateField.adjoin k (B₁ : Set E) :=
      IntermediateField.adjoin_le_iff.2 (fun a ha => IntermediateField.subset_adjoin k _ (hAB ha))
    intro y hy
    have hle : Ω ≤ IntermediateField.extendScalars hFL :=
      IntermediateField.adjoin_le_iff.2 (fun t ht => IntermediateField.subset_adjoin k _ (hsB t ht))
    exact hle hy
  have hNB : FieldCriterion.integralClosureInField A Ω = B₁ := by
    ext y
    rw [FieldCriterion.mem_integralClosureInField]
    constructor
    · rintro ⟨hyi, hyΩ⟩
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := Curves.LocalToGlobal.exists_div_of_mem_adjoin_subalgebra B₁ (hΩfrac y hyΩ)
      exact hN.2 _ ⟨a, ha, b, hb, hb0, rfl⟩ (isIntegral_mono_subalgebra hAB hyi)
    · intro hy; exact ⟨hint y hy, hBΩ y hy⟩

  have key : ∀ R : Subalgebra k E, R = B₁ → ∃ P : Ideal R, P.IsPrime ∧ idealSet P = idealSet Qs := by
    rintro R rfl; exact ⟨Qs, hQs.isPrime, rfl⟩
  obtain ⟨P, hP, hPs⟩ := key _ hNB
  have hres : ∀ a ∈ A, ∃ c : k, a - algebraMap k E c ∈ idealSet P := by
    intro a ha
    obtain ⟨c, hc⟩ := FieldCriterion.exists_sub_algebraMap_mem_maximal_of_fg hN.1 Qs ⟨a, hAB ha⟩
    exact ⟨c, hPs ▸ ⟨_, hc, rfl⟩⟩
  obtain ⟨h₁, hh₁D, hh₁P, hEt⟩ := FieldCriterion.decompositionRingEtaleLocally hk hk0 hE F₁ A hAnorm hAF hFfrac Ω inferInstance
    inferInstance P hP hres
  rw [hPs, hNB] at hh₁D hEt
  rw [hPs] at hh₁P
  let Sx := QuotientChartReduction.decompositionSubgroupFixing K F₁ B₁ (idealSet Qs) hR
  have hinv : fixedSubalgebra K B₁ Sx = FieldCriterion.decompositionRing F₁ B₁ (idealSet Qs) := QuotientChartReduction.fixedSubalgebra_decompositionSubgroupFixing K F₁ hKF B₁ (idealSet Qs) hR
  refine ⟨Sx, fun σ hσ => ?_, fun σ hσ => hσ.2, fun σ hσ y hy => hσ.1 y (hAF hy), h₁, hinv ▸ hh₁D, hh₁P,
    hinv ▸ hEt⟩
  refine autImage_eq_self_of_forall_mem K σ (hR σ hσ.1) (hR σ⁻¹ ?_)
  intro y hy
  conv_lhs => rw [← hσ.1 y hy]
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

end Foliation.AllRanks.Global.Stages.QuotientChart
