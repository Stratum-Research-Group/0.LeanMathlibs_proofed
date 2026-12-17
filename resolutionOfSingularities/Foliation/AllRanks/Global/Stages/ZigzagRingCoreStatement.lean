import Foliation.AllRanks.Global.Stages.ZigzagStepStatements
import Foliation.AllRanks.Global.Stages.MapTargetZigzag
import Foliation.AllRanks.Global.Stages.CoarseIdealLocalGlue
import Foliation.AllRanks.Global.Stages.LyingOverAndGaloisTranslates
import Foliation.AllRanks.Global.Stages.InitialStageSystem

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Polynomial

universe u

def PiecesJoinOverFibreProductRingLevel (k E : Type u) [Field k] [Field E] [Algebra k E] : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ (σ : E ≃ₐ[K] E) (C C' : Subalgebra k E),
    IsNormalDomE C → IsNormalDomE C' → (∀ a : K, (a : E) ∈ fracE C) → (∀ a : K, (a : E) ∈ fracE C') →
  ∀ (B'' : Subalgebra k E) (Q'' : Ideal B'') (hQ'' : Q''.IsPrime) (hFB : fibreProductNormalization K C C' σ ≤ B''), IsNormalDomE B'' →
    IsEtaleOverAt C B'' (idealSet Q'') → IsEtaleOverAt (autImage K σ C') B'' (idealSet Q'') →
  ∀ (jC jC' : Set E) (g g' ph t ph' t' : E) (e : ℕ), 0 < e →
    g ∈ C → g ≠ 0 → g' ∈ C' → g' ≠ 0 → jC ⊆ C → jC' ⊆ C' →
    ph ∈ spanIn (awayE C g) jC → ph ≠ 0 → t ^ e = ph →
    ph' ∈ spanIn (awayE C' g') jC' → ph' ≠ 0 → t' ^ e = ph' →
    spanIn (locE B'' Q'') jC = spanIn (locE B'' Q'') (σ '' jC') →
  ∀ (Nc Nc' : Subalgebra k E), Nc = rootChart (awayE C g) (spanIn (awayE C g) jC) ph t →
    Nc' = rootChart (awayE C' g') (spanIn (awayE C' g') jC') ph' t' →
  ∀ P'' : Ideal (fibreProductNormalization K Nc Nc' σ), P''.IsPrime →
    idealSet P'' ∩ (fibreProductNormalization K C C' σ : Set E) = idealSet Q'' ∩ (fibreProductNormalization K C C' σ : Set E) →
    letI := hQ'';
    ∃ (B0 : Subalgebra k E) (Q0 : Ideal B0) (hQ0 : Q0.IsPrime) (hF0 : fibreProductNormalization K C C' σ ≤ B0),
      letI := hQ0;
      ∃ ψ : Localization.AtPrime Q'' →+* Localization.AtPrime Q0,
      (∀ (x : E) (hx : x ∈ fibreProductNormalization K C C' σ),
        ψ (algebraMap B'' (Localization.AtPrime Q'') ⟨x, hFB hx⟩) = algebraMap B0 (Localization.AtPrime Q0) ⟨x, hF0 hx⟩) ∧
      ∃ (B1 : Subalgebra k E) (Q1 : Ideal B1) (hQ1 : Q1.IsPrime) (hB : B0 ≤ B1),
        Q0 = Q1.comap (Subalgebra.inclusion hB).toRingHom ∧ Nc ≤ B1 ∧ autImage K σ Nc' ≤ B1 ∧
        (∃ la ∈ B1, la ∉ idealSet Q1 ∧ σ t' = la * t) ∧
        ∀ U : Finset B1, (∀ u ∈ U, u ∉ Q1) →
          ∃ (B2 : Subalgebra k E) (Q2 : Ideal B2) (hQ2 : Q2.IsPrime) (hB2 : B1 ≤ B2),
            Q1 = Q2.comap (Subalgebra.inclusion hB2).toRingHom ∧ IsNormalDomE B2 ∧
            fibreProductNormalization K Nc Nc' σ ≤ B2 ∧ idealSet Q2 ∩ (fibreProductNormalization K Nc Nc' σ : Set E) = idealSet P'' ∧
            IsEtaleOverAt Nc B2 (idealSet Q2) ∧ IsEtaleOverAt (autImage K σ Nc') B2 (idealSet Q2) ∧
            ∀ u ∈ U, ∃ r ∈ B2, r ^ e = (u : E)

section Lemmas

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem equivInvariantPair_same_iff (n : ℕ) (x v : List ℚ) : EquivInvariantPair (n, x) (n, v) ↔ x = v := by
  constructor
  · rintro ⟨kk, kk', hn, hl⟩
    have hk : kk = kk' := Nat.add_left_cancel hn
    subst hk
    exact List.append_cancel_left hl
  · intro h; subst h; exact ⟨0, 0, rfl, rfl⟩

theorem stageDatumPointed_mapTarget {A : Type u} [CommRing A] {n : ℕ} (D : StageDatum E A n) (τ : E →+* E) (B'' B0 : Subalgebra k E)
    (h : ∀ m, τ (D.π m) ∈ B'') (h0 : ∀ m, τ (D.π m) ∈ B0) (Q'' : Ideal B'') [Q''.IsPrime] (Q0 : Ideal B0) [Q0.IsPrime]
    (ψ : Localization.AtPrime Q'' →+* Localization.AtPrime Q0)
    (hψ : ∀ m, ψ (algebraMap B'' _ ⟨τ (D.π m), h m⟩) = algebraMap B0 _ ⟨τ (D.π m), h0 m⟩) :
    (stageDatumPointed D τ B'' h Q'').mapTarget ψ = stageDatumPointed D τ B0 h0 Q0 := by
  unfold PointedDatum.mapTarget stageDatumPointed
  congr 1
  ext m
  exact hψ m

theorem idealOnClass_map_eq_span_piece (n : ℕ) (v : List ℚ) (N : ℕ) (B0 B1 : Subalgebra k E) (Q0 : Ideal B0) [Q0.IsPrime]
    (Q1 : Ideal B1) [Q1.IsPrime] (D0 : PointedDatum.{u, u} (Localization.AtPrime Q0)) (π0 : D0.M →+* E)
    (h0 : ∀ m, π0 m ∈ B0) (hπ : ∀ m, D0.π m = algebraMap B0 (Localization.AtPrime Q0) ⟨π0 m, h0 m⟩)
    (Js : ℚ → Ideal D0.M) (C : Subalgebra k E)
    (hB : B0 ≤ B1) (hQ : Q0 = Q1.comap (Subalgebra.inclusion hB).toRingHom)
    (jC J : Set E) (hjC : jC = spanIn C (π0 '' (Js N : Set D0.M))) (hCB : C ≤ B1) (hjB : jC ⊆ B1)
    (A' : Subalgebra k E) (hJ : J = spanIn A' jC) (hAB : A' ≤ B1) (ph : E) (hph : ph ∈ J) (hphB : ph ∈ B1)
    (hdiv : ∀ x ∈ J, x / ph ∈ B1) (hph0 : ph ≠ 0) (hn : D0.n = n)
    (hEq : D0.Δ.invariantAt D0.pointIdeal = v → FiltrationEqAt D0.pointIdeal Js (D0.Δ.terminalReesAt D0.pointIdeal))
    (hTr : D0.Δ.invariantAt D0.pointIdeal ≠ v → FiltrationTrivialAt D0.pointIdeal Js) :
    ((idealOnClass n v D0 N).map D0.π).map (Localization.localRingHom Q0 Q1 (Subalgebra.inclusion hB).toRingHom hQ) =
      Ideal.span {algebraMap B1 (Localization.AtPrime Q1) ⟨ph, hphB⟩} := by
  classical
  set ℓ := Localization.localRingHom Q0 Q1 (Subalgebra.inclusion hB).toRingHom hQ with hℓ
  set φ := algebraMap B1 (Localization.AtPrime Q1) with hφ
  have hπB : ∀ m, π0 m ∈ B1 := fun m => hB (h0 m)
  have hρ : ∀ m, (ℓ.comp D0.π) m = φ ⟨π0 m, hπB m⟩ := by
    intro m
    rw [RingHom.comp_apply, hπ, hℓ, Localization.localRingHom_to_map]
    rfl
  have hunit : ∀ u, u ∉ D0.pointIdeal → IsUnit ((ℓ.comp D0.π) u) := by
    intro u hu
    have h1 : IsUnit (D0.π u) := by
      by_contra hc
      exact hu (show D0.π u ∈ IsLocalRing.maximalIdeal _ from hc)
    exact h1.map ℓ
  set I : Ideal (Localization.AtPrime Q1) := Ideal.span (φ '' {y : B1 | (y : E) ∈ jC}) with hI

  have hI1 : (Js N).map (ℓ.comp D0.π) = I := by
    apply le_antisymm
    · refine Ideal.map_le_iff_le_comap.2 fun y hy => ?_
      show (ℓ.comp D0.π) y ∈ I
      rw [hρ]
      refine Ideal.subset_span ⟨⟨π0 y, hπB y⟩, ?_, rfl⟩
      show π0 y ∈ jC
      rw [hjC]
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    · rw [hI, Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      have hy' : (y : E) ∈ Submodule.span C (π0 '' (Js N : Set D0.M)) := by
        have := hy; rw [Set.mem_setOf_eq, hjC] at this; exact this
      have key : ∀ x (hx : x ∈ Submodule.span C (π0 '' (Js N : Set D0.M))),
          ∃ hxB : x ∈ B1, φ ⟨x, hxB⟩ ∈ (Js N).map (ℓ.comp D0.π) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨m, hm, rfl⟩ := hx
          refine ⟨hπB m, ?_⟩
          have := Ideal.mem_map_of_mem (ℓ.comp D0.π) hm
          rw [hρ] at this
          exact this
        | zero =>
          refine ⟨B1.zero_mem, ?_⟩
          have : (⟨0, B1.zero_mem⟩ : B1) = 0 := rfl
          rw [this, _root_.map_zero]; exact Ideal.zero_mem _
        | add x y _ _ hx hy =>
          obtain ⟨hxB, hx⟩ := hx
          obtain ⟨hyB, hy⟩ := hy
          refine ⟨B1.add_mem hxB hyB, ?_⟩
          have : (⟨x + y, B1.add_mem hxB hyB⟩ : B1) = ⟨x, hxB⟩ + ⟨y, hyB⟩ := rfl
          rw [this, _root_.map_add]; exact Ideal.add_mem _ hx hy
        | smul a x _ hx =>
          obtain ⟨hxB, hx⟩ := hx
          have haB : (a : E) ∈ B1 := hCB a.2
          have hmem : (a : E) * x ∈ B1 := B1.mul_mem haB hxB
          refine ⟨by rw [Subalgebra.smul_def]; exact hmem, ?_⟩
          have : (⟨a • x, by rw [Subalgebra.smul_def]; exact hmem⟩ : B1) = ⟨(a : E), haB⟩ * ⟨x, hxB⟩ :=
            Subtype.ext (Subalgebra.smul_def a x)
          rw [this, _root_.map_mul]; exact Ideal.mul_mem_left _ _ hx
      obtain ⟨hB', hmem⟩ := key _ hy'
      exact hmem

  have hI2 : I = Ideal.span {φ ⟨ph, hphB⟩} := by
    apply le_antisymm
    · rw [hI, Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      have hyJ : (y : E) ∈ J := by rw [hJ]; exact Submodule.subset_span hy
      have hq := hdiv _ hyJ
      have : y = ⟨(y : E) / ph, hq⟩ * ⟨ph, hphB⟩ := Subtype.ext (div_mul_cancel₀ (y : E) hph0).symm
      rw [this, _root_.map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hph' : ph ∈ Submodule.span A' jC := by have := hph; rw [hJ] at this; exact this
      have key : ∀ x (hx : x ∈ Submodule.span A' jC), ∃ hxB : x ∈ B1, φ ⟨x, hxB⟩ ∈ I := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx => exact ⟨hjB hx, Ideal.subset_span ⟨⟨x, hjB hx⟩, hx, rfl⟩⟩
        | zero =>
          refine ⟨B1.zero_mem, ?_⟩
          have : (⟨0, B1.zero_mem⟩ : B1) = 0 := rfl
          rw [this, _root_.map_zero]; exact Ideal.zero_mem _
        | add x y _ _ hx hy =>
          obtain ⟨hxB, hx⟩ := hx
          obtain ⟨hyB, hy⟩ := hy
          refine ⟨B1.add_mem hxB hyB, ?_⟩
          have : (⟨x + y, B1.add_mem hxB hyB⟩ : B1) = ⟨x, hxB⟩ + ⟨y, hyB⟩ := rfl
          rw [this, _root_.map_add]; exact Ideal.add_mem _ hx hy
        | smul a x _ hx =>
          obtain ⟨hxB, hx⟩ := hx
          have haB : (a : E) ∈ B1 := hAB a.2
          have hmem : (a : E) * x ∈ B1 := B1.mul_mem haB hxB
          refine ⟨by rw [Subalgebra.smul_def]; exact hmem, ?_⟩
          have : (⟨a • x, by rw [Subalgebra.smul_def]; exact hmem⟩ : B1) = ⟨(a : E), haB⟩ * ⟨x, hxB⟩ :=
            Subtype.ext (Subalgebra.smul_def a x)
          rw [this, _root_.map_mul]; exact Ideal.mul_mem_left _ _ hx
      obtain ⟨hB', hmem⟩ := key _ hph'
      exact hmem
  rw [Ideal.map_map]
  unfold idealOnClass
  by_cases hv : D0.Δ.invariantAt D0.pointIdeal = v
  · have hE : EquivInvariantPair (D0.n, D0.Δ.invariantAt D0.pointIdeal) (n, v) := by rw [hn]; exact (equivInvariantPair_same_iff n _ v).2 hv
    rw [if_pos hE, ← hI2, ← hI1]
    obtain ⟨hle1, hle2⟩ := hEq hv
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun y hy => ?_) (Ideal.map_le_iff_le_comap.2 fun y hy => ?_)
    · obtain ⟨u, hu, huy⟩ := hle2 N y hy
      have h1 : (ℓ.comp D0.π) (u * y) ∈ (Js N).map (ℓ.comp D0.π) := Ideal.mem_map_of_mem _ huy
      rw [_root_.map_mul] at h1
      have h2 := Ideal.mul_mem_left _ (↑(hunit u hu).unit⁻¹) h1
      rw [← mul_assoc, IsUnit.val_inv_mul, one_mul] at h2
      exact h2
    · obtain ⟨u, hu, huy⟩ := hle1 N y hy
      have h1 : (ℓ.comp D0.π) (u * y) ∈ (D0.Δ.terminalReesAt D0.pointIdeal N).map (ℓ.comp D0.π) := Ideal.mem_map_of_mem _ huy
      rw [_root_.map_mul] at h1
      have h2 := Ideal.mul_mem_left _ (↑(hunit u hu).unit⁻¹) h1
      rw [← mul_assoc, IsUnit.val_inv_mul, one_mul] at h2
      exact h2
  · have hE : ¬ EquivInvariantPair (D0.n, D0.Δ.invariantAt D0.pointIdeal) (n, v) := by
      rw [hn]; exact fun h => hv ((equivInvariantPair_same_iff n _ v).1 h)
    rw [if_neg hE, Ideal.map_top]
    obtain ⟨y, hy, hyq⟩ := Set.not_subset.1 (hTr hv N)
    have h1 : (ℓ.comp D0.π) y ∈ Ideal.span {φ ⟨ph, hphB⟩} := by
      rw [← hI2, ← hI1]; exact Ideal.mem_map_of_mem _ hy
    exact (Ideal.eq_top_of_isUnit_mem _ h1 (hunit y hyq)).symm

end Lemmas

end Foliation.AllRanks.Global.Stages

end
