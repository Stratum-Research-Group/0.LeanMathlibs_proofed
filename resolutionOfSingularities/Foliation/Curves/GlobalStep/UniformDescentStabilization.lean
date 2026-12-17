import Foliation.Curves.GlobalStep.DescentComparisonInCompositum
import Foliation.Curves.GlobalStep.DescentStabilisationStatement

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}

theorem exists_isUnitIn_mul_mem_ak_of_ak_succ_eq (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {a : IdealSheaf k K}
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L)
    {L₁ : Type u} [Field L₁] [Algebra K L₁] [Algebra k L₁] [IsScalarTower k K L₁] (ch₁ : KummerChart D X W V L₁)
    (hm : ch.m = ch₁.m) {R : Subalgebra k K} (hR : R ∈ spec ch.A) (hR₁ : R ∈ spec ch₁.A)
    {r r₁ : ℕ} (f : Fin r → K) (f₁ : Fin r₁ → K) (hf : IsGeneratedOn ch.A a (Set.range f))
    (hf₁ : IsGeneratedOn ch₁.A a (Set.range f₁)) (hl : ch.l ≠ 0) {k₁ : ℕ} (hk : ch₁.derivativeIdeal f₁ (k₁ + 1) = ch₁.derivativeIdeal f₁ k₁) :
    ∀ x ∈ ch.derivativeIdeal f (k₁ + 1), ∃ b ∈ ch.A, IsUnitIn R b ∧
      ∀ y : ch.A', (y : L) = algebraMap K L b * x → y ∈ ch.derivativeIdeal f k₁ := by
  have : FiniteDimensional K L₁ := kummerChart_field_finiteDimensional ch₁
  obtain ⟨F, _, _, _, ι₁, hι₁⟩ := exists_finiteDimensional_compositum K L L₁
  exact exists_isUnitIn_mul_mem_ak_of_ak_succ_eq_of_compositum hX hW hV ch ch₁ hm hR hR₁ f f₁ hf hf₁ hl hk ι₁ hι₁

theorem ak_succ_eq_of_l_eq_zero {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (ch : KummerChart D X W V L) (hl : ch.l = 0) {r : ℕ} (f : Fin r → K) (hfA : ∀ i, algebraMap K L (f i) ∈ ch.A')
    (n : ℕ) : ch.derivativeIdeal f (n + 1) = ch.derivativeIdeal f n := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : FiniteDimensional K L := kummerChart_field_finiteDimensional ch
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have h0 : ∀ y : L, ch.δ y = 0 := fun y =>
    Algebra.derivation_eq_zero_of_isAlgebraic (E := K) ch.δ
      (fun c => by rw [ch.δ_eq, hl, zero_mul, map_zero, mul_zero]) (Algebra.IsAlgebraic.isAlgebraic y)
  have hδ : ∀ x ∈ ch.A', ch.δ x ∈ ch.A' := fun x _ => by rw [h0]; exact ch.A'.zero_mem
  unfold KummerChart.derivativeIdeal
  rw [iteratedDerivationIdeal_succ_eq_supSpanDerivImage ch.A' ch.δ hδ _ hfA]
  unfold supSpanDerivImage
  refine sup_eq_left.2 (Ideal.span_le.2 ?_)
  rintro x ⟨y, -, hx⟩
  rw [h0] at hx
  have : x = 0 := Subtype.ext hx
  rw [this]; exact Ideal.zero_mem _

theorem exists_fin_isGeneratedOn_of_isCoherentIdeal {a : IdealSheaf k K} (ha : IsCoherentIdeal V a) {A : Subalgebra k K} (hA : IsAffineChart A) (hAV : spec A ⊆ V) :
    ∃ (r : ℕ) (f : Fin r → K), IsGeneratedOn A a (Set.range f) := by
  obtain ⟨S, hSf, hSA, -, hS⟩ := ha A hA hAV
  have := hSf.fintype
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, fun i => (e.symm i : K), ?_⟩
  have hr : Set.range (fun i => (e.symm i : K)) = S := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
  rw [hr]; exact ⟨hSA, hS⟩

end

theorem descentStabilizesUniformly : DescentStabilizesUniformly.{u} := by
  intro k K _ _ _ _ D X W V hX hW hV m hm _hG a ha
  classical
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have hWv : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hW

  let Loc : Subalgebra k K → ℕ → Prop := fun A k₁ =>
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L),
      ch.m = m → ∀ (r : ℕ) (f : Fin r → K), IsGeneratedOn ch.A a (Set.range f) → ∀ R ∈ spec A, R ∈ spec ch.A →
        ∀ x ∈ ch.derivativeIdeal f (k₁ + 1), ∃ b ∈ ch.A, IsUnitIn R b ∧
          ∀ y : ch.A', (y : L) = algebraMap K L b * x → y ∈ ch.derivativeIdeal f k₁
  let P : Subalgebra k K → Prop := fun A => IsAffineChart A ∧ spec A ⊆ V ∧ ∃ kA : ℕ, ∀ k₁, kA ≤ k₁ → Loc A k₁

  have hP : ∀ (L₁ : Type u) [Field L₁] [Algebra K L₁] [Algebra k L₁] [IsScalarTower k K L₁]
      (ch₁ : KummerChart D X W V L₁), ch₁.m = m → P ch₁.A := by
    intro L₁ _ _ _ _ ch₁ hm₁
    obtain ⟨r₁, f₁, hf₁⟩ := exists_fin_isGeneratedOn_of_isCoherentIdeal ha.1 ch₁.isChart ch₁.spec_subset
    have hf₁A : ∀ i, algebraMap K L₁ (f₁ i) ∈ ch₁.A' := fun i => kummerChart_algebraMap_mem_integralClosure' ch₁ (hf₁.1 ⟨i, rfl⟩)
    have hδ₁ := kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation rootScaledDerivationPreservesKummerNormalisation hX hW hV ch₁
    have hch : IsAffineChart ch₁.A' := isChart_integralClosure_of_finite ch₁.A ch₁.isChart (insert ch₁.g (Set.range ch₁.t))
      ((Set.finite_range _).insert _)
      (by
        rintro z (rfl | ⟨i, rfl⟩)
        · exact (IsIntegral.of_pow ch₁.m_pos (by rw [ch₁.g_pow]; exact isIntegral_algebraMap)).isAlgebraic
        · exact (IsIntegral.of_pow ch₁.m_pos (by rw [ch₁.t_pow]; exact isIntegral_algebraMap)).isAlgebraic)
      ch₁.adjoin_eq_top ch₁.A' ch₁.A'_eq
    have hN : IsNoetherianRing ch₁.A' := (hb.chart hch).1
    obtain ⟨kA, hkA⟩ := ((derivationIdealChain_stabilises k L₁ ch₁.A' ch₁.δ hδ₁ r₁ _ hf₁A).2.2 hN)
    refine ⟨ch₁.isChart, ch₁.spec_subset, kA, fun k₁ hk₁ => ?_⟩
    have hstab : ch₁.derivativeIdeal f₁ (k₁ + 1) = ch₁.derivativeIdeal f₁ k₁ := by
      unfold KummerChart.derivativeIdeal
      rw [(hkA (k₁ + 1) (by omega)).1, (hkA k₁ hk₁).1]
    intro L _ _ _ _ ch hmch r f hf R hR₁ hR x hx
    by_cases hl : ch.l = 0
    · have hfA : ∀ i, algebraMap K L (f i) ∈ ch.A' := fun i => kummerChart_algebraMap_mem_integralClosure' ch (hf.1 ⟨i, rfl⟩)
      refine ⟨1, ch.A.one_mem, ⟨(hb.spec_iff.1 hR).2.1 ch.A.one_mem, one_ne_zero, by simpa using R.one_mem⟩, ?_⟩
      intro y hy
      rw [map_one, one_mul] at hy
      have : y = x := Subtype.ext hy
      rw [this, ← ak_succ_eq_of_l_eq_zero ch hl f hfA k₁]; exact hx
    · exact exists_isUnitIn_mul_mem_ak_of_ak_succ_eq hX hW hV ch ch₁ (hmch.trans hm₁.symm) hR hR₁ f f₁ hf hf₁ hl hstab x hx

  let U : Subalgebra k K → Model k K := fun A => if P A then spec A else ∅
  have hU : ∀ A, IsOpenSubspace (U A) W := by
    intro A
    by_cases h : P A
    · simp only [U, if_pos h]
      exact ⟨h.2.1.trans hV.1.1, fun R hR => ⟨A, h.1, hR, le_rfl⟩⟩
    · simp only [U, if_neg h]
      exact ⟨Set.empty_subset _, fun R hR => absurd hR (Set.notMem_empty R)⟩
  obtain ⟨s, hs, hseq⟩ := NormalVarietyProperties.exists_finite_subcover_of_isOpenIn hb U hWv hU
  let kf : Subalgebra k K → ℕ := fun A => if h : P A then Classical.choose h.2.2 else 0
  have hkf : ∀ A, (h : P A) → ∀ k₁, kf A ≤ k₁ → Loc A k₁ := by
    intro A h k₁ hk₁
    have e : kf A = Classical.choose h.2.2 := dif_pos h
    rw [e] at hk₁
    exact Classical.choose_spec h.2.2 k₁ hk₁
  refine ⟨hs.toFinset.sup kf, ?_⟩
  intro L _ _ _ _ ch hmch r f hf
  have hfA : ∀ i, algebraMap K L (f i) ∈ ch.A' := fun i => kummerChart_algebraMap_mem_integralClosure' ch (hf.1 ⟨i, rfl⟩)
  apply le_antisymm _ (iteratedDerivationIdeal_mono ch.A' ch.δ _ _)
  intro x hx
  apply mem_of_forall_mem_spec_exists_isUnitIn_mul_mem (A := ch.A) (fun a ha => kummerChart_algebraMap_mem_integralClosure' ch ha) _ x
  intro R hR
  have hRU : R ∈ ⋃ A, U A := Set.mem_iUnion.2 ⟨ch.A, by simp only [U, if_pos (hP L ch hmch)]; exact hR⟩
  rw [hseq] at hRU
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hRU
  by_cases h : P A
  · simp only [U, if_pos h] at hRA
    exact hkf A h _ (Finset.le_sup (hs.mem_toFinset.2 hAs)) L ch hmch r f hf R hRA hR x hx
  · simp only [U, if_neg h] at hRA
    exact absurd hRA (Set.notMem_empty R)

end Foliation.Curves.GlobalStep
