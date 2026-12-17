import Desingularization.SemistableReduction.TaylorPolydiscs.FractionRingEmbedding
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ} (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

def spanOfFirst (h : ℕ → L) (l : ℕ) : Submodule P (MvPowerSeries (Fin m) P) :=
  Submodule.span P ((fun i => Ψ (h i)) '' Set.Iio l)

noncomputable def reductionOfSpanOfFirst (h : ℕ → L) (l : ℕ) : Submodule (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) where
  carrier := {a | ∃ x ∈ spanOfFirst Ψ h l, CoeffsNormLeOne x ∧ reduction x = a}
  add_mem' := by
    rintro _ _ ⟨x, hx, hxi, rfl⟩ ⟨y, hy, hyi, rfl⟩
    exact ⟨x + y, Submodule.add_mem _ hx hy, coeffsNormLeOne_add hxi hyi, reduction_add hxi hyi⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, fun I => by simp, reduction_zero⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, hxi, rfl⟩
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    have hc : ‖(c0 : P)‖ ≤ 1 := mem_normValuationSubring_iff.1 c0.2
    exact ⟨(c0 : P) • x, Submodule.smul_mem _ _ hx, coeffsNormLeOne_smul hc hxi, reduction_smul hc hxi⟩

lemma spanOfFirst_le_tensorSpan (h : ℕ → L) (l : ℕ) : spanOfFirst Ψ h l ≤ tensorSpan Ψ :=
  Submodule.span_mono (by rintro _ ⟨i, _, rfl⟩; exact ⟨h i, rfl⟩)

lemma spanOfFirst_mono (h : ℕ → L) {l l' : ℕ} (hl : l ≤ l') : spanOfFirst Ψ h l ≤ spanOfFirst Ψ h l' :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hl))

lemma reductionOfSpanOfFirst_mono (h : ℕ → L) {l l' : ℕ} (hl : l ≤ l') : reductionOfSpanOfFirst Ψ h l ≤ reductionOfSpanOfFirst Ψ h l' := by
  rintro _ ⟨x, hx, hxi, rfl⟩
  exact ⟨x, spanOfFirst_mono Ψ h hl hx, hxi, rfl⟩

lemma mem_reductionSubalgebra_of_mem_reductionOfSpanOfFirst (h : ℕ → L) (l : ℕ) {a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ reductionOfSpanOfFirst Ψ h l) :
    a ∈ reductionSubalgebra Ψ := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha
  exact ⟨x, spanOfFirst_le_tensorSpan Ψ h l hx, hxi, rfl⟩

lemma reductionOfSpanOfFirst_zero (h : ℕ → L) : reductionOfSpanOfFirst Ψ h 0 = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨x, hx, _, rfl⟩
  have : x = 0 := by
    have e : (fun i => Ψ (h i)) '' Set.Iio 0 = ∅ := by ext; simp
    rw [spanOfFirst, e, Submodule.span_empty, Submodule.mem_bot] at hx
    exact hx
  rw [this, reduction_zero]
  exact Submodule.zero_mem _

lemma exists_smul_add_of_mem_spanOfFirst_succ (h : ℕ → L) (l : ℕ) {x : MvPowerSeries (Fin m) P} (hx : x ∈ spanOfFirst Ψ h (l + 1)) :
    ∃ β : P, ∃ x' ∈ spanOfFirst Ψ h l, x = β • Ψ (h l) + x' := by
  have e : (fun i => Ψ (h i)) '' Set.Iio (l + 1) =
      insert (Ψ (h l)) ((fun i => Ψ (h i)) '' Set.Iio l) := by
    ext z
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact Or.inr ⟨i, hi, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨l, Nat.lt_succ_self l, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
  rw [spanOfFirst, e, Submodule.mem_span_insert] at hx
  obtain ⟨β, x', hx', rfl⟩ := hx
  exact ⟨β, x', hx', rfl⟩

lemma exists_reductionOfSpanOfFirst_succ_le_sup_span (h : ℕ → L) (l : ℕ) :
    ∃ a ∈ reductionOfSpanOfFirst Ψ h (l + 1), reductionOfSpanOfFirst Ψ h (l + 1) ≤ reductionOfSpanOfFirst Ψ h l ⊔ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) {a} := by
  by_cases hsub : reductionOfSpanOfFirst Ψ h (l + 1) ≤ reductionOfSpanOfFirst Ψ h l
  · exact ⟨0, Submodule.zero_mem _, hsub.trans le_sup_left⟩
  rw [SetLike.not_le_iff_exists] at hsub
  obtain ⟨_, ⟨u, hu, hui, rfl⟩, hnot⟩ := hsub
  refine ⟨reduction u, ⟨u, hu, hui, rfl⟩, ?_⟩
  obtain ⟨α, u', hu', hue⟩ := exists_smul_add_of_mem_spanOfFirst_succ Ψ h l hu
  have hα : α ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hue
    exact hnot ⟨u, hue ▸ hu', hui, rfl⟩
  rintro _ ⟨x, hx, hxi, rfl⟩
  obtain ⟨β, x', hx', hxe⟩ := exists_smul_add_of_mem_spanOfFirst_succ Ψ h l hx
  by_cases hβα : ‖β‖ ≤ ‖α‖
  · have hc : ‖β / α‖ ≤ 1 := by
      rw [norm_div]
      exact div_le_one_of_le₀ hβα (norm_nonneg _)
    have hmem : x - (β / α) • u ∈ spanOfFirst Ψ h l := by
      have : x - (β / α) • u = x' - (β / α) • u' := by
        rw [hxe, hue, smul_add, smul_smul, div_mul_cancel₀ _ hα]; abel
      rw [this]
      exact Submodule.sub_mem _ hx' (Submodule.smul_mem _ _ hu')
    have hint : CoeffsNormLeOne (x - (β / α) • u) := coeffsNormLeOne_sub hxi (coeffsNormLeOne_smul hc hui)
    have hw : reduction (x - (β / α) • u) ∈ reductionOfSpanOfFirst Ψ h l := ⟨_, hmem, hint, rfl⟩
    rw [reduction_sub hxi (coeffsNormLeOne_smul hc hui), reduction_smul hc hui] at hw
    have : reduction x = (reduction x - IsLocalRing.residue (normValuationSubring P) ⟨β / α, mem_normValuationSubring_iff.2 hc⟩ • reduction u) +
        IsLocalRing.residue (normValuationSubring P) ⟨β / α, mem_normValuationSubring_iff.2 hc⟩ • reduction u := by abel
    rw [this]
    exact Submodule.add_mem_sup hw (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · exfalso
    push Not at hβα
    have hβ : β ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hβα
      exact absurd hβα (not_lt.2 (norm_nonneg _))
    have hc : ‖α / β‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) hβα)).2 hβα
    have hmem : u - (α / β) • x ∈ spanOfFirst Ψ h l := by
      have : u - (α / β) • x = u' - (α / β) • x' := by
        rw [hxe, hue, smul_add, smul_smul, div_mul_cancel₀ _ hβ]; abel
      rw [this]
      exact Submodule.sub_mem _ hu' (Submodule.smul_mem _ _ hx')
    have hint : CoeffsNormLeOne (u - (α / β) • x) := coeffsNormLeOne_sub hui (coeffsNormLeOne_smul hc.le hxi)
    have hw : reduction (u - (α / β) • x) ∈ reductionOfSpanOfFirst Ψ h l := ⟨_, hmem, hint, rfl⟩
    rw [reduction_sub hui (coeffsNormLeOne_smul hc.le hxi), reduction_smul hc.le hxi] at hw
    have h0 : IsLocalRing.residue (normValuationSubring P) ⟨α / β, mem_normValuationSubring_iff.2 hc.le⟩ = 0 :=
      (residue_eq_zero_iff_norm_lt_one _).2 hc
    rw [h0, zero_smul, sub_zero] at hw
    exact hnot hw

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

lemma automorphismAction_zero (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g) :
    automorphismAction Ψ g (0 : MvPowerSeries (Fin m) P) = 0 := by
  have := automorphismAction_smul hb hg 0 (Submodule.zero_mem (tensorSpan Ψ))
  simpa using this

lemma automorphismAction_mem_spanOfFirst (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g) (h : ℕ → L) (l : ℕ)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ spanOfFirst Ψ h l) : automorphismAction Ψ g x ∈ spanOfFirst Ψ h l := by
  induction hx using Submodule.span_induction with
  | mem x hx0 =>
    obtain ⟨i, hi, rfl⟩ := hx0
    rw [automorphismAction_image_eq_self hb hg]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  | zero =>
    rw [automorphismAction_zero hb hg]
    exact Submodule.zero_mem _
  | add x y hx hy h1 h2 =>
    rw [automorphismAction_add hb hg (spanOfFirst_le_tensorSpan Ψ h l hx) (spanOfFirst_le_tensorSpan Ψ h l hy)]
    exact Submodule.add_mem _ h1 h2
  | smul c x hx h1 =>
    rw [automorphismAction_smul hb hg c (spanOfFirst_le_tensorSpan Ψ h l hx)]
    exact Submodule.smul_mem _ _ h1

lemma reducedAction_sub_mem_reductionOfSpanOfFirst (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {g : P ≃ₐ[k] P} (hG : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g)
    (hg : PreservesSupNorm Ψ g) (h : ℕ → L) (l : ℕ) {w : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)}
    (hw : w ∈ reductionOfSpanOfFirst Ψ h (l + 1)) : reducedAction Ψ g w - w ∈ reductionOfSpanOfFirst Ψ h l := by
  obtain ⟨x, hx, hxi, rfl⟩ := hw
  have hxs := spanOfFirst_le_tensorSpan Ψ h (l + 1) hx
  rw [reducedAction_reduction hb hAtt hg hxs hxi]
  obtain ⟨β, x', hx', hxe⟩ := exists_smul_add_of_mem_spanOfFirst_succ Ψ h l hx
  have hxs' := spanOfFirst_le_tensorSpan Ψ h l hx'
  have hact : automorphismAction Ψ g x = g β • Ψ (h l) + automorphismAction Ψ g x' := by
    rw [hxe, automorphismAction_add hb hg (Submodule.smul_mem _ _ (apply_mem_tensorSpan Ψ _)) hxs', automorphismAction_smul hb hg _
      (apply_mem_tensorSpan Ψ _), automorphismAction_image_eq_self hb hg]
  have hai := coeffsNormLeOne_automorphismAction hb hg hxs hxi
  by_cases hβ : β = 0
  · have hxx : x = x' := by rw [hxe, hβ, zero_smul, zero_add]
    refine ⟨automorphismAction Ψ g x - x, ?_, coeffsNormLeOne_sub hai hxi, reduction_sub hai hxi⟩
    rw [hxx]
    exact Submodule.sub_mem _ (automorphismAction_mem_spanOfFirst hb hg h l hx') hx'
  · set ε := (g β - β) / β with hε
    have hεn : ‖ε‖ < 1 := by
      rw [hε, norm_div]
      exact (div_lt_one (norm_pos_iff.2 hβ)).2 (hG β hβ)
    have heq : automorphismAction Ψ g x - x - ε • x = automorphismAction Ψ g x' - x' - ε • x' := by
      rw [hact, hxe, smul_add, smul_smul, hε, div_mul_cancel₀ _ hβ, sub_smul]; abel
    have hmem : automorphismAction Ψ g x - x - ε • x ∈ spanOfFirst Ψ h l := by
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (automorphismAction_mem_spanOfFirst hb hg h l hx') hx')
        (Submodule.smul_mem _ _ hx')
    have hint : CoeffsNormLeOne (automorphismAction Ψ g x - x - ε • x) := coeffsNormLeOne_sub (coeffsNormLeOne_sub hai hxi) (coeffsNormLeOne_smul hεn.le hxi)
    refine ⟨_, hmem, hint, ?_⟩
    rw [reduction_sub (coeffsNormLeOne_sub hai hxi) (coeffsNormLeOne_smul hεn.le hxi), reduction_smul hεn.le hxi,
      (residue_eq_zero_iff_norm_lt_one _).2 hεn, zero_smul, sub_zero, reduction_sub hai hxi]

lemma Iio_succ_eq_insert (l : ℕ) : Set.Iio (l + 1) = insert l (Set.Iio l) := by
  ext i
  simp [Nat.lt_succ_iff_lt_or_eq, or_comm]

lemma exists_flag_reductionOfSpanOfFirst (h : ℕ → L) :
    ∃ a : ℕ → MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P), (∀ l, reductionOfSpanOfFirst Ψ h l = Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio l)) ∧
      ∀ s, a s ∈ reductionOfSpanOfFirst Ψ h (s + 1) := by
  choose a ha hle using exists_reductionOfSpanOfFirst_succ_le_sup_span Ψ h
  refine ⟨a, fun l => ?_, ha⟩
  induction l with
  | zero =>
    rw [reductionOfSpanOfFirst_zero]
    symm
    have e : a '' Set.Iio 0 = ∅ := by ext; simp
    rw [e, Submodule.span_empty]
  | succ l ih =>
    apply le_antisymm
    · refine (hle l).trans ?_
      rw [ih, Iio_succ_eq_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
    · rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      exact reductionOfSpanOfFirst_mono Ψ h (Nat.succ_le_of_lt hs) (ha s)

lemma reducedAction_sub_mem_span_flag (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {g : P ≃ₐ[k] P} (hG : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g)
    (hg : PreservesSupNorm Ψ g) (h : ℕ → L) (a : ℕ → MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hW : ∀ l, reductionOfSpanOfFirst Ψ h l = Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio l)) (ha : ∀ s, a s ∈ reductionOfSpanOfFirst Ψ h (s + 1))
    (s : ℕ) : reducedAction Ψ g (a s) - a s ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio s) := by
  rw [← hW]
  exact reducedAction_sub_mem_reductionOfSpanOfFirst hb hAtt hG hg h s (ha s)

end

end Desingularization.SemistableReduction.UniversalPolydiscs.ReducedAutomorphismAction
