import Desingularization.LogResolution.IsometricExtensions.FractionRingHom
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ} (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

def spanBelow (h : ℕ → L) (l : ℕ) : Submodule P (MvPowerSeries (Fin m) P) :=
  Submodule.span P ((fun i => Ψ (h i)) '' Set.Iio l)

noncomputable def reductionSpanBelow (h : ℕ → L) (l : ℕ) : Submodule (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) where
  carrier := {a | ∃ x ∈ spanBelow Ψ h l, CoeffNormLeOne x ∧ reduction x = a}
  add_mem' := by
    rintro _ _ ⟨x, hx, hxi, rfl⟩ ⟨y, hy, hyi, rfl⟩
    exact ⟨x + y, Submodule.add_mem _ hx hy, coeffNormLeOne_add hxi hyi, reduction_add hxi hyi⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, fun I => by simp, reduction_zero⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, hxi, rfl⟩
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    have hc : ‖(c0 : P)‖ ≤ 1 := mem_normValuationSubring.1 c0.2
    exact ⟨(c0 : P) • x, Submodule.smul_mem _ _ hx, coeffNormLeOne_smul hc hxi, reduction_smul hc hxi⟩

lemma spanBelow_le_spanRange (h : ℕ → L) (l : ℕ) : spanBelow Ψ h l ≤ spanRange Ψ :=
  Submodule.span_mono (by rintro _ ⟨i, _, rfl⟩; exact ⟨h i, rfl⟩)

lemma spanBelow_mono (h : ℕ → L) {l l' : ℕ} (hl : l ≤ l') : spanBelow Ψ h l ≤ spanBelow Ψ h l' :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hl))

lemma reductionSpanBelow_mono (h : ℕ → L) {l l' : ℕ} (hl : l ≤ l') : reductionSpanBelow Ψ h l ≤ reductionSpanBelow Ψ h l' := by
  rintro _ ⟨x, hx, hxi, rfl⟩
  exact ⟨x, spanBelow_mono Ψ h hl hx, hxi, rfl⟩

lemma mem_reducedSpanSubalgebra_of_mem_reductionSpanBelow (h : ℕ → L) (l : ℕ) {a : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ reductionSpanBelow Ψ h l) :
    a ∈ reducedSpanSubalgebra Ψ := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha
  exact ⟨x, spanBelow_le_spanRange Ψ h l hx, hxi, rfl⟩

lemma reductionSpanBelow_zero (h : ℕ → L) : reductionSpanBelow Ψ h 0 = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨x, hx, _, rfl⟩
  have : x = 0 := by
    have e : (fun i => Ψ (h i)) '' Set.Iio 0 = ∅ := by ext; simp
    rw [spanBelow, e, Submodule.span_empty, Submodule.mem_bot] at hx
    exact hx
  rw [this, reduction_zero]
  exact Submodule.zero_mem _

lemma exists_eq_smul_add_of_mem_spanBelow_succ (h : ℕ → L) (l : ℕ) {x : MvPowerSeries (Fin m) P} (hx : x ∈ spanBelow Ψ h (l + 1)) :
    ∃ β : P, ∃ x' ∈ spanBelow Ψ h l, x = β • Ψ (h l) + x' := by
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
  rw [spanBelow, e, Submodule.mem_span_insert] at hx
  obtain ⟨β, x', hx', rfl⟩ := hx
  exact ⟨β, x', hx', rfl⟩

lemma exists_reductionSpanBelow_succ_le_sup_span (h : ℕ → L) (l : ℕ) :
    ∃ a ∈ reductionSpanBelow Ψ h (l + 1), reductionSpanBelow Ψ h (l + 1) ≤ reductionSpanBelow Ψ h l ⊔ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) {a} := by
  by_cases hsub : reductionSpanBelow Ψ h (l + 1) ≤ reductionSpanBelow Ψ h l
  · exact ⟨0, Submodule.zero_mem _, hsub.trans le_sup_left⟩
  rw [SetLike.not_le_iff_exists] at hsub
  obtain ⟨_, ⟨u, hu, hui, rfl⟩, hnot⟩ := hsub
  refine ⟨reduction u, ⟨u, hu, hui, rfl⟩, ?_⟩
  obtain ⟨α, u', hu', hue⟩ := exists_eq_smul_add_of_mem_spanBelow_succ Ψ h l hu
  have hα : α ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hue
    exact hnot ⟨u, hue ▸ hu', hui, rfl⟩
  rintro _ ⟨x, hx, hxi, rfl⟩
  obtain ⟨β, x', hx', hxe⟩ := exists_eq_smul_add_of_mem_spanBelow_succ Ψ h l hx
  by_cases hβα : ‖β‖ ≤ ‖α‖
  · have hc : ‖β / α‖ ≤ 1 := by
      rw [norm_div]
      exact div_le_one_of_le₀ hβα (norm_nonneg _)
    have hmem : x - (β / α) • u ∈ spanBelow Ψ h l := by
      have : x - (β / α) • u = x' - (β / α) • u' := by
        rw [hxe, hue, smul_add, smul_smul, div_mul_cancel₀ _ hα]; abel
      rw [this]
      exact Submodule.sub_mem _ hx' (Submodule.smul_mem _ _ hu')
    have hint : CoeffNormLeOne (x - (β / α) • u) := coeffNormLeOne_sub hxi (coeffNormLeOne_smul hc hui)
    have hw : reduction (x - (β / α) • u) ∈ reductionSpanBelow Ψ h l := ⟨_, hmem, hint, rfl⟩
    rw [reduction_sub hxi (coeffNormLeOne_smul hc hui), reduction_smul hc hui] at hw
    have : reduction x = (reduction x - IsLocalRing.residue (normValuationSubring P) ⟨β / α, mem_normValuationSubring.2 hc⟩ • reduction u) +
        IsLocalRing.residue (normValuationSubring P) ⟨β / α, mem_normValuationSubring.2 hc⟩ • reduction u := by abel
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
    have hmem : u - (α / β) • x ∈ spanBelow Ψ h l := by
      have : u - (α / β) • x = u' - (α / β) • x' := by
        rw [hxe, hue, smul_add, smul_smul, div_mul_cancel₀ _ hβ]; abel
      rw [this]
      exact Submodule.sub_mem _ hu' (Submodule.smul_mem _ _ hx')
    have hint : CoeffNormLeOne (u - (α / β) • x) := coeffNormLeOne_sub hui (coeffNormLeOne_smul hc.le hxi)
    have hw : reduction (u - (α / β) • x) ∈ reductionSpanBelow Ψ h l := ⟨_, hmem, hint, rfl⟩
    rw [reduction_sub hui (coeffNormLeOne_smul hc.le hxi), reduction_smul hc.le hxi] at hw
    have h0 : IsLocalRing.residue (normValuationSubring P) ⟨α / β, mem_normValuationSubring.2 hc.le⟩ = 0 :=
      (residue_eq_zero_iff_norm_lt_one _).2 hc
    rw [h0, zero_smul, sub_zero] at hw
    exact hnot hw

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

lemma spanAction_zero (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g) :
    spanAction Ψ g (0 : MvPowerSeries (Fin m) P) = 0 := by
  have := spanAction_smul hb hg 0 (Submodule.zero_mem (spanRange Ψ))
  simpa using this

lemma spanAction_mem_spanBelow (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) {g : P ≃ₐ[k] P} (hg : PreservesSupNorm Ψ g) (h : ℕ → L) (l : ℕ)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ spanBelow Ψ h l) : spanAction Ψ g x ∈ spanBelow Ψ h l := by
  induction hx using Submodule.span_induction with
  | mem x hx0 =>
    obtain ⟨i, hi, rfl⟩ := hx0
    rw [spanAction_apply_generator hb hg]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  | zero =>
    rw [spanAction_zero hb hg]
    exact Submodule.zero_mem _
  | add x y hx hy h1 h2 =>
    rw [spanAction_add hb hg (spanBelow_le_spanRange Ψ h l hx) (spanBelow_le_spanRange Ψ h l hy)]
    exact Submodule.add_mem _ h1 h2
  | smul c x hx h1 =>
    rw [spanAction_smul hb hg c (spanBelow_le_spanRange Ψ h l hx)]
    exact Submodule.smul_mem _ _ h1

lemma reductionAction_sub_self_mem_reductionSpanBelow (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {g : P ≃ₐ[k] P} (hG : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g)
    (hg : PreservesSupNorm Ψ g) (h : ℕ → L) (l : ℕ) {w : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)}
    (hw : w ∈ reductionSpanBelow Ψ h (l + 1)) : reductionAction Ψ g w - w ∈ reductionSpanBelow Ψ h l := by
  obtain ⟨x, hx, hxi, rfl⟩ := hw
  have hxs := spanBelow_le_spanRange Ψ h (l + 1) hx
  rw [reductionAction_reduction hb hAtt hg hxs hxi]
  obtain ⟨β, x', hx', hxe⟩ := exists_eq_smul_add_of_mem_spanBelow_succ Ψ h l hx
  have hxs' := spanBelow_le_spanRange Ψ h l hx'
  have hact : spanAction Ψ g x = g β • Ψ (h l) + spanAction Ψ g x' := by
    rw [hxe, spanAction_add hb hg (Submodule.smul_mem _ _ (mem_spanRange Ψ _)) hxs', spanAction_smul hb hg _
      (mem_spanRange Ψ _), spanAction_apply_generator hb hg]
  have hai := coeffNormLeOne_spanAction hb hg hxs hxi
  by_cases hβ : β = 0
  · have hxx : x = x' := by rw [hxe, hβ, zero_smul, zero_add]
    refine ⟨spanAction Ψ g x - x, ?_, coeffNormLeOne_sub hai hxi, reduction_sub hai hxi⟩
    rw [hxx]
    exact Submodule.sub_mem _ (spanAction_mem_spanBelow hb hg h l hx') hx'
  · set ε := (g β - β) / β with hε
    have hεn : ‖ε‖ < 1 := by
      rw [hε, norm_div]
      exact (div_lt_one (norm_pos_iff.2 hβ)).2 (hG β hβ)
    have heq : spanAction Ψ g x - x - ε • x = spanAction Ψ g x' - x' - ε • x' := by
      rw [hact, hxe, smul_add, smul_smul, hε, div_mul_cancel₀ _ hβ, sub_smul]; abel
    have hmem : spanAction Ψ g x - x - ε • x ∈ spanBelow Ψ h l := by
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (spanAction_mem_spanBelow hb hg h l hx') hx')
        (Submodule.smul_mem _ _ hx')
    have hint : CoeffNormLeOne (spanAction Ψ g x - x - ε • x) := coeffNormLeOne_sub (coeffNormLeOne_sub hai hxi) (coeffNormLeOne_smul hεn.le hxi)
    refine ⟨_, hmem, hint, ?_⟩
    rw [reduction_sub (coeffNormLeOne_sub hai hxi) (coeffNormLeOne_smul hεn.le hxi), reduction_smul hεn.le hxi,
      (residue_eq_zero_iff_norm_lt_one _).2 hεn, zero_smul, sub_zero, reduction_sub hai hxi]

lemma Iio_succ_eq_insert (l : ℕ) : Set.Iio (l + 1) = insert l (Set.Iio l) := by
  ext i
  simp [Nat.lt_succ_iff_lt_or_eq, or_comm]

lemma exists_reductionSpanBelow_eq_span_image_Iio (h : ℕ → L) :
    ∃ a : ℕ → MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P), (∀ l, reductionSpanBelow Ψ h l = Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio l)) ∧
      ∀ s, a s ∈ reductionSpanBelow Ψ h (s + 1) := by
  choose a ha hle using exists_reductionSpanBelow_succ_le_sup_span Ψ h
  refine ⟨a, fun l => ?_, ha⟩
  induction l with
  | zero =>
    rw [reductionSpanBelow_zero]
    symm
    have e : a '' Set.Iio 0 = ∅ := by ext; simp
    rw [e, Submodule.span_empty]
  | succ l ih =>
    apply le_antisymm
    · refine (hle l).trans ?_
      rw [ih, Iio_succ_eq_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
    · rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      exact reductionSpanBelow_mono Ψ h (Nat.succ_le_of_lt hs) (ha s)

lemma reductionAction_sub_self_mem_span_Iio (hb : ∀ h, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ h)) (hAtt : SupNormAttained Ψ) {g : P ≃ₐ[k] P} (hG : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g)
    (hg : PreservesSupNorm Ψ g) (h : ℕ → L) (a : ℕ → MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hW : ∀ l, reductionSpanBelow Ψ h l = Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio l)) (ha : ∀ s, a s ∈ reductionSpanBelow Ψ h (s + 1))
    (s : ℕ) : reductionAction Ψ g (a s) - a s ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (a '' Set.Iio s) := by
  rw [← hW]
  exact reductionAction_sub_self_mem_reductionSpanBelow hb hAtt hG hg h s (ha s)

end

end Desingularization.LogResolution.FiberSystems.ReductionSpanFiltration
