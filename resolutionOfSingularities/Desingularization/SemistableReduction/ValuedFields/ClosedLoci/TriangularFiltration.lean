import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FractionRepresentative
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ} (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

def fieldValuation (h : ℕ → L) (l : ℕ) : Submodule P (MvPowerSeries (Fin m) P) :=
  Submodule.span P ((fun i => Ψ (h i)) '' Set.Iio l)

noncomputable def fieldWeight (h : ℕ → L) (l : ℕ) : Submodule (residue P) (MvPowerSeries (Fin m) (residue P)) where
  carrier := {a | ∃ x ∈ fieldValuation Ψ h l, IntegralityCondition x ∧ reduction x = a}
  add_mem' := by
    rintro _ _ ⟨x, hx, hxi, rfl⟩ ⟨y, hy, hyi, rfl⟩
    exact ⟨x + y, Submodule.add_mem _ hx hy, isIntegral_add hxi hyi, reduction_add hxi hyi⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, fun I => by simp, reduction_zero⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, hxi, rfl⟩
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    have hc : ‖(c0 : P)‖ ≤ 1 := mem_valuationRing.1 c0.2
    exact ⟨(c0 : P) • x, Submodule.smul_mem _ _ hx, isIntegral_smul hc hxi, reduction_smul hc hxi⟩

lemma filtration_le_span (h : ℕ → L) (l : ℕ) : fieldValuation Ψ h l ≤ specialization Ψ :=
  Submodule.span_mono (by rintro _ ⟨i, _, rfl⟩; exact ⟨h i, rfl⟩)

lemma filtration_mono (h : ℕ → L) {l l' : ℕ} (hl : l ≤ l') : fieldValuation Ψ h l ≤ fieldValuation Ψ h l' :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hl))

lemma subfiltration_mono (h : ℕ → L) {l l' : ℕ} (hl : l ≤ l') : fieldWeight Ψ h l ≤ fieldWeight Ψ h l' := by
  rintro _ ⟨x, hx, hxi, rfl⟩; exact ⟨x, filtration_mono Ψ h hl hx, hxi, rfl⟩

lemma subfiltration_le (h : ℕ → L) (l : ℕ) {a : MvPowerSeries (Fin m) (residue P)} (ha : a ∈ fieldWeight Ψ h l) :
    a ∈ AdmissibleSet Ψ := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha; exact ⟨x, filtration_le_span Ψ h l hx, hxi, rfl⟩

lemma subfiltration_zero (h : ℕ → L) : fieldWeight Ψ h 0 = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨x, hx, _, rfl⟩
  have : x = 0 := by
    have e : (fun i => Ψ (h i)) '' Set.Iio 0 = ∅ := by ext; simp
    rw [fieldValuation, e, Submodule.span_empty, Submodule.mem_bot] at hx; exact hx
  rw [this, reduction_zero]; exact Submodule.zero_mem _

lemma filtration_succ (h : ℕ → L) (l : ℕ) {x : MvPowerSeries (Fin m) P} (hx : x ∈ fieldValuation Ψ h (l + 1)) :
    ∃ β : P, ∃ x' ∈ fieldValuation Ψ h l, x = β • Ψ (h l) + x' := by
  have e : (fun i => Ψ (h i)) '' Set.Iio (l + 1) =
      insert (Ψ (h l)) ((fun i => Ψ (h i)) '' Set.Iio l) := by
    ext z; simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact Or.inr ⟨i, hi, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨l, Nat.lt_succ_self l, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
  rw [fieldValuation, e, Submodule.mem_span_insert] at hx
  obtain ⟨β, x', hx', rfl⟩ := hx
  exact ⟨β, x', hx', rfl⟩

lemma subfiltration_succ (h : ℕ → L) (l : ℕ) :
    ∃ a ∈ fieldWeight Ψ h (l + 1), fieldWeight Ψ h (l + 1) ≤ fieldWeight Ψ h l ⊔ Submodule.span (residue P) {a} := by
  by_cases hsub : fieldWeight Ψ h (l + 1) ≤ fieldWeight Ψ h l
  · exact ⟨0, Submodule.zero_mem _, hsub.trans le_sup_left⟩
  rw [SetLike.not_le_iff_exists] at hsub
  obtain ⟨_, ⟨u, hu, hui, rfl⟩, hnot⟩ := hsub
  refine ⟨reduction u, ⟨u, hu, hui, rfl⟩, ?_⟩
  obtain ⟨α, u', hu', hue⟩ := filtration_succ Ψ h l hu
  have hα : α ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hue
    exact hnot ⟨u, hue ▸ hu', hui, rfl⟩
  rintro _ ⟨x, hx, hxi, rfl⟩
  obtain ⟨β, x', hx', hxe⟩ := filtration_succ Ψ h l hx
  by_cases hβα : ‖β‖ ≤ ‖α‖
  · have hc : ‖β / α‖ ≤ 1 := by
      rw [norm_div]; exact div_le_one_of_le₀ hβα (norm_nonneg _)
    have hmem : x - (β / α) • u ∈ fieldValuation Ψ h l := by
      have : x - (β / α) • u = x' - (β / α) • u' := by
        rw [hxe, hue, smul_add, smul_smul, div_mul_cancel₀ _ hα]; abel
      rw [this]; exact Submodule.sub_mem _ hx' (Submodule.smul_mem _ _ hu')
    have hint : IntegralityCondition (x - (β / α) • u) := isIntegral_sub hxi (isIntegral_smul hc hui)
    have hw : reduction (x - (β / α) • u) ∈ fieldWeight Ψ h l := ⟨_, hmem, hint, rfl⟩
    rw [reduction_sub hxi (isIntegral_smul hc hui), reduction_smul hc hui] at hw
    have : reduction x = (reduction x - IsLocalRing.residue (divisorRing P) ⟨β / α, mem_valuationRing.2 hc⟩ • reduction u) +
        IsLocalRing.residue (divisorRing P) ⟨β / α, mem_valuationRing.2 hc⟩ • reduction u := by abel
    rw [this]
    exact Submodule.add_mem_sup hw (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · exfalso
    push Not at hβα
    have hβ : β ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hβα; exact absurd hβα (not_lt.2 (norm_nonneg _))
    have hc : ‖α / β‖ < 1 := by
      rw [norm_div]; exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) hβα)).2 hβα
    have hmem : u - (α / β) • x ∈ fieldValuation Ψ h l := by
      have : u - (α / β) • x = u' - (α / β) • x' := by
        rw [hxe, hue, smul_add, smul_smul, div_mul_cancel₀ _ hβ]; abel
      rw [this]; exact Submodule.sub_mem _ hu' (Submodule.smul_mem _ _ hx')
    have hint : IntegralityCondition (u - (α / β) • x) := isIntegral_sub hui (isIntegral_smul hc.le hxi)
    have hw : reduction (u - (α / β) • x) ∈ fieldWeight Ψ h l := ⟨_, hmem, hint, rfl⟩
    rw [reduction_sub hui (isIntegral_smul hc.le hxi), reduction_smul hc.le hxi] at hw
    have h0 : IsLocalRing.residue (divisorRing P) ⟨α / β, mem_valuationRing.2 hc.le⟩ = 0 :=
      (residue_eq_zero_iff _).2 hc
    rw [h0, zero_smul, sub_zero] at hw
    exact hnot hw

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

lemma action_apply_zero (hb : ∀ h, IsBounded (Ψ h)) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g) :
    action Ψ g (0 : MvPowerSeries (Fin m) P) = 0 := by
  have := act_smul hb hg 0 (Submodule.zero_mem (specialization Ψ)); simpa using this

lemma smul_mem_filtration (hb : ∀ h, IsBounded (Ψ h)) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g) (h : ℕ → L) (l : ℕ)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ fieldValuation Ψ h l) : action Ψ g x ∈ fieldValuation Ψ h l := by
  induction hx using Submodule.span_induction with
  | mem x hx0 =>
    obtain ⟨i, hi, rfl⟩ := hx0
    rw [act_psi hb hg]; exact Submodule.subset_span ⟨i, hi, rfl⟩
  | zero => rw [action_apply_zero hb hg]; exact Submodule.zero_mem _
  | add x y hx hy h1 h2 =>
    rw [act_add hb hg (filtration_le_span Ψ h l hx) (filtration_le_span Ψ h l hy)]; exact Submodule.add_mem _ h1 h2
  | smul c x hx h1 =>
    rw [act_smul hb hg c (filtration_le_span Ψ h l hx)]; exact Submodule.smul_mem _ _ h1

lemma subfiltration_triangular (hb : ∀ h, IsBounded (Ψ h)) (hAtt : IsAttracting Ψ) {g : P ≃ₐ[k] P} (hG : MemValueGroup g)
    (hg : SeriesPresentation Ψ g) (h : ℕ → L) (l : ℕ) {w : MvPowerSeries (Fin m) (residue P)}
    (hw : w ∈ fieldWeight Ψ h (l + 1)) : ActionData Ψ g w - w ∈ fieldWeight Ψ h l := by
  obtain ⟨x, hx, hxi, rfl⟩ := hw
  have hxs := filtration_le_span Ψ h (l + 1) hx
  rw [residueAct_reduction hb hAtt hg hxs hxi]
  obtain ⟨β, x', hx', hxe⟩ := filtration_succ Ψ h l hx
  have hxs' := filtration_le_span Ψ h l hx'
  have hact : action Ψ g x = g β • Ψ (h l) + action Ψ g x' := by
    rw [hxe, act_add hb hg (Submodule.smul_mem _ _ (psi_mem Ψ _)) hxs', act_smul hb hg _
      (psi_mem Ψ _), act_psi hb hg]
  have hai := isIntegral_act hb hg hxs hxi
  by_cases hβ : β = 0
  · have hxx : x = x' := by rw [hxe, hβ, zero_smul, zero_add]
    refine ⟨action Ψ g x - x, ?_, isIntegral_sub hai hxi, reduction_sub hai hxi⟩
    rw [hxx]; exact Submodule.sub_mem _ (smul_mem_filtration hb hg h l hx') hx'
  · set ε := (g β - β) / β with hε
    have hεn : ‖ε‖ < 1 := by
      rw [hε, norm_div]; exact (div_lt_one (norm_pos_iff.2 hβ)).2 (hG β hβ)
    have heq : action Ψ g x - x - ε • x = action Ψ g x' - x' - ε • x' := by
      rw [hact, hxe, smul_add, smul_smul, hε, div_mul_cancel₀ _ hβ, sub_smul]; abel
    have hmem : action Ψ g x - x - ε • x ∈ fieldValuation Ψ h l := by
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (smul_mem_filtration hb hg h l hx') hx')
        (Submodule.smul_mem _ _ hx')
    have hint : IntegralityCondition (action Ψ g x - x - ε • x) :=
      isIntegral_sub (isIntegral_sub hai hxi) (isIntegral_smul hεn.le hxi)
    refine ⟨_, hmem, hint, ?_⟩
    rw [reduction_sub (isIntegral_sub hai hxi) (isIntegral_smul hεn.le hxi), reduction_smul hεn.le hxi,
      (residue_eq_zero_iff _).2 hεn, zero_smul, sub_zero, reduction_sub hai hxi]

lemma Iio_succ_eq_insert (l : ℕ) : Set.Iio (l + 1) = insert l (Set.Iio l) := by
  ext i; simp [Nat.lt_succ_iff_lt_or_eq, or_comm]

lemma exists_flag (h : ℕ → L) :
    ∃ a : ℕ → MvPowerSeries (Fin m) (residue P), (∀ l, fieldWeight Ψ h l = Submodule.span (residue P) (a '' Set.Iio l)) ∧
      ∀ s, a s ∈ fieldWeight Ψ h (s + 1) := by
  choose a ha hle using subfiltration_succ Ψ h
  refine ⟨a, fun l => ?_, ha⟩
  induction l with
  | zero =>
    rw [subfiltration_zero]; symm
    have e : a '' Set.Iio 0 = ∅ := by ext; simp
    rw [e, Submodule.span_empty]
  | succ l ih =>
    apply le_antisymm
    · refine (hle l).trans ?_
      rw [ih, Iio_succ_eq_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
    · rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      exact subfiltration_mono Ψ h (Nat.succ_le_of_lt hs) (ha s)

lemma flag_triangular (hb : ∀ h, IsBounded (Ψ h)) (hAtt : IsAttracting Ψ) {g : P ≃ₐ[k] P} (hG : MemValueGroup g)
    (hg : SeriesPresentation Ψ g) (h : ℕ → L) (a : ℕ → MvPowerSeries (Fin m) (residue P))
    (hW : ∀ l, fieldWeight Ψ h l = Submodule.span (residue P) (a '' Set.Iio l)) (ha : ∀ s, a s ∈ fieldWeight Ψ h (s + 1))
    (s : ℕ) : ActionData Ψ g (a s) - a s ∈ Submodule.span (residue P) (a '' Set.Iio s) := by
  rw [← hW]; exact subfiltration_triangular hb hAtt hG hg h s (ha s)

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration
