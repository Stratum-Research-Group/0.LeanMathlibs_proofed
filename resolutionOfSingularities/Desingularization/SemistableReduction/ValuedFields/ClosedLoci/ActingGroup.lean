import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.IntegralReduction
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

lemma norm_generator {g : P ≃ₐ[k] P} (hG : MemValueGroup g) (a : P) : ‖g a‖ = ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h1 := hG a ha
  apply le_antisymm
  · calc ‖g a‖ = ‖(g a - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ max ‖g a - a‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = ‖a‖ := max_eq_right h1.le
  · by_contra hlt; push Not at hlt
    have : ‖a‖ ≤ max ‖a - g a‖ ‖g a‖ := by
      calc ‖a‖ = ‖(a - g a) + g a‖ := by rw [sub_add_cancel]
        _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
    rw [norm_sub_rev] at this
    rcases le_max_iff.1 this with h | h <;> linarith

lemma one_mem_group : MemValueGroup (1 : P ≃ₐ[k] P) := fun a ha => by simpa using norm_pos_iff.2 ha

lemma mul_mem_group {g₁ g₂ : P ≃ₐ[k] P} (h₁ : MemValueGroup g₁) (h₂ : MemValueGroup g₂) : MemValueGroup (g₁ * g₂) := by
  intro a ha
  have hb : g₂ a ≠ 0 := by rwa [Ne, map_eq_zero_iff _ g₂.injective]
  have e1 := h₁ (g₂ a) hb
  rw [norm_generator h₂] at e1
  calc ‖(g₁ * g₂) a - a‖ = ‖(g₁ (g₂ a) - g₂ a) + (g₂ a - a)‖ := by
        rw [AlgEquiv.mul_apply]; ring_nf
    _ ≤ max ‖g₁ (g₂ a) - g₂ a‖ ‖g₂ a - a‖ := IsUltrametricDist.norm_add_le_max _ _
    _ < ‖a‖ := max_lt e1 (h₂ a ha)

lemma inv_mem_group {g : P ≃ₐ[k] P} (hG : MemValueGroup g) : MemValueGroup g⁻¹ := by
  intro a ha
  have : g⁻¹ a - a = g⁻¹ (a - g a) := by
    rw [map_sub, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  rw [this, AlgEquiv.aut_inv, ← norm_generator hG, AlgEquiv.apply_symm_apply, norm_sub_rev]
  exact hG a ha

lemma residue_generator {g : P ≃ₐ[k] P} (hG : MemValueGroup g) {c : P} (hc : ‖c‖ ≤ 1) :
    IsLocalRing.residue (divisorRing P) ⟨g c, mem_valuationRing.2 (by rw [norm_generator hG]; exact hc)⟩ =
      IsLocalRing.residue (divisorRing P) ⟨c, mem_valuationRing.2 hc⟩ := by
  rw [residue_eq_iff]
  show ‖g c - c‖ < 1
  rcases eq_or_ne c 0 with rfl | h0
  · simp
  · exact lt_of_lt_of_le (hG c h0) hc

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ} (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)

noncomputable def AdmissibleSet : Subalgebra (residue P) (MvPowerSeries (Fin m) (residue P)) where
  carrier := {a | ∃ x ∈ specialization Ψ, IntegralityCondition x ∧ reduction x = a}
  mul_mem' := by
    rintro _ _ ⟨x, hx, hxi, rfl⟩ ⟨y, hy, hyi, rfl⟩
    exact ⟨x * y, mul_mem_span Ψ hx hy, isIntegral_mul hxi hyi, reduction_mul hxi hyi⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, hxi, rfl⟩ ⟨y, hy, hyi, rfl⟩
    exact ⟨x + y, Submodule.add_mem _ hx hy, isIntegral_add hxi hyi, reduction_add hxi hyi⟩
  algebraMap_mem' c := by
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    refine ⟨C (c0 : P), C_mem_span Ψ _, isIntegral_C (mem_valuationRing.1 c0.2), ?_⟩
    rw [reduction_C (mem_valuationRing.1 c0.2), MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]

lemma reduction_mem_stableSet {x : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ) (hxi : IntegralityCondition x) :
    reduction x ∈ AdmissibleSet Ψ := ⟨x, hx, hxi, rfl⟩

variable {Ψ}

lemma isIntegral_act (hb : ∀ h, IsBounded (Ψ h)) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ) (hxi : IntegralityCondition x) : IntegralityCondition (action Ψ g x) := by
  rw [isIntegral_iff_supNorm_le_one (isBounded_of_mem Ψ hb (act_mem x)), supNorm_act hb hg hx]
  exact (isIntegral_iff_supNorm_le_one (isBounded_of_isIntegral hxi)).1 hxi

lemma norm_attained_lt (hAtt : IsAttracting Ψ) {x : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ)
    (h : ∀ I, ‖coeff I x‖ < 1) : supNorm x < 1 := by
  obtain ⟨I, hI⟩ := hAtt x hx; rw [← hI]; exact h I

lemma reduction_act_eq (hb : ∀ h, IsBounded (Ψ h)) (hAtt : IsAttracting Ψ) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g)
    {x y : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ) (hxi : IntegralityCondition x) (hy : y ∈ specialization Ψ) (hyi : IntegralityCondition y)
    (h : reduction x = reduction y) : reduction (action Ψ g x) = reduction (action Ψ g y) := by
  have hxy : x - y ∈ specialization Ψ := Submodule.sub_mem _ hx hy
  have h1 := norm_attained_lt hAtt hxy ((reduction_eq_iff hxi hyi).1 h)
  rw [← supNorm_act hb hg hxy, act_sub hb hg hx hy] at h1
  rw [reduction_eq_iff (isIntegral_act hb hg hx hxi) (isIntegral_act hb hg hy hyi)]
  intro I
  exact lt_of_le_of_lt (norm_coeff_le_supNorm (hasBoundedCoeffs_sub (isBounded_of_mem Ψ hb (act_mem x))
    (isBounded_of_mem Ψ hb (act_mem y))) I) h1

open Classical in
noncomputable def ActionData (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (g : P ≃ₐ[k] P)
    (a : MvPowerSeries (Fin m) (residue P)) : MvPowerSeries (Fin m) (residue P) :=
  if h : ∃ x, x ∈ specialization Ψ ∧ IntegralityCondition x ∧ reduction x = a then reduction (action Ψ g (Classical.choose h)) else 0

lemma residueAct_reduction (hb : ∀ h, IsBounded (Ψ h)) (hAtt : IsAttracting Ψ) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g)
    {x : MvPowerSeries (Fin m) P} (hx : x ∈ specialization Ψ) (hxi : IntegralityCondition x) :
    ActionData Ψ g (reduction x) = reduction (action Ψ g x) := by
  have h : ∃ x', x' ∈ specialization Ψ ∧ IntegralityCondition x' ∧ reduction x' = reduction x := ⟨x, hx, hxi, rfl⟩
  rw [ActionData, dif_pos h]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
  exact reduction_act_eq hb hAtt hg h1 h2 hx hxi h3

lemma residueAct_mem (hb : ∀ h, IsBounded (Ψ h)) (hAtt : IsAttracting Ψ) {g : P ≃ₐ[k] P} (hg : SeriesPresentation Ψ g)
    {a : MvPowerSeries (Fin m) (residue P)} (ha : a ∈ AdmissibleSet Ψ) : ActionData Ψ g a ∈ AdmissibleSet Ψ := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha
  rw [residueAct_reduction hb hAtt hg hx hxi]
  exact reduction_mem_stableSet Ψ (act_mem x) (isIntegral_act hb hg hx hxi)

lemma residueAct_residueAct (hb : ∀ h, IsBounded (Ψ h)) (hAtt : IsAttracting Ψ) {g₁ g₂ : P ≃ₐ[k] P} (h₁ : SeriesPresentation Ψ g₁)
    (h₂ : SeriesPresentation Ψ g₂) {a : MvPowerSeries (Fin m) (residue P)} (ha : a ∈ AdmissibleSet Ψ) :
    ActionData Ψ g₁ (ActionData Ψ g₂ a) = ActionData Ψ (g₁ * g₂) a := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha
  rw [residueAct_reduction hb hAtt h₂ hx hxi, residueAct_reduction hb hAtt h₁ (act_mem x) (isIntegral_act hb h₂ hx hxi),
    residueAct_reduction hb hAtt (preserves_mul h₁ h₂) hx hxi, act_act hb h₁ h₂ hx]

lemma residueAct_one (hb : ∀ h, IsBounded (Ψ h)) (hAtt : IsAttracting Ψ) {a : MvPowerSeries (Fin m) (residue P)}
    (ha : a ∈ AdmissibleSet Ψ) : ActionData Ψ 1 a = a := by
  obtain ⟨x, hx, hxi, rfl⟩ := ha
  rw [residueAct_reduction hb hAtt preserves_one hx hxi, act_one hb hx]

variable (Ψ) in
def ActingGroup : Subgroup (P ≃ₐ[k] P) where
  carrier := {g | MemValueGroup g ∧ SeriesPresentation Ψ g}
  mul_mem' := fun ha hb => ⟨mul_mem_group ha.1 hb.1, preserves_mul ha.2 hb.2⟩
  one_mem' := ⟨one_mem_group, preserves_one⟩
  inv_mem' := fun ha => ⟨inv_mem_group ha.1, preserves_inv ha.2⟩

noncomputable def algebraAction (hb : ∀ h, IsBounded (Ψ h)) (hAtt : IsAttracting Ψ) (g : ActingGroup Ψ) :
    AdmissibleSet Ψ →ₐ[residue P] AdmissibleSet Ψ where
  toFun a := ⟨ActionData Ψ g a, residueAct_mem hb hAtt g.2.2 a.2⟩
  map_one' := by
    apply Subtype.ext
    show ActionData Ψ g 1 = 1
    have h1 : (1 : MvPowerSeries (Fin m) P) = C 1 := by rw [map_one]
    rw [← reduction_one, residueAct_reduction hb hAtt g.2.2 (h1 ▸ C_mem_span Ψ 1) (h1 ▸ isIntegral_C (by simp)), h1,
      act_C hb g.2.2, map_one, map_one, reduction_one]
  map_mul' a b := by
    apply Subtype.ext
    obtain ⟨x, hx, hxi, hxa⟩ := a.2
    obtain ⟨y, hy, hyi, hyb⟩ := b.2
    show ActionData Ψ g ((a : MvPowerSeries (Fin m) (residue P)) * b) = ActionData Ψ g a * ActionData Ψ g b
    rw [← hxa, ← hyb, ← reduction_mul hxi hyi, residueAct_reduction hb hAtt g.2.2 (mul_mem_span Ψ hx hy)
      (isIntegral_mul hxi hyi), residueAct_reduction hb hAtt g.2.2 hx hxi, residueAct_reduction hb hAtt g.2.2 hy hyi,
      act_mul hb g.2.2 hx hy, reduction_mul (isIntegral_act hb g.2.2 hx hxi) (isIntegral_act hb g.2.2 hy hyi)]
  map_zero' := by
    apply Subtype.ext
    show ActionData Ψ g 0 = 0
    have h0 : (0 : MvPowerSeries (Fin m) P) ∈ specialization Ψ := Submodule.zero_mem _
    have h0i : IntegralityCondition (0 : MvPowerSeries (Fin m) P) := fun I => by simp
    rw [← reduction_zero, residueAct_reduction hb hAtt g.2.2 h0 h0i]
    have : action Ψ (g : P ≃ₐ[k] P) 0 = 0 := by
      have := act_smul hb g.2.2 0 h0; simpa using this
    rw [this]
  map_add' a b := by
    apply Subtype.ext
    obtain ⟨x, hx, hxi, hxa⟩ := a.2
    obtain ⟨y, hy, hyi, hyb⟩ := b.2
    show ActionData Ψ g ((a : MvPowerSeries (Fin m) (residue P)) + b) = ActionData Ψ g a + ActionData Ψ g b
    rw [← hxa, ← hyb, ← reduction_add hxi hyi, residueAct_reduction hb hAtt g.2.2 (Submodule.add_mem _ hx hy)
      (isIntegral_add hxi hyi), residueAct_reduction hb hAtt g.2.2 hx hxi, residueAct_reduction hb hAtt g.2.2 hy hyi,
      act_add hb g.2.2 hx hy, reduction_add (isIntegral_act hb g.2.2 hx hxi) (isIntegral_act hb g.2.2 hy hyi)]
  commutes' c := by
    apply Subtype.ext
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    have hc : ‖(c0 : P)‖ ≤ 1 := mem_valuationRing.1 c0.2
    have e : (algebraMap (residue P) (AdmissibleSet Ψ) (IsLocalRing.residue (divisorRing P) c0) :
        MvPowerSeries (Fin m) (residue P)) = reduction (C (c0 : P)) := by
      rw [reduction_C hc]; rfl
    show ActionData Ψ g (algebraMap (residue P) (AdmissibleSet Ψ) (IsLocalRing.residue (divisorRing P) c0)) = _
    rw [e, residueAct_reduction hb hAtt g.2.2 (C_mem_span Ψ _) (isIntegral_C hc), act_C hb g.2.2,
      reduction_C (by rw [norm_generator g.2.1]; exact hc), reduction_C hc, residue_generator g.2.1 hc]

lemma actAlgHom_apply (hb : ∀ h, IsBounded (Ψ h)) (hAtt : IsAttracting Ψ) (g : ActingGroup Ψ) (a : AdmissibleSet Ψ) :
    ((algebraAction hb hAtt g a : AdmissibleSet Ψ) : MvPowerSeries (Fin m) (residue P)) = ActionData Ψ g a := rfl

noncomputable def actionHom (hb : ∀ h, IsBounded (Ψ h)) (hAtt : IsAttracting Ψ) :
    ActingGroup Ψ →* (AdmissibleSet Ψ ≃ₐ[residue P] AdmissibleSet Ψ) where
  toFun g := AlgEquiv.ofAlgHom (algebraAction hb hAtt g) (algebraAction hb hAtt g⁻¹)
    (AlgHom.ext fun a => Subtype.ext (by
      show ActionData Ψ g (ActionData Ψ (g⁻¹ : ActingGroup Ψ) a) = a
      rw [residueAct_residueAct hb hAtt g.2.2 (g⁻¹ : ActingGroup Ψ).2.2 a.2]
      have : ((g : P ≃ₐ[k] P) * ((g⁻¹ : ActingGroup Ψ) : P ≃ₐ[k] P)) = 1 := by
        rw [Subgroup.coe_inv, mul_inv_cancel]
      rw [this, residueAct_one hb hAtt a.2]))
    (AlgHom.ext fun a => Subtype.ext (by
      show ActionData Ψ (g⁻¹ : ActingGroup Ψ) (ActionData Ψ g a) = a
      rw [residueAct_residueAct hb hAtt (g⁻¹ : ActingGroup Ψ).2.2 g.2.2 a.2]
      have : (((g⁻¹ : ActingGroup Ψ) : P ≃ₐ[k] P) * (g : P ≃ₐ[k] P)) = 1 := by
        rw [Subgroup.coe_inv, inv_mul_cancel]
      rw [this, residueAct_one hb hAtt a.2]))
  map_one' := AlgEquiv.ext fun a => Subtype.ext (residueAct_one hb hAtt a.2)
  map_mul' g₁ g₂ := AlgEquiv.ext fun a => Subtype.ext (by
    show ActionData Ψ (g₁ * g₂ : ActingGroup Ψ) a = ActionData Ψ g₁ (ActionData Ψ g₂ a)
    rw [residueAct_residueAct hb hAtt g₁.2.2 g₂.2.2 a.2]; rfl)

lemma actHom_apply (hb : ∀ h, IsBounded (Ψ h)) (hAtt : IsAttracting Ψ) (g : ActingGroup Ψ) (a : AdmissibleSet Ψ) :
    ((actionHom hb hAtt g a : AdmissibleSet Ψ) : MvPowerSeries (Fin m) (residue P)) = ActionData Ψ g a := rfl

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration
