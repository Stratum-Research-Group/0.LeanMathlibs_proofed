import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.StableSpan
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {m : ℕ} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

variable (Ψ) in
noncomputable def algebraOrder : AdmissibleSet Ψ →ₐ[residue P] residue P where
  toFun a := MvPowerSeries.constantCoeff (a : MvPowerSeries (Fin m) (residue P))
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp
  commutes' c := by
    show MvPowerSeries.constantCoeff (algebraMap (residue P) (MvPowerSeries (Fin m) (residue P)) c) = c
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      MvPowerSeries.constantCoeff_C]

lemma action_apply (a : AdmissibleSet Ψ) :
    algebraOrder Ψ a = MvPowerSeries.constantCoeff (a : MvPowerSeries (Fin m) (residue P)) := rfl

lemma dense_range (hb : ∀ h, IsBounded (Ψ h)) (hAtt : IsAttracting Ψ) {B : IntermediateField k L}
    {η : L →ₐ[k] P} (hc : ∀ h, constantCoeff (Ψ h) = η h) (hD : HasDenseOrbit B η Ψ) :
    ∀ f : AdmissibleSet Ψ, (∀ γ ∈ (actionHom hb hAtt).range, algebraOrder Ψ (γ f) = 0) → f = 0 := by
  intro f hf
  by_contra hne
  obtain ⟨x, hx, hxi, hxf⟩ := f.2
  have hred : reduction x ≠ 0 := by
    rw [hxf]; intro h0; exact hne (Subtype.ext h0)
  obtain ⟨I, hI⟩ := reduction_ne_zero hxi hred
  have hsup : supNorm x = 1 := le_antisymm ((isIntegral_iff_supNorm_le_one (isBounded_of_isIntegral hxi)).1 hxi)
    (hI ▸ norm_coeff_le_supNorm (isBounded_of_isIntegral hxi) I)
  obtain ⟨⟨r, c, hh⟩, rfl⟩ := exists_representative Ψ hx
  obtain ⟨g, hg, hgn⟩ := hD r c hh
  let gH : ActingGroup Ψ := ⟨g, hg.1, hg.2.2⟩
  have h0 := hf (actionHom hb hAtt gH⁻¹) ⟨gH⁻¹, rfl⟩
  have hgi : SeriesPresentation Ψ g⁻¹ := preserves_inv hg.2.2
  have e1 : ((actionHom hb hAtt gH⁻¹ f : AdmissibleSet Ψ) : MvPowerSeries (Fin m) (residue P)) =
      reduction (action Ψ g⁻¹ (Representative.val Ψ ⟨r, c, hh⟩)) := by
    rw [actHom_apply, ← hxf]; exact residueAct_reduction hb hAtt hgi hx hxi
  rw [action_apply, e1, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_reduction (isIntegral_act hb hgi hx hxi)] at h0
  revert h0
  rw [imp_false, ← ne_eq, residue_ne_zero_iff]
  show ‖coeff 0 (action Ψ g⁻¹ (Representative.val Ψ ⟨r, c, hh⟩))‖ = 1
  rw [act_representative hb hgi, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, Representative.twist, const_sum hc]
  have e2 : ∑ s, g⁻¹ (c s) * η (hh s) = g⁻¹ (∑ s, c s * g (η (hh s))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  rw [e2, norm_generator (inv_mem_group hg.1), hgn]
  exact hsup

lemma algebraicIndependent_of_valuation_inequality {ξ : Fin m → MvPowerSeries (Fin m) P} (hcw : cellwiseInduction ξ) :
    AlgebraicIndependent P ξ := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro G hG; ext I
  obtain ⟨J, hJ⟩ := hcw.2 G I
  rw [hG, map_zero, norm_zero] at hJ
  simpa using le_antisymm hJ (norm_nonneg _)

lemma exists_bound {B : IntermediateField k L} {η : L →ₐ[k] P} {y : Fin m → L}
    (hcst : ∀ b ∈ B, Ψ b = C (η b)) (hsep : IsRelativelySeparating B y) (hess : Algebra.EssFiniteType B L)
    (ξ : Fin m → MvPowerSeries (Fin m) P) (hξ : ∀ i, ξ i ∈ specialization Ψ) (hcw : cellwiseInduction ξ) :
    ∃ D, ∀ r (z : Fin r → AdmissibleSet Ψ),
      IsIndependentOver (F := residue P) (fun i => (⟨reduction (ξ i), reduction_mem_stableSet Ψ (hξ i) (hcw.1 i)⟩ : AdmissibleSet Ψ)) z →
        r ≤ D := by
  obtain ⟨D, hD⟩ := le_bound hcst hsep hess ξ hξ (algebraicIndependent_of_valuation_inequality hcw)
  refine ⟨D, fun r z hz => ?_⟩
  choose zz hzS hzI hzr using fun i => (z i).2
  apply hD r zz hzS
  apply algebraicIndependent_lift hcw.1 hzI
  have h1 := (valuationIndependent_iff (AdmissibleSet Ψ) _ z).2 hz
  have e : (fun i => reduction (zz i)) = fun i => ((z i : AdmissibleSet Ψ) : MvPowerSeries (Fin m) (residue P)) :=
    funext hzr
  rw [e]; exact h1

variable (Ψ) in
lemma exists_sequence (n : ℕ) (x : Fin n → MvPowerSeries (Fin m) P) (hx : ∀ i, x i ∈ specialization Ψ) :
    ∃ (h : ℕ → L) (N : ℕ), ∀ i, x i ∈ fieldValuation Ψ h N := by
  classical
  induction n with
  | zero => exact ⟨fun _ => 0, 0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨h, N, hN⟩ := ih (fun i => x i.castSucc) (fun i => hx _)
    obtain ⟨⟨r, c, hh⟩, hrep⟩ := exists_representative Ψ (hx (Fin.last n))
    let h' : ℕ → L := fun i => if i < N then h i else (if hs : i - N < r then hh ⟨i - N, hs⟩ else 0)
    have hle : fieldValuation Ψ h N ≤ fieldValuation Ψ h' (N + r) := by
      apply Submodule.span_mono
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨i, lt_of_lt_of_le hi (Nat.le_add_right _ _), ?_⟩
      simp only [h', if_pos (show i < N from hi)]
    refine ⟨h', N + r, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => hle (hN j)) i
    rw [← hrep]
    refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hs : (s : ℕ) < r := s.2
    refine ⟨N + s, by simp only [Set.mem_Iio]; omega, ?_⟩
    have h1 : ¬ (N + (s : ℕ) < N) := by omega
    have h2 : N + (s : ℕ) - N < r := by omega
    simp only [h', if_neg h1, dif_pos h2]
    congr 2; ext; simp

lemma span_map_eq {κ R : Type*} [Field κ] [CommRing R] [Algebra κ R] (A : Subalgebra κ R)
    (a0 : ℕ → R) (ha : ∀ s, a0 s ∈ A) (S : Set ℕ) (w : A)
    (hw : (w : R) ∈ Submodule.span κ (a0 '' S)) :
    w ∈ Submodule.span κ ((fun s => (⟨a0 s, ha s⟩ : A)) '' S) := by
  have hmap : (Submodule.span κ ((fun s => (⟨a0 s, ha s⟩ : A)) '' S)).map A.val.toLinearMap =
      Submodule.span κ (a0 '' S) := by
    rw [Submodule.map_span, Set.image_image]; rfl
  rw [← hmap] at hw
  obtain ⟨w', hw', he⟩ := hw
  have : w' = w := Subtype.ext he
  rwa [← this]

lemma exists_complete_flag (hb : ∀ h, IsBounded (Ψ h)) (hAtt : IsAttracting Ψ) (h : ℕ → L) :
    ∃ a : ℕ → AdmissibleSet Ψ, (∀ γ ∈ (actionHom hb hAtt).range, ∀ s,
      γ (a s) - a s ∈ Submodule.span (residue P) (a '' Set.Iio s)) ∧
      ∀ N (w : AdmissibleSet Ψ), (w : MvPowerSeries (Fin m) (residue P)) ∈ fieldWeight Ψ h N →
        w ∈ Submodule.span (residue P) (a '' Set.Iio N) := by
  obtain ⟨a0, hW, ha⟩ := exists_flag (Ψ := Ψ) h
  have haA : ∀ s, a0 s ∈ AdmissibleSet Ψ := fun s => subfiltration_le Ψ h (s + 1) (ha s)
  refine ⟨fun s => ⟨a0 s, haA s⟩, ?_, fun N w hw => ?_⟩
  · rintro γ ⟨g, rfl⟩ s
    apply span_map_eq (AdmissibleSet Ψ) a0 haA
    show ActionData Ψ g (a0 s) - a0 s ∈ _
    exact flag_triangular hb hAtt g.2.1 g.2.2 h a0 hW ha s
  · apply span_map_eq (AdmissibleSet Ψ) a0 haA
    rw [← hW]; exact hw

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ActionFiltration
