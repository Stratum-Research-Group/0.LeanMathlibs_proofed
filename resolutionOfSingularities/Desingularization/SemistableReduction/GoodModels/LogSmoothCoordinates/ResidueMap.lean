import Desingularization.LogSmoothReduction.LogSmoothCharts.UniformizerValuation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalizationAtPoint

open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials

universe u

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {O' : Type u} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] (κ' : O' ≃+* vk.integer) {Ks : Type u} [Field Ks] [Algebra k Ks]
  (S : Subalgebra vk.integer Ks)

noncomputable def toK : O' →+* k := (vk.integer.subtype).comp κ'.toRingHom

noncomputable def jO : O' →+* S := (algebraMap vk.integer S).comp κ'.toRingHom

theorem coe_baseMap (y : O') : ((jO κ' S y : S) : Ks) = algebraMap k Ks (κ' y : k) := rfl

theorem isUnitIn_iff_isUnit (x : S) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (x : Ks) ↔ IsUnit x := by
  rw [_root_.Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem S x]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨x.2, h.1, h.2⟩⟩

variable [IsLocalRing S]

theorem mem_nonUnits_iff_residue_eq_zero (x : S) : (x : Ks) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S ↔ IsLocalRing.residue S x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_iff_isUnit]
  exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩

theorem isUnitIn_iff_residue_ne_zero (x : S) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (x : Ks) ↔ IsLocalRing.residue S x ≠ 0 := by
  rw [isUnitIn_iff_isUnit, ne_eq, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    not_not]

variable [IsLocalHom (jO κ' S)]

noncomputable abbrev residueFieldAlgebra : Algebra (IsLocalRing.ResidueField O') (IsLocalRing.ResidueField S) :=
  (IsLocalRing.ResidueField.map (jO κ' S)).toAlgebra

theorem residue_eval₂ {ι : Type*} (w : ι → S) (q : MvPolynomial ι O') :
    IsLocalRing.residue S (MvPolynomial.eval₂Hom (jO κ' S) w q) =
      @MvPolynomial.aeval (IsLocalRing.ResidueField O') (IsLocalRing.ResidueField S) ι _ _ (residueFieldAlgebra κ' S)
        (fun i => IsLocalRing.residue S (w i)) (MvPolynomial.map (IsLocalRing.residue O') q) := by
  letI := residueFieldAlgebra κ' S
  have : (IsLocalRing.residue S).comp (MvPolynomial.eval₂Hom (jO κ' S) w) =
      (MvPolynomial.aeval (R := IsLocalRing.ResidueField O') (fun i => IsLocalRing.residue S (w i))).toRingHom.comp
        (MvPolynomial.map (IsLocalRing.residue O')) := by
    apply MvPolynomial.ringHom_ext
    · intro y
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      exact (IsLocalRing.ResidueField.map_residue (jO κ' S) y).symm
    · intro i
      simp
  exact congrArg (fun f => f q) this

theorem coe_eval₂ {ι : Type*} (w : ι → S) (q : MvPolynomial ι O') :
    ((MvPolynomial.eval₂Hom (jO κ' S) w q : S) : Ks) =
      MvPolynomial.aeval (R := k) (fun i => (w i : Ks)) (MvPolynomial.map (toK κ') q) := by
  have : (S.val.toRingHom).comp (MvPolynomial.eval₂Hom (jO κ' S) w) =
      (MvPolynomial.aeval (R := k) (fun i => (w i : Ks))).toRingHom.comp (MvPolynomial.map (toK κ')) := by
    apply MvPolynomial.ringHom_ext
    · intro y
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      rfl
    · intro i
      simp
  exact congrArg (fun f => f q) this

omit [IsLocalHom (jO κ' S)] [IsLocalRing S] in

theorem exists_lift_of_coeff {ι : Type*} (p : MvPolynomial ι k) (hp : ∀ m, vk (p.coeff m) ≤ 1) :
    ∃ p' : MvPolynomial ι O', MvPolynomial.map (toK κ') p' = p := by
  have : p ∈ Set.range (MvPolynomial.map (toK κ')) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    refine ⟨κ'.symm ⟨p.coeff m, hp m⟩, ?_⟩
    simp [toK]
  exact this

omit [IsLocalHom (jO κ' S)] [IsLocalRing S] in
theorem residue_ne_zero_of_valuation_eq_one {y : O'} (hy : vk (toK κ' y) = 1) : IsLocalRing.residue O' y ≠ 0 := by
  rw [ne_eq, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  exact (isUnit_map_iff κ' y).1 (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.isUnit_of_val_eq_one hy)

omit [IsLocalHom (jO κ' S)] [IsLocalRing S] in
theorem valuation_eq_one_of_residue_ne_zero {y : O'} (hy : IsLocalRing.residue O' y ≠ 0) : vk (toK κ' y) = 1 := by
  rw [ne_eq, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hy
  exact Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.val_eq_one_of_isUnit ((isUnit_map_iff κ' y).2 hy)

omit [IsLocalHom (jO κ' S)] [IsLocalRing S] in
theorem valuation_toField_le_one (y : O') : vk (toK κ' y) ≤ 1 := (κ' y).2

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
