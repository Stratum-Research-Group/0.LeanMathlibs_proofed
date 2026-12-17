import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedCharts
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

theorem valuation_map_eq {k P Q : Type u} [Field k] [NormedField P] [NormedField Q] [Algebra k P]
    [Algebra k Q] (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (hc : ∀ c : k, i (algebraMap k P c) = algebraMap k Q c)
    (h : ∃ S : Set P, ¬ S.Countable ∧ (∀ s ∈ S, ‖s‖ = 1) ∧
      ∀ (G : MvPolynomial S k) (d : S →₀ ℕ),
        ‖algebraMap k P (G.coeff d)‖ ≤ ‖MvPolynomial.aeval (Subtype.val : S → P) G‖) :
    ∃ S : Set Q, ¬ S.Countable ∧ (∀ s ∈ S, ‖s‖ = 1) ∧
      ∀ (G : MvPolynomial S k) (d : S →₀ ℕ),
        ‖algebraMap k Q (G.coeff d)‖ ≤ ‖MvPolynomial.aeval (Subtype.val : S → Q) G‖ := by
  classical
  obtain ⟨S, hS, h1, hG⟩ := h
  let iA : P →ₐ[k] Q := { i with commutes' := hc }
  have hinj : Function.Injective i := i.injective
  let e : S ≃ (i '' S : Set Q) := Equiv.Set.image i S hinj
  refine ⟨i '' S, fun hc' => hS ?_, ?_, fun G d => ?_⟩
  · have := hc'.to_subtype
    exact Set.countable_coe_iff.1 e.injective.countable
  · rintro _ ⟨s, hs, rfl⟩
    rw [hi]
    exact h1 s hs
  · have hval : MvPolynomial.aeval (Subtype.val : (i '' S : Set Q) → Q) G =
        iA (MvPolynomial.aeval (Subtype.val : S → P) (MvPolynomial.rename e.symm G)) := by
      rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_rename]
      congr 2
      funext x
      exact (congrArg Subtype.val (e.apply_symm_apply x)).symm
    have hco : G.coeff d = (MvPolynomial.rename e.symm G).coeff (d.mapDomain e.symm) :=
      (MvPolynomial.coeff_rename_mapDomain _ e.symm.injective _ _).symm
    rw [hval, hco, ← hc]
    show ‖i _‖ ≤ ‖i _‖
    rw [hi, hi]
    exact hG _ _

theorem valued_extension_map {k P Q : Type u} [Field k] [NormedField P] [NormedField Q] [Algebra k P]
    [Algebra k Q] (hP : LargeAction k P) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (hc : ∀ c : k, i (algebraMap k P c) = algebraMap k Q c) (hac : IsAlgClosed Q)
    (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete Q) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) : LargeAction k Q :=
  ⟨hac, hsph, hon, valuation_map_eq i hi hc hP.unc⟩

theorem exists_separating_element {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (hP : LargeAction k P) : ∃ S : Set P, ¬ S.Countable ∧ (∀ s ∈ S, ‖s‖ = 1) ∧
      ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ‖s - s'‖ = 1 := by
  classical
  obtain ⟨S, hS, h1, hG⟩ := hP.unc
  refine ⟨S, hS, h1, fun s hs s' hs' hne => le_antisymm ?_ ?_⟩
  · have := IsUltrametricDist.norm_add_le_max s (-s')
    rw [norm_neg, h1 s hs, h1 s' hs', max_self, ← sub_eq_add_neg] at this
    exact this
  · have hne' : (⟨s, hs⟩ : S) ≠ ⟨s', hs'⟩ := fun h => hne (congrArg Subtype.val h)
    have hc : (MvPolynomial.X ⟨s, hs⟩ - MvPolynomial.X ⟨s', hs'⟩ : MvPolynomial S k).coeff
        (Finsupp.single ⟨s, hs⟩ 1) = 1 := by
      have h0 : (MvPolynomial.X ⟨s', hs'⟩ : MvPolynomial S k).coeff
          (Finsupp.single ⟨s, hs⟩ 1) = 0 := by
        rw [MvPolynomial.coeff_X]
        exact if_neg fun h => hne' (Finsupp.single_left_injective one_ne_zero h).symm
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, h0, sub_zero, if_pos rfl]
    have := hG (MvPolynomial.X ⟨s, hs⟩ - MvPolynomial.X ⟨s', hs'⟩) (Finsupp.single ⟨s, hs⟩ 1)
    rwa [hc, map_one, norm_one, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at this

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension
