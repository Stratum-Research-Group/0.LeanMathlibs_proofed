import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.LiftingContext
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.FiniteOver
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ResidueFieldFiniteType
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}

theorem exists_linear_lift (E : IntermediateField C Ω) (F : Subfield (residueFieldKaehler w))
    (hEF : ∀ z ∈ E, w z ≤ 1 → Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w z ∈ F) (K₁ : IntermediateField E Ω) [FiniteDimensional E K₁]
    (L : IntermediateField C Ω) (hK₁ : ∀ a ∈ L, a ∈ K₁) {m : ℕ} (ub : Fin m → residueFieldKaehler w)
    (hub : ∀ i, ub i ∈ residueFieldAt w L) (hli : LinearIndependent F ub) : m ≤ Module.finrank E K₁ := by
  classical
  choose u huL hu1 hur using fun i => exists_lift_residueField w L (hub i)
  let v : Fin m → K₁ := fun i => ⟨u i, hK₁ _ (huL i)⟩
  have hv : LinearIndependent E v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0⟩ := hne
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => w (g i : Ω)) ⟨i0, Finset.mem_univ _⟩
    have hgj : (g j : Ω) ≠ 0 := by
      intro h0
      have := hj i0 (Finset.mem_univ _)
      rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
      exact hi0 (by exact_mod_cast this)
    have hwj : w (g j : Ω) ≠ 0 := (Valuation.ne_zero_iff w).2 hgj
    have h' : ∑ i, (g i : Ω) * u i = 0 := by
      have := congrArg (fun y : K₁ => (y : Ω)) hg
      simpa [v, Algebra.smul_def] using this
    let c : Fin m → Ω := fun i => (g i : Ω) / (g j : Ω)
    have hcE : ∀ i, c i ∈ E := fun i => div_mem (g i).2 (g j).2
    have hc1 : ∀ i, w (c i) ≤ 1 := fun i => by
      simp only [c, map_div₀]; exact (div_le_one₀ (zero_lt_iff.2 hwj)).2 (hj i (Finset.mem_univ _))
    have hcj : c j = 1 := div_self hgj
    have hsum : ∑ i, c i * u i = 0 := by
      simp only [c, div_mul_eq_mul_div, ← Finset.sum_div, h', zero_div]
    have hterm : ∀ i ∈ Finset.univ, w (c i * u i) ≤ 1 := fun i _ => TameExtensionCompatibility.ResidueReduction.le_mul (hc1 i) (hu1 i)
    have hr : ∑ i, Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (c i) * ub i = 0 := by
      have h0 : TameExtensionCompatibility.ResidueReduction.residueMap w (∑ i, c i * u i) = 0 := by rw [hsum]; exact TameExtensionCompatibility.ResidueReduction.residue_zero
      rw [TameExtensionCompatibility.ResidueReduction.residue_sum _ _ hterm] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TameExtensionCompatibility.ResidueReduction.residue_mul (hc1 i) (hu1 i), ← hur i]; rfl
    have hli' := (Fintype.linearIndependent_iff.1 hli) (fun i => ⟨Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (c i), hEF _ (hcE i) (hc1 i)⟩)
      (by simp only [Algebra.smul_def]; exact hr) j
    have : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (c j) = 0 := congrArg Subtype.val hli'
    rw [hcj, residue_one] at this
    exact one_ne_zero this
  simpa using hv.fintype_card_le_finrank

theorem residueSubfield_mono {K L : IntermediateField C Ω} (h : K ≤ L) : residueFieldAt w K ≤ residueFieldAt w L :=
  Subfield.closure_mono (Set.image_mono fun _ ha => ⟨h ha.1, ha.2⟩)

theorem residueField_finiteDimensional (p : ℕ) (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : ResidueFieldFinite p w C := by
  classical
  intro _ _ L r s hL hI
  obtain ⟨x', hx'⟩ := hI.1.1
  obtain ⟨W', hW'⟩ := hI.2.1.1
  set x : Fin r → Ω := fun i => (x' i : Ω)
  set W : Fin s → Ω := fun l => (W' l : Ω)
  have hv : ∀ c : C, restrictExtension w L (algebraMap C L c) = restrictChart w C c := fun _ => rfl
  have hx : (∀ i, x i ≠ 0) ∧ ∀ (a : Fin r → ℤ) (γ : C), γ ≠ 0 → ∏ i, w (x i) ^ a i = w (γ : Ω) → a = 0 :=
    ⟨fun i h => hx'.1 i (Subtype.ext h), fun a γ hγ h => hx'.2 a γ hγ h⟩
  have hW : ∀ Q : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) →
      (∃ d, w ((Q.coeff d : C) : Ω) = 1) → w (evalWeight C W Q) = 1 := fun Q h1 h2 => by
    have := hW' Q h1 h2
    change w ((MvPolynomial.aeval W' Q : L) : Ω) = 1 at this
    rw [Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.aeval_coe] at this; exact this
  have hind' : AlgebraicIndependent C (Sum.elim x W) := by
    have := (AbhyankarInequality.algebraicIndependent_union hv hx' hW').map' (f := L.val) Subtype.val_injective
    convert this using 1
    funext i; cases i <;> rfl
  have hn : Algebra.trdeg C L = ((r + s : ℕ) : Cardinal) := by
    have := AbhyankarInequality.trdeg_eq hI.2.2; simpa using this
  have hint := exists_transcendenceBasis hn (Sum.elim x W) (fun i => by cases i <;> simp [x, W]) hind' (by simp)
  rw [Set.Sum.elim_range] at hint
  set E := adjoin C (Set.range x ∪ Set.range W) with hE
  obtain ⟨K₁, hfin, hK₁⟩ := finite_ext (K := L) hint
  set F := liftingContext w C W
  have hEF : ∀ z ∈ E, w z ≤ 1 → Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w z ∈ F := fun z hz hz1 => residue_mem_adjoin hx hW z hz hz1
  have hbd : ∀ (m : ℕ) (ub : Fin m → residueFieldKaehler w), (∀ i, ub i ∈ residueFieldAt w L) → LinearIndependent F ub →
      m ≤ Module.finrank E K₁ := fun m ub hub hli => exists_linear_lift E F hEF K₁ L hK₁ ub hub hli
  let P : ℕ → Prop := fun m => ∃ ub : Fin m → residueFieldKaehler w, (∀ i, ub i ∈ residueFieldAt w L) ∧ LinearIndependent F ub
  have hP0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  set N := Module.finrank E K₁
  set m0 := Nat.findGreatest P N
  obtain ⟨ub, hub, hli⟩ : P m0 := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hspan : ∀ y ∈ residueFieldAt w L, y ∈ Submodule.span F (Set.range ub) := by
    intro y hy
    by_contra hns
    have hP1 : P (m0 + 1) := ⟨Fin.cons y ub, fun i => Fin.cases hy (fun j => hub j) i,
      linearIndependent_finCons.2 ⟨hli, hns⟩⟩
    by_cases hle : m0 + 1 ≤ N
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle hP1
    · obtain ⟨ub', hub', hli'⟩ := hP1
      exact hle (hbd _ ub' hub' hli')
  have hWL : ∀ l, Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (W l) ∈ residueFieldAt w L := fun l =>
    Subfield.subset_closure ⟨W l, ⟨(W' l).2, (valuation_eq_one_of_residue w hW l).le⟩, rfl⟩
  have hkL : residueFieldAt w (⊥ : IntermediateField C Ω) ≤ residueFieldAt w L := residueSubfield_mono bot_le
  let K : IntermediateField (residueFieldAt w (⊥ : IntermediateField C Ω)) (residueFieldKaehler w) :=
    (residueFieldAt w L).toIntermediateField fun c => hkL c.2
  refine ⟨K, rfl, ?_⟩
  rw [IntermediateField.essFiniteType_iff]
  let t : Finset (residueFieldKaehler w) := Finset.univ.image (fun l => Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (W l)) ∪ Finset.univ.image ub
  refine ⟨t, le_antisymm ?_ ?_⟩
  · rw [adjoin_le_iff]
    intro z hz
    simp only [t, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_union,
      Set.mem_range] at hz
    rcases hz with ⟨l, rfl⟩ | ⟨i, rfl⟩
    · exact hWL l
    · exact hub i
  · intro y hy
    have hFt : F ≤ (adjoin (residueFieldAt w (⊥ : IntermediateField C Ω)) (t : Set (residueFieldKaehler w))).toSubfield := by
      refine Subfield.closure_le.2 ?_
      rintro z (hz | ⟨l, rfl⟩)
      · exact (adjoin (residueFieldAt w (⊥ : IntermediateField C Ω)) (t : Set (residueFieldKaehler w))).algebraMap_mem
          (⟨z, hz⟩ : residueFieldAt w (⊥ : IntermediateField C Ω))
      · exact subset_adjoin _ _ (by simp [t])
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (hspan y hy)
    rw [← hc]
    refine _root_.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hFt (c i).2) (subset_adjoin _ _ (by simp [t]))

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
