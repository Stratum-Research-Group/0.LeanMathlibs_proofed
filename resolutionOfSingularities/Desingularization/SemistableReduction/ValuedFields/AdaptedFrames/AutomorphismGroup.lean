import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AutomorphismMap
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

def Automorphisms : Type u := {τ : Fin j → series j P // IsAutomorphism τ}

variable {j P}

lemma isAdmissible_pair {τ σ' : Fin j → series j P} (hτ : IsAutomorphism τ) (hσ : IsAutomorphism σ') :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ IsAdmissible ρ τ ∧ IsAdmissible ρ σ' := by
  obtain ⟨ρ1, h10, h11, ha1⟩ := isAdmissible_of_isAutomorphism hτ
  obtain ⟨ρ2, h20, h21, ha2⟩ := isAdmissible_of_isAutomorphism hσ
  refine ⟨max ρ1 ρ2, le_max_of_le_left h10, max_lt h11 h21, ?_, ?_⟩
  · exact isAdmissible_mono ha1 (le_max_left _ _)
  · exact isAdmissible_mono ha2 (le_max_right _ _)

lemma comp_comp {τ σ' : Fin j → series j P} (hτ : IsAutomorphism τ) (hσ : IsAutomorphism σ') {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) :
    comparison τ (comparison σ' f) = comparison (fun m => comparison τ (σ' m)) f := by
  obtain ⟨ρ, h0, h1, ha, hb⟩ := isAdmissible_pair hτ hσ
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.comp_comp ha hb h0 h1 hf

noncomputable instance instMulAutT : Mul (Automorphisms j P) :=
  ⟨fun a b => ⟨fun m => comparison b.1 (a.1 m), isAutomorphism_comp b.2 a.2⟩⟩
noncomputable instance instOneAutomorphisms : One (Automorphisms j P) :=
  ⟨⟨fun m => X m, ⟨fun m => ⟨isIntegral_X m, by simp⟩, by rw [jacobian_X]; simp⟩⟩⟩

lemma mul_val (a b : Automorphisms j P) (m : Fin j) : (a * b).1 m = comparison b.1 (a.1 m) := rfl
lemma one_val (m : Fin j) : (1 : Automorphisms j P).1 m = X m := rfl

lemma automorphism_mul_assoc (a b c : Automorphisms j P) : a * b * c = a * (b * c) := by
  apply Subtype.ext
  funext m
  simp only [mul_val]
  exact comp_comp c.2 b.2 (a.2.1 m).1.isBounded

lemma automorphism_one_mul (a : Automorphisms j P) : 1 * a = a := by
  apply Subtype.ext
  funext m
  simp only [mul_val, one_val]
  exact comp_X a.1 m

noncomputable instance instInvAutomorphisms : Inv (Automorphisms j P) :=
  ⟨fun a => ⟨Classical.choose (isAutomorphism_inv a.2), (Classical.choose_spec (isAutomorphism_inv a.2)).1⟩⟩

lemma automorphism_inv_mul (a : Automorphisms j P) : a⁻¹ * a = 1 := by
  apply Subtype.ext
  funext m
  simp only [mul_val, one_val]
  exact (Classical.choose_spec (isAutomorphism_inv a.2)).2.1 m

noncomputable instance instGroupAutomorphisms : Group (Automorphisms j P) :=
  Group.ofLeftAxioms automorphism_mul_assoc automorphism_one_mul automorphism_inv_mul

noncomputable def inducedHom (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) : Automorphisms j P →* Automorphisms j P where
  toFun a := ⟨fun m => map (g : P →+* P) (a.1 m), isAutomorphism_map g hg a.2⟩
  map_one' := by apply Subtype.ext; funext m; simp [one_val]
  map_mul' a b := by
    apply Subtype.ext; funext m
    simp only [mul_val]
    obtain ⟨ρ, h0, h1, hb⟩ := isAdmissible_of_isAutomorphism b.2
    exact map_comp (g : P →+* P) hg hb h0 h1 (a.2.1 m).1.isBounded

lemma inducedMap_val (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) (a : Automorphisms j P) (m : Fin j) :
    (inducedHom g hg a).1 m = map (g : P →+* P) (a.1 m) := rfl

lemma inducedMap_symm (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) (hg' : ∀ x, ‖g.symm x‖ = ‖x‖) (a : Automorphisms j P) :
    inducedHom g.symm hg' (inducedHom g hg a) = a := by
  apply Subtype.ext
  funext m
  simp only [inducedMap_val]
  ext J
  simp [coeff_map]

lemma comp_mul_automorphism (a b : Automorphisms j P) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) :
    comparison (a * b).1 f = comparison b.1 (comparison a.1 f) :=
  (comp_comp b.2 a.2 hf).symm

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
