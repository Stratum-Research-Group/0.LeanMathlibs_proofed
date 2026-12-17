import Desingularization.BoundedPowerSeries.IsometryMap
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

def UnitPolydiscAut : Type u := {τ : Fin j → PolydiscSeries j P // IsPolydiscAutomorphism τ}

variable {j P}

lemma exists_isAdmissibleSubst_of_isPolydiscAutomorphism {τ σ' : Fin j → PolydiscSeries j P} (hτ : IsPolydiscAutomorphism τ) (hσ : IsPolydiscAutomorphism σ') :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ IsAdmissibleSubst ρ τ ∧ IsAdmissibleSubst ρ σ' := by
  obtain ⟨ρ1, h10, h11, ha1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ2, h20, h21, ha2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  refine ⟨max ρ1 ρ2, le_max_of_le_left h10, max_lt h11 h21, ?_, ?_⟩
  · exact isAdmissibleSubst_of_le ha1 (le_max_left _ _)
  · exact isAdmissibleSubst_of_le ha2 (le_max_right _ _)

lemma comp_comp {τ σ' : Fin j → PolydiscSeries j P} (hτ : IsPolydiscAutomorphism τ) (hσ : IsPolydiscAutomorphism σ') {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    comp τ (comp σ' f) = comp (fun m => comp τ (σ' m)) f := by
  obtain ⟨ρ, h0, h1, ha, hb⟩ := exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ hσ
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp ha hb h0 h1 hf

noncomputable instance instMulAutT : Mul (UnitPolydiscAut j P) :=
  ⟨fun a b => ⟨fun m => comp b.1 (a.1 m), isPolydiscAutomorphism_comp b.2 a.2⟩⟩

noncomputable instance instOneAutomorphisms : One (UnitPolydiscAut j P) :=
  ⟨⟨fun m => X m, ⟨fun m => ⟨hasIntegralCoeffs_X m, by simp⟩, by rw [jacobian_X]; simp⟩⟩⟩

lemma unitPolydiscAut_mul_val (a b : UnitPolydiscAut j P) (m : Fin j) : (a * b).1 m = comp b.1 (a.1 m) := rfl

lemma unitPolydiscAut_one_val (m : Fin j) : (1 : UnitPolydiscAut j P).1 m = X m := rfl

lemma unitPolydiscAut_mul_assoc (a b c : UnitPolydiscAut j P) : a * b * c = a * (b * c) := by
  apply Subtype.ext
  funext m
  simp only [unitPolydiscAut_mul_val]
  exact comp_comp c.2 b.2 (a.2.1 m).1.hasBoundedCoeffs

lemma unitPolydiscAut_one_mul (a : UnitPolydiscAut j P) : 1 * a = a := by
  apply Subtype.ext
  funext m
  simp only [unitPolydiscAut_mul_val, unitPolydiscAut_one_val]
  exact comp_X a.1 m

noncomputable instance instInvAutomorphisms : Inv (UnitPolydiscAut j P) :=
  ⟨fun a => ⟨Classical.choose (exists_inverse_of_isPolydiscAutomorphism a.2), (Classical.choose_spec (exists_inverse_of_isPolydiscAutomorphism a.2)).1⟩⟩

lemma unitPolydiscAut_inv_mul (a : UnitPolydiscAut j P) : a⁻¹ * a = 1 := by
  apply Subtype.ext
  funext m
  simp only [unitPolydiscAut_mul_val, unitPolydiscAut_one_val]
  exact (Classical.choose_spec (exists_inverse_of_isPolydiscAutomorphism a.2)).2.1 m

noncomputable instance instGroupAutomorphisms : Group (UnitPolydiscAut j P) :=
  Group.ofLeftAxioms unitPolydiscAut_mul_assoc unitPolydiscAut_one_mul unitPolydiscAut_inv_mul

noncomputable def mapAutOfIsometry (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) : UnitPolydiscAut j P →* UnitPolydiscAut j P where
  toFun a := ⟨fun m => map (g : P →+* P) (a.1 m), isPolydiscAutomorphism_map g hg a.2⟩
  map_one' := by apply Subtype.ext; funext m; simp [unitPolydiscAut_one_val]
  map_mul' a b := by
    apply Subtype.ext; funext m
    simp only [unitPolydiscAut_mul_val]
    obtain ⟨ρ, h0, h1, hb⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism b.2
    exact map_comp (g : P →+* P) hg hb h0 h1 (a.2.1 m).1.hasBoundedCoeffs

lemma mapAutOfIsometry_val (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) (a : UnitPolydiscAut j P) (m : Fin j) :
    (mapAutOfIsometry g hg a).1 m = map (g : P →+* P) (a.1 m) := rfl

lemma mapAutOfIsometry_symm_apply (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) (hg' : ∀ x, ‖g.symm x‖ = ‖x‖) (a : UnitPolydiscAut j P) :
    mapAutOfIsometry g.symm hg' (mapAutOfIsometry g hg a) = a := by
  apply Subtype.ext
  funext m
  simp only [mapAutOfIsometry_val]
  ext J
  simp [coeff_map]

lemma comp_unitPolydiscAut_mul (a b : UnitPolydiscAut j P) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    comp (a * b).1 f = comp b.1 (comp a.1 f) := (comp_comp b.2 a.2 hf).symm

end
end Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism
