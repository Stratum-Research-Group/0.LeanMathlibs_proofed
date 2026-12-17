import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.PointsOfMap
open scoped NNReal TensorProduct
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.GaussValuation

section
variable {j : ℕ} {P : Type u} [NormedField P] {p : ℕ} {G : GlobalFrame p j P} {Kh : Subfield G.E} {l : ℝ}
  {z : G.E ⊗[Kh] G.E → ℝ}

lemma norm_tmul (R : Realization Kh l z) (t : G.E ⊗[Kh] G.E →+* R.H)
    (ht : ∀ a b, t (a ⊗ₜ b) = R.ι₁ a * R.ι₂ b) (w : G.E ⊗[Kh] G.E) : ‖t w‖ = z w := by
  obtain ⟨n, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq w
  rw [R.real, map_sum]
  simp only [ht]

lemma tmul_mem (R : Realization Kh l z) (t : G.E ⊗[Kh] G.E →+* R.H)
    (ht : ∀ a b, t (a ⊗ₜ b) = R.ι₁ a * R.ι₂ b) (w : G.E ⊗[Kh] G.E) : t w ∈ R.domain := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact R.domain.zero_mem
  | tmul a b => rw [ht]; exact R.domain.mul_mem (R.mem a).1 (R.mem b).2
  | add a b ha hb => rw [map_add]; exact R.domain.add_mem ha hb

theorem exists_common_iso_of_amalgamation (hAm : amalgamation.{u}) (R R' : Realization Kh l z) :
    ∃ (A : Type u) (_ : NormedField A) (_ : IsUltrametricDist A) (_ : CompleteSpace A)
      (f₁ : R.H →+* A) (f₂ : R'.H →+* A), iso f₁ ∧ iso f₂ ∧ f₁.comp R.ι₁ = f₂.comp R'.ι₁ ∧
      f₁.comp R.ι₂ = f₂.comp R'.ι₂ ∧ ∀ m, f₁ (R.x m) = f₂ (R'.x m) := by
  obtain ⟨t, ht⟩ := tensorProduct_map Kh R.ι₁ R.ι₂ R.agree
  obtain ⟨t', ht'⟩ := tensorProduct_map Kh R'.ι₁ R'.ι₂ R'.agree
  have hn : ∀ w, ‖t w‖ = ‖t' w‖ := fun w => by rw [norm_tmul R t ht, norm_tmul R' t' ht']
  let hR : MvPolynomial (Fin j) (G.E ⊗[Kh] G.E) →+* R.H := MvPolynomial.eval₂Hom t R.x
  let hR' : MvPolynomial (Fin j) (G.E ⊗[Kh] G.E) →+* R'.H := MvPolynomial.eval₂Hom t' R'.x
  have hle : ∀ F, ‖hR F‖ = ‖hR' F‖ := fun F => le_antisymm
    (norm_eval_le t t' R'.domain hn (tmul_mem R' t' ht') R.x R'.x R.gauss.1 R'.gauss F)
    (norm_eval_le t' t R.domain (fun w => (hn w).symm) (tmul_mem R t ht) R'.x R.x R'.gauss.1 R.gauss F)
  let v₃ := (NormedField.valuation (K := R.H)).comap hR
  have hv : ∀ F, ‖hR F‖ = v₃ F := fun F => rfl
  obtain ⟨φ, hφ, hφc⟩ := exists_lift v₃ hR hv
  obtain ⟨φ', hφ', hφc'⟩ := exists_lift v₃ hR' (fun F => by rw [← hle]; exact hv F)
  obtain ⟨A, iA, uA, cA, -, f₁, f₂, hf₁, hf₂, hc⟩ :=
    hAm (fractionField v₃) R.H R'.H φ φ' (fun x => ⟨hφ x, hφ' x⟩)
  have key : ∀ F, f₁ (hR F) = f₂ (hR' F) := fun F => by
    have h1 := RingHom.congr_fun hc (gaussianFraction v₃ F)
    have e1 : φ (gaussianFraction v₃ F) = hR F := RingHom.congr_fun hφc F
    have e2 : φ' (gaussianFraction v₃ F) = hR' F := RingHom.congr_fun hφc' F
    simp only [RingHom.comp_apply, e1, e2] at h1
    exact h1
  refine ⟨A, iA, uA, cA, f₁, f₂, hf₁, hf₂, ?_, ?_, ?_⟩
  · ext a
    have := key (MvPolynomial.C (a ⊗ₜ 1))
    simpa [hR, hR', ht, ht'] using this
  · ext b
    have := key (MvPolynomial.C (1 ⊗ₜ b))
    simpa [hR, hR', ht, ht'] using this
  · intro m
    simpa [hR, hR'] using key (MvPolynomial.X m)

theorem exists_witness_of_map {β : Fin j → G.O} {γ : ℝ} (L : Level p G β Kh γ) (hl : 0 < l) (hAm : amalgamation.{u})
    (hcount : count L l) (R R' : Realization Kh l z) {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E)
    (b : Fin r → G.E) (c : ℝ) (h : L.witness M b R c) : L.witness M b R' c := by
  obtain ⟨A, iA, uA, cA, f₁, f₂, hf₁, hf₂, h1, h2, hx⟩ := exists_common_iso_of_amalgamation hAm R R'
  have hxl : ∀ R : Realization Kh l z, ‖R.x‖ ≤ l := fun R =>
    (pi_norm_le_iff_of_nonneg hl.le).2 fun m => (R.gauss.1 m).le
  obtain ⟨e₁, e₂, T₁, T₂, p₁, p₂, hb, hd⟩ := h
  obtain ⟨e₁', T₁', q₁, c₁⟩ := exists_point_of_map L hl.le hcount f₁ f₂ hf₁ hf₂ R.ι₁ R'.ι₁ R.iso.1 R'.iso.1
    h1 R.x R'.x (hxl R) (hxl R') hx p₁
  obtain ⟨e₂', T₂', q₂, c₂⟩ := exists_point_of_map L hl.le hcount f₁ f₂ hf₁ hf₂ R.ι₂ R'.ι₂ R.iso.2 R'.iso.2
    h2 R.x R'.x (hxl R) (hxl R') hx p₂
  refine ⟨e₁', e₂', T₁', T₂', q₁, q₂, fun s => f₂.injective ?_, ?_⟩
  · have a1 := RingHom.congr_fun c₁ (b s)
    have a2 := RingHom.congr_fun c₂ (b s)
    simp only [RingHom.comp_apply] at a1 a2
    rw [a1, a2, hb s]
  · rw [← isometry_of_le M f₂ hf₂, c₁, c₂, isometry_of_le M f₁ hf₁]
    exact hd

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.GaussValuation
