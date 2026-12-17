import Desingularization.SemistableReduction.TaylorPolydiscs.TangentDerivation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers

section
variable {k : Type u} [CommRing k] {P Q : Type u} [CommRing P] [CommRing Q] [Algebra k P]
  [Algebra k Q] {σ τ : Type}

noncomputable def mapAlgHom (i : P →ₐ[k] Q) : MvPowerSeries σ P →ₐ[k] MvPowerSeries σ Q :=
  AlgHom.mk (map (i : P →+* Q)) (fun c => by
    show map (i : P →+* Q) _ = _
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, map_C]
    simp)

lemma mapAlgHom_apply (i : P →ₐ[k] Q) (f : MvPowerSeries σ P) : mapAlgHom i f = map (i : P →+* Q) f := rfl

noncomputable def mapSubstAlgHom (i : P →ₐ[k] Q) {ρ : σ → MvPowerSeries τ Q} (hρ : HasSubst ρ) :
    MvPowerSeries σ P →ₐ[k] MvPowerSeries τ Q :=
  ((substAlgHom hρ).restrictScalars k).comp (mapAlgHom i)

lemma mapSubstAlgHom_apply (i : P →ₐ[k] Q) {ρ : σ → MvPowerSeries τ Q} (hρ : HasSubst ρ)
    (f : MvPowerSeries σ P) : mapSubstAlgHom i hρ f = subst ρ (map (i : P →+* Q) f) := by
  simp [mapSubstAlgHom, mapAlgHom_apply]

end

section
variable {σ τ : Type} [Finite σ] {R : Type u} [CommRing R]

lemma constantCoeff_subst_of_isOrderAtLeast {ρ : σ → MvPowerSeries τ R} (hρ : ∀ i, IsOrderAtLeast 1 (ρ i))
    (f : MvPowerSeries σ R) : constantCoeff (subst ρ f) = constantCoeff f := by
  have hs := hasSubst_of_isOrderAtLeast_one hρ
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [e]
  rw [subst_add hs, subst_C, map_add, constantCoeff_subst_eq_zero hs
    (fun i => isOrderAtLeast_one_iff.1 (hρ i)) (by simp), add_zero, constantCoeff_C]

end

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [Algebra k P]

theorem exists_subst_map_eq {σ : Type} [Fintype σ] [DecidableEq σ] (Ψ : L →ₐ[k] MvPowerSeries σ P)
    (η : L →ₐ[k] P) (hΨc : ∀ h, constantCoeff (Ψ h) = η h) (y : σ → L)
    (hlin : Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin (fun a => Ψ (y a)) ≠ 0) (T : Set L)
    (hsep : ∀ g : L, IsSeparable (IntermediateField.adjoin k T) g)
    (Q : Type u) [Field Q] [Algebra k Q] (i : P →ₐ[k] Q) {σ' : Type}
    (Ψ' : L →ₐ[k] MvPowerSeries σ' Q) (hΨ'c : ∀ h, constantCoeff (Ψ' h) = i (η h))
    (hT : ∀ x ∈ T, x ∈ Set.range y ∨ (Ψ x = C (η x) ∧ Ψ' x = C (i (η x)))) :
    ∃ ρ : σ → MvPowerSeries σ' Q, (∀ m, IsOrderAtLeast 1 (ρ m)) ∧
      ∀ h, Ψ' h = subst ρ (map (i : P →+* Q) (Ψ h)) := by
  classical
  set E : σ → MvPowerSeries σ Q := fun m => map (i : P →+* Q) (Ψ (y m)) - C (i (η (y m)))
    with hEdef
  have hE0 : ∀ m, constantCoeff (E m) = 0 := fun m => by
    simp [hEdef, constantCoeff_map, hΨc]
  set A : Matrix σ σ Q := Matrix.of fun m l => coeff (Finsupp.single l 1) (E m) with hAdef
  have hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l := fun _ _ => rfl
  have hA : A = (i : P →+* Q).mapMatrix
      (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ (y a))) := by
    ext m l
    simp [hAdef, hEdef, coeff_map, coeff_C]
  have hdet : A.det ≠ 0 := by
    rw [hA, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (i : P →+* Q).injective).2 hlin
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
  set Y : σ → MvPowerSeries σ' Q := fun m => Ψ' (y m) - C (i (η (y m))) with hYdef
  have hY : ∀ m, IsOrderAtLeast 1 (Y m) := fun m => isOrderAtLeast_one_iff.2 (by simp [hYdef, hΨ'c])
  obtain ⟨ρ, hρ1, hρ⟩ := exists_subst_eq hE0 hE1 hAB hY
  have hs := hasSubst_of_isOrderAtLeast_one hρ1
  refine ⟨ρ, hρ1, fun h => ?_⟩
  have key : Ψ' = (mapSubstAlgHom i hs).comp Ψ := by
    refine algHom_eq_of_isSeparable (constantCoeff (σ := σ') (R := Q))
      (fun r hr => isUnit_iff_constantCoeff.2 (IsUnit.mk0 _ hr)) T hsep _ _ (fun x => ?_)
      (fun x hx => ?_)
    · rw [AlgHom.comp_apply, mapSubstAlgHom_apply, constantCoeff_subst_of_isOrderAtLeast hρ1, constantCoeff_map,
        hΨc, hΨ'c]; rfl
    · rw [AlgHom.comp_apply, mapSubstAlgHom_apply]
      rcases hT x hx with ⟨m, rfl⟩ | ⟨h1, h2⟩
      · have e := hρ m
        simp only [hEdef, hYdef] at e
        rw [subst_sub hs, subst_C] at e
        exact (sub_left_inj.1 e).symm
      · rw [h2, h1, map_C, subst_C]; rfl
  rw [key, AlgHom.comp_apply, mapSubstAlgHom_apply]

variable [IsUltrametricDist P]

theorem coeffsNormLeOne_of_approx {σ σ' : Type} [Fintype σ] (Ψ : L →ₐ[k] MvPowerSeries σ P) (η : L →ₐ[k] P)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q)
    (hi : Desingularization.SemistableReduction.UniversalPolydiscs.IsIsometric i) (ρ : σ → MvPowerSeries σ' Q) (hρ : ∀ m, IsOrderAtLeast 1 (ρ m))
    (Ψ' : L → MvPowerSeries σ' Q) (hΨ' : ∀ h, Ψ' h = subst ρ (map (i : P →+* Q) (Ψ h)))
    (hcontr : ∀ h I, ‖coeff I (Ψ' h)‖ ≤ ‖η h‖) (m : σ)
    (hgen : ∀ (d : ℕ) (c : ℝ), 1 < c → ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P),
      (∀ s, ‖a s‖ * ‖η (h s)‖ ≤ c) ∧ IsOrderAtLeast d (X m - ∑ s, a s • Ψ (h s))) :
    CoeffsNormLeOne (ρ m) := by
  intro J
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨r, h, a, ha, hord⟩ := hgen (J.degree + 1) c hc
  have hs := hasSubst_of_isOrderAtLeast_one hρ
  have hW : IsOrderAtLeast (J.degree + 1) (subst ρ (map (i : P →+* Q) (X m - ∑ s, a s • Ψ (h s)))) :=
    isOrderAtLeast_subst hρ _ (fun I hI => by rw [coeff_map, hord I hI, map_zero])
  have e : subst ρ (map (i : P →+* Q) (X m - ∑ s, a s • Ψ (h s))) =
      ρ m - ∑ s, C (i (a s)) * Ψ' (h s) := by
    simp only [smul_eq_C_mul, map_sub, map_sum, map_mul, map_C, map_X, subst_sub hs,
      subst_X hs, hΨ']
    rw [← substAlgHom_apply hs, map_sum]
    simp only [map_mul, substAlgHom_apply, subst_C]
    rfl
  rw [e] at hW
  have hJ := hW J (by omega)
  rw [map_sub, sub_eq_zero, map_sum] at hJ
  rw [hJ]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by linarith) fun s _ => ?_
  rw [coeff_C_mul, norm_mul, hi]
  exact (mul_le_mul_of_nonneg_left (hcontr _ _) (norm_nonneg _)).trans (ha s)

end

end Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers
