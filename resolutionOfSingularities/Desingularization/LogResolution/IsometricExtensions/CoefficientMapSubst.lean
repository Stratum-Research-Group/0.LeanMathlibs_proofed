import Desingularization.LogResolution.IsometricExtensions.SeparableLinearDerivation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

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

lemma constantCoeff_subst_of_hasOrderAtLeast_one {ρ : σ → MvPowerSeries τ R} (hρ : ∀ i, HasOrderAtLeast 1 (ρ i))
    (f : MvPowerSeries σ R) : constantCoeff (subst ρ f) = constantCoeff f := by
  have hs := hasSubst_of_hasOrderAtLeast_one hρ
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [e]
  rw [subst_add hs, subst_C, map_add, constantCoeff_subst_eq_zero hs
    (fun i => hasOrderAtLeast_one_iff.1 (hρ i)) (by simp), add_zero, constantCoeff_C]

end

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [Algebra k P]

variable [IsUltrametricDist P]

theorem coeffNormLeOne_of_contracting {σ σ' : Type} [Fintype σ] (Ψ : L →ₐ[k] MvPowerSeries σ P) (η : L →ₐ[k] P)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (i : P →ₐ[k] Q)
    (hi : Desingularization.LogResolution.FiberSystems.IsIsometric i) (ρ : σ → MvPowerSeries σ' Q) (hρ : ∀ m, HasOrderAtLeast 1 (ρ m))
    (Ψ' : L → MvPowerSeries σ' Q) (hΨ' : ∀ h, Ψ' h = subst ρ (map (i : P →+* Q) (Ψ h)))
    (hcontr : ∀ h I, ‖coeff I (Ψ' h)‖ ≤ ‖η h‖) (m : σ)
    (hgen : ∀ (d : ℕ) (c : ℝ), 1 < c → ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P),
      (∀ s, ‖a s‖ * ‖η (h s)‖ ≤ c) ∧ HasOrderAtLeast d (X m - ∑ s, a s • Ψ (h s))) :
    CoeffNormLeOne (ρ m) := by
  intro J
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨r, h, a, ha, hord⟩ := hgen (J.degree + 1) c hc
  have hs := hasSubst_of_hasOrderAtLeast_one hρ
  have hW : HasOrderAtLeast (J.degree + 1) (subst ρ (map (i : P →+* Q) (X m - ∑ s, a s • Ψ (h s)))) :=
    hasOrderAtLeast_subst hρ _ (fun I hI => by rw [coeff_map, hord I hI, map_zero])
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

end Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem
