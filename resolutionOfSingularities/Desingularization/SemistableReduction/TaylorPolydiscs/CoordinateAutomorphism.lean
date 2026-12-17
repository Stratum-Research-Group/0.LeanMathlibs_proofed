import Desingularization.SemistableReduction.TaylorPolydiscs.SubstitutionSystem
import Desingularization.SemistableReduction.TaylorPolydiscs.TateExpansionHullDefs
open MvPowerSeries Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian

section
variable {k L Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField Q] [Algebra k Q] {m : ℕ}

lemma det_linearPartMatrix_coords_ne_zero {η : L →ₐ[k] Q} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) Q} (H : Desingularization.SemistableReduction.UniversalPolydiscs.TateExpansionHull η Ψ) :
    (linearPartMatrix H.hv).det ≠ 0 := by
  intro h0
  have := H.jac
  rw [show Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin H.hv = (linearPartMatrix H.hv).det from rfl, h0, norm_zero] at this
  exact zero_ne_one this

theorem X_mem_span_range_expansion {η : L →ₐ[k] Q} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) Q} (H : Desingularization.SemistableReduction.UniversalPolydiscs.TateExpansionHull η Ψ)
    (l : Fin m) : (X l : MvPowerSeries (Fin m) Q) ∈ Submodule.span Q (Set.range H.ex) := by
  have hv1 : ∀ a, IsOrderAtLeast 1 (H.hv a) := fun a => isOrderAtLeast_one_iff.2 (H.zero a)
  have hs := hasSubst_of_isOrderAtLeast_one hv1
  obtain ⟨G, -, -, -, hGinv⟩ := exists_subst_inverse_of_det_ne_zero H.zero (det_linearPartMatrix_coords_ne_zero H)
  have hmem := H.mem l
  have hrange : Set.range Ψ = (substAlgHom (R := Q) hs).toLinearMap '' Set.range H.ex := by
    ext z
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨H.ex h, ⟨h, rfl⟩, by simp [substAlgHom_apply, H.eq]⟩
    · rintro ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨h, by simp [substAlgHom_apply, H.eq]⟩
  rw [Desingularization.SemistableReduction.UniversalPolydiscs.tensorSpan, hrange, Submodule.span_image] at hmem
  obtain ⟨w, hw, hwv⟩ := hmem
  have : w = X l := by
    have e1 : subst H.hv w = subst H.hv (X l : MvPowerSeries (Fin m) Q) := by
      rw [subst_X hs]; simpa [substAlgHom_apply] using hwv
    have := congrArg (subst G) e1
    rwa [hGinv, hGinv] at this
  exact this ▸ hw

theorem isAutomorphism_coords {η : L →ₐ[k] Q} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) Q} (H : Desingularization.SemistableReduction.UniversalPolydiscs.TateExpansionHull η Ψ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism H.hv := by
  refine ⟨fun a => ⟨fun I => H.le a I, by rw [H.zero a, norm_zero]; exact zero_lt_one⟩, ?_⟩
  rw [← jacobianAtOrigin_eq_constantCoeff_jacobian]; exact H.jac
end

section
variable {k L Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] {m : ℕ}

lemma supNorm_map_of_isometry (g : Q →+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) {σ : Type} (f : MvPowerSeries σ Q) :
    Desingularization.NonarchimedeanAnalysis.supNorm (map g f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  simp only [Desingularization.NonarchimedeanAnalysis.supNorm, coeff_map, hg]

lemma isBounded_map_of_isometry (g : Q →+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) {σ : Type} {f : MvPowerSeries σ Q}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map g f) := by
  obtain ⟨C', hC⟩ := hf; exact ⟨C', fun I => by rw [coeff_map, hg]; exact hC I⟩

lemma isBounded_sum_smul {Ψ : L →ₐ[k] MvPowerSeries (Fin m) Q} {η : L →ₐ[k] Q}
    (hc : ∀ h I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖) {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • Ψ (h s)) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨_, hc (h s)⟩

lemma subst_sum_smul {τ : Fin m → MvPowerSeries (Fin m) Q} (hτ : ∀ a, IsOrderAtLeast 1 (τ a)) {r : ℕ}
    (c : Fin r → Q) (F : Fin r → MvPowerSeries (Fin m) Q) :
    subst τ (∑ s, c s • F s) = ∑ s, c s • subst τ (F s) := by
  have hs := hasSubst_of_isOrderAtLeast_one hτ
  rw [← substAlgHom_apply hs, map_sum]
  simp only [_root_.map_smul, substAlgHom_apply]

lemma map_sum_smul (g : Q →+* Q) {r : ℕ} (c : Fin r → Q) (F : Fin r → MvPowerSeries (Fin m) Q) :
    map g (∑ s, c s • F s) = ∑ s, g (c s) • map g (F s) := by
  rw [map_sum]; simp only [map_smul]

theorem supNorm_sum_algEquiv_smul_eq (B : IntermediateField k L) (y : Fin m → L) (η : L →ₐ[k] Q)
    (Ψ₂ : L →ₐ[k] MvPowerSeries (Fin m) Q) (hFib : Desingularization.SemistableReduction.UniversalPolydiscs.IsUniversalPolydiscFiber B y η Ψ₂)
    (hFV3 : ∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q, Desingularization.SemistableReduction.UniversalPolydiscs.IsContractivePolydiscMap B η Ψ' →
      ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => Ψ' (y a)‖ ≤ ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => Ψ₂ (y a)‖ ∧
      (‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => Ψ₂ (y a)‖ ≤ ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => Ψ' (y a)‖ → Desingularization.SemistableReduction.UniversalPolydiscs.IsUniversalPolydiscFiber B y η Ψ'))
    (g : Q ≃ₐ[k] Q) (hg : ∀ x, ‖g x‖ = ‖x‖) (hfix : ∀ h, g (η h) = η h)
    (r : ℕ) (c : Fin r → Q) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • Ψ₂ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ₂ (h s)) := by
  set gR : Q →+* Q := (g : Q →+* Q)
  have hgR : ∀ x, ‖gR x‖ = ‖x‖ := hg
  set Ψg := mapCoeffs (g : Q →ₐ[k] Q) Ψ₂ with hΨg
  have hΨga : ∀ h, Ψg h = map gR (Ψ₂ h) := fun h => rfl
  have hctr : Desingularization.SemistableReduction.UniversalPolydiscs.IsContractivePolydiscMap B η Ψg :=
    { const := fun h => by rw [hΨga, constantCoeff_map, hFib.ctr.const]; exact hfix h
      contr := fun h I => by rw [hΨga, coeff_map, hgR]; exact hFib.ctr.contr h I
      cst := fun b hb => by rw [hΨga, hFib.ctr.cst b hb, map_C]; exact congrArg C (hfix b) }
  have hlin : ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => Ψg (y a)‖ = ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => Ψ₂ (y a)‖ := by
    simp only [hΨga]; rw [jacobianAtOrigin_map, hgR]
  have hFibg : Desingularization.SemistableReduction.UniversalPolydiscs.IsUniversalPolydiscFiber B y η Ψg := ((hFV3 Ψg hctr).2 hlin.ge)
  have hid : ∀ f : MvPowerSeries (Fin m) Q, map ((AlgHom.id k Q : Q →ₐ[k] Q) : Q →+* Q) f = f := fun f => by
    ext I; simp [coeff_map]
  have hidc : (AlgHom.id k Q).comp η = η := AlgHom.id_comp η
  obtain ⟨τ, hτ, hτeq⟩ := hFib.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin m) Ψg (hidc ▸ hctr)
  obtain ⟨τ', hτ', hτ'eq⟩ := hFibg.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin m) Ψ₂ (hidc ▸ hFib.ctr)
  have hτ1 : ∀ a, IsOrderAtLeast 1 (τ a) := fun a => isOrderAtLeast_one_iff.2 (hτ a).2
  have hτ'1 : ∀ a, IsOrderAtLeast 1 (τ' a) := fun a => isOrderAtLeast_one_iff.2 (hτ' a).2
  set x := ∑ s, c s • Ψ₂ (h s)
  set xg := ∑ s, g (c s) • Ψ₂ (h s)
  have hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x := isBounded_sum_smul hFib.ctr.contr c h
  have hxg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs xg := isBounded_sum_smul hFib.ctr.contr _ h
  have e1 : map gR x = subst τ xg := by
    rw [map_sum_smul, subst_sum_smul hτ1]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hΨga, hτeq, hid]; rfl
  have e2 : xg = subst τ' (map gR x) := by
    rw [map_sum_smul, subst_sum_smul hτ'1]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hΨga, hτ'eq (h s), hid]; rfl
  apply le_antisymm
  · calc Desingularization.NonarchimedeanAnalysis.supNorm xg = Desingularization.NonarchimedeanAnalysis.supNorm (subst τ' (map gR x)) := by rw [← e2]
      _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (map gR x) := supNorm_subst_le hτ'1 (fun a => (hτ' a).1) (isBounded_map_of_isometry gR hgR hx)
      _ = Desingularization.NonarchimedeanAnalysis.supNorm x := supNorm_map_of_isometry gR hgR x
  · calc Desingularization.NonarchimedeanAnalysis.supNorm x = Desingularization.NonarchimedeanAnalysis.supNorm (map gR x) := (supNorm_map_of_isometry gR hgR x).symm
      _ = Desingularization.NonarchimedeanAnalysis.supNorm (subst τ xg) := by rw [e1]
      _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm xg := supNorm_subst_le hτ1 (fun a => (hτ a).1) hxg
end

end Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian
