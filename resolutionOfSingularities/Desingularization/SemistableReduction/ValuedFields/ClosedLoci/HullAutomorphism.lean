import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SubstitutionLinearPart
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Hull
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullAlgebraicity

section
variable {k L Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField Q] [Algebra k Q] {m : ℕ}

lemma isUnit_det_linearPartMatrix {η : L →ₐ[k] Q} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) Q} (H : Desingularization.SemistableReduction.RegularModels.HullDynamics.Hull η Ψ) :
    (linearMap H.hv).det ≠ 0 := by
  intro h0
  have := H.jac
  rw [show Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart H.hv = (linearMap H.hv).det from rfl, h0, norm_zero] at this
  exact zero_ne_one this

theorem coordinate_of_mem_hull {η : L →ₐ[k] Q} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) Q} (H : Desingularization.SemistableReduction.RegularModels.HullDynamics.Hull η Ψ)
    (l : Fin m) : (X l : MvPowerSeries (Fin m) Q) ∈ Submodule.span Q (Set.range H.ex) := by
  have hv1 : ∀ a, order 1 (H.hv a) := fun a => order_eq_one_iff.2 (H.zero a)
  have hs := hasSubst_of_order_pos hv1
  obtain ⟨G, -, -, -, hGinv⟩ := exists_leftInverse H.zero (isUnit_det_linearPartMatrix H)
  have hmem := H.mem l
  have hrange : Set.range Ψ = (MvPowerSeries.substAlgHom (R := Q) hs).toLinearMap '' Set.range H.ex := by
    ext z
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨H.ex h, ⟨h, rfl⟩, by simp [MvPowerSeries.substAlgHom_apply, H.eq]⟩
    · rintro ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨h, by simp [MvPowerSeries.substAlgHom_apply, H.eq]⟩
  rw [Desingularization.SemistableReduction.RegularModels.HullDynamics.specialization, hrange, Submodule.span_image] at hmem
  obtain ⟨w, hw, hwv⟩ := hmem
  have : w = X l := by
    have e1 : subst H.hv w = subst H.hv (X l : MvPowerSeries (Fin m) Q) := by
      rw [subst_X hs]; simpa [MvPowerSeries.substAlgHom_apply] using hwv
    have := congrArg (subst G) e1
    rwa [hGinv, hGinv] at this
  exact this ▸ hw

theorem isAutomorphism_of_hull {η : L →ₐ[k] Q} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) Q} (H : Desingularization.SemistableReduction.RegularModels.HullDynamics.Hull η Ψ) :
    GlobalFrames.IsAutomorphism H.hv := by
  refine ⟨fun a => ⟨fun I => H.le a I, by rw [H.zero a, norm_zero]; exact zero_lt_one⟩, ?_⟩
  rw [← linearPart_eq_jacobian]; exact H.jac
end

section
variable {k L Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] {m : ℕ}

lemma supNorm_map (g : Q →+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) {σ : Type} (f : MvPowerSeries σ Q) :
    supNorm (map g f) = supNorm f := by
  simp only [supNorm, coeff_map, hg]

lemma hasBoundedCoeffs_map (g : Q →+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) {σ : Type} {f : MvPowerSeries σ Q}
    (hf : IsBounded f) : IsBounded (map g f) := by
  obtain ⟨C', hC⟩ := hf; exact ⟨C', fun I => by rw [coeff_map, hg]; exact hC I⟩

lemma hasBoundedCoeffs_linearCombination {Ψ : L →ₐ[k] MvPowerSeries (Fin m) Q} {η : L →ₐ[k] Q}
    (hc : ∀ h I, ‖coeff I (Ψ h)‖ ≤ ‖η h‖) {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    IsBounded (∑ s, c s • Ψ (h s)) :=
  SeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => SeriesComposition.hasBoundedCoeffs_smul _ ⟨_, hc (h s)⟩

lemma subst_linearCombination {τ : Fin m → MvPowerSeries (Fin m) Q} (hτ : ∀ a, order 1 (τ a)) {r : ℕ}
    (c : Fin r → Q) (F : Fin r → MvPowerSeries (Fin m) Q) :
    subst τ (∑ s, c s • F s) = ∑ s, c s • subst τ (F s) := by
  have hs := hasSubst_of_order_pos hτ
  rw [← MvPowerSeries.substAlgHom_apply hs, map_sum]
  simp only [_root_.map_smul, MvPowerSeries.substAlgHom_apply]

lemma map_linearCombination (g : Q →+* Q) {r : ℕ} (c : Fin r → Q) (F : Fin r → MvPowerSeries (Fin m) Q) :
    map g (∑ s, c s • F s) = ∑ s, g (c s) • map g (F s) := by
  rw [map_sum]; simp only [map_smul]

theorem supNorm_inv (B : IntermediateField k L) (y : Fin m → L) (η : L →ₐ[k] Q)
    (Ψ₂ : L →ₐ[k] MvPowerSeries (Fin m) Q) (hFib : Desingularization.SemistableReduction.RegularModels.HullDynamics.IsFibration B y η Ψ₂)
    (hLinearPartNormMaximal : ∀ Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q, Desingularization.SemistableReduction.RegularModels.HullDynamics.IsContraction B η Ψ' →
      ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Ψ' (y a)‖ ≤ ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Ψ₂ (y a)‖ ∧
      (‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Ψ₂ (y a)‖ ≤ ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Ψ' (y a)‖ → Desingularization.SemistableReduction.RegularModels.HullDynamics.IsFibration B y η Ψ'))
    (g : Q ≃ₐ[k] Q) (hg : ∀ x, ‖g x‖ = ‖x‖) (hfix : ∀ h, g (η h) = η h)
    (r : ℕ) (c : Fin r → Q) (h : Fin r → L) :
    supNorm (∑ s, g (c s) • Ψ₂ (h s)) = supNorm (∑ s, c s • Ψ₂ (h s)) := by
  set gR : Q →+* Q := (g : Q →+* Q)
  have hgR : ∀ x, ‖gR x‖ = ‖x‖ := hg
  set Ψg := mapAlgebra (g : Q →ₐ[k] Q) Ψ₂ with hΨg
  have hΨga : ∀ h, Ψg h = map gR (Ψ₂ h) := fun h => rfl
  have hctr : Desingularization.SemistableReduction.RegularModels.HullDynamics.IsContraction B η Ψg :=
    { const := fun h => by rw [hΨga, constantCoeff_map, hFib.ctr.const]; exact hfix h
      contr := fun h I => by rw [hΨga, coeff_map, hgR]; exact hFib.ctr.contr h I
      cst := fun b hb => by rw [hΨga, hFib.ctr.cst b hb, map_C]; exact congrArg C (hfix b) }
  have hlin : ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Ψg (y a)‖ = ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Ψ₂ (y a)‖ := by
    simp only [hΨga]; rw [linearPart_map, hgR]
  have hFibg : Desingularization.SemistableReduction.RegularModels.HullDynamics.IsFibration B y η Ψg := ((hLinearPartNormMaximal Ψg hctr).2 hlin.ge)
  have hid : ∀ f : MvPowerSeries (Fin m) Q, map ((AlgHom.id k Q : Q →ₐ[k] Q) : Q →+* Q) f = f := fun f => by
    ext I; simp [coeff_map]
  have hidc : (AlgHom.id k Q).comp η = η := AlgHom.id_comp η
  obtain ⟨τ, hτ, hτeq⟩ := hFib.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin m) Ψg (hidc ▸ hctr)
  obtain ⟨τ', hτ', hτ'eq⟩ := hFibg.univ Q (AlgHom.id k Q) (fun x => rfl) (Fin m) Ψ₂ (hidc ▸ hFib.ctr)
  have hτ1 : ∀ a, order 1 (τ a) := fun a => order_eq_one_iff.2 (hτ a).2
  have hτ'1 : ∀ a, order 1 (τ' a) := fun a => order_eq_one_iff.2 (hτ' a).2
  set x := ∑ s, c s • Ψ₂ (h s)
  set xg := ∑ s, g (c s) • Ψ₂ (h s)
  have hx : IsBounded x := hasBoundedCoeffs_linearCombination hFib.ctr.contr c h
  have hxg : IsBounded xg := hasBoundedCoeffs_linearCombination hFib.ctr.contr _ h
  have e1 : map gR x = subst τ xg := by
    rw [map_linearCombination, subst_linearCombination hτ1]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hΨga, hτeq, hid]; rfl
  have e2 : xg = subst τ' (map gR x) := by
    rw [map_linearCombination, subst_linearCombination hτ'1]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hΨga, hτ'eq (h s), hid]; rfl
  apply le_antisymm
  · calc supNorm xg = supNorm (subst τ' (map gR x)) := by rw [← e2]
      _ ≤ supNorm (map gR x) := supNorm_subst_le hτ'1 (fun a => (hτ' a).1) (hasBoundedCoeffs_map gR hgR hx)
      _ = supNorm x := supNorm_map gR hgR x
  · calc supNorm x = supNorm (map gR x) := (supNorm_map gR hgR x).symm
      _ = supNorm (subst τ xg) := by rw [e1]
      _ ≤ supNorm xg := supNorm_subst_le hτ1 (fun a => (hτ a).1) hxg
end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullAlgebraicity
