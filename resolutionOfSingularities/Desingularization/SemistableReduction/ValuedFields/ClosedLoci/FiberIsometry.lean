import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.HullFibers
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {y : Fin m → L}
  {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

lemma supNorm_map_isometry {Q : Type u} [NormedField Q] {i : P →+* Q} (hi : iso i) {σ : Type}
    (f : MvPowerSeries σ P) : supNorm (map i f) = supNorm f := by
  unfold supNorm; congr 1; ext I; exact norm_coeff_map hi f I

lemma isometry_of_mem {g : P ≃ₐ[k] P} (hg : MemValueGroup g) : iso g := fun x => by
  by_cases hx : x = 0
  · simp [hx]
  exact norm_eq_of_norm_sub_lt (hg x hx)

lemma hasBoundedCoeffs_sum_smul {σ : Type} {r : ℕ} (c : Fin r → P) (f : Fin r → MvPowerSeries σ P)
    (hf : ∀ s, IsBounded (f s)) : IsBounded (∑ s, c s • f s) :=
  hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_smul _ (hf s)

lemma map_id {σ : Type} (f : MvPowerSeries σ P) :
    map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) f = f := by
  ext I; simp

lemma supNorm_fiber_le {η' : L →ₐ[k] P} {Ψ₁ Ψ₂ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (h₁ : IsFibration B y η' Ψ₁) (h₂ : IsContraction B η' Ψ₂) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    supNorm (∑ s, c s • Ψ₂ (h s)) ≤ supNorm (∑ s, c s • Ψ₁ (h s)) := by
  have hc : IsContraction B ((AlgHom.id k P).comp η') Ψ₂ := by rw [AlgHom.id_comp]; exact h₂
  obtain ⟨τ, hτ, hΨ⟩ := h₁.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) Ψ₂ hc
  have hs := hasSubst_of_constantCoeff_zero fun s => (hτ s).2
  have e : ∑ s, c s • Ψ₂ (h s) = subst τ (∑ s, c s • Ψ₁ (h s)) := by
    rw [← substAlgHom_apply hs, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AlgHom.map_smul_of_tower, substAlgHom_apply, hΨ, map_id]
  rw [e]
  exact (hasBoundedCoeffs_subst (fun s => (hτ s).2) (fun s => (hτ s).1)
    (hasBoundedCoeffs_sum_smul c _ fun s => ⟨_, h₁.ctr.contr (h s)⟩)).2

lemma supNorm_fiber_eq {η' : L →ₐ[k] P} {Ψ₁ Ψ₂ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (h₁ : IsFibration B y η' Ψ₁) (h₂ : IsFibration B y η' Ψ₂) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    supNorm (∑ s, c s • Ψ₁ (h s)) = supNorm (∑ s, c s • Ψ₂ (h s)) :=
  le_antisymm (supNorm_fiber_le h₂ h₁.ctr c h) (supNorm_fiber_le h₁ h₂.ctr c h)

variable [CompleteSpace P]

lemma eval_det {n : ℕ} {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1)
    (M : Matrix (Fin n) (Fin n) (GlobalFrames.series m P)) (hM : ∀ i j, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (M i j)) :
    evalAt b M.det = (Matrix.of fun i j => evalAt b (M i j)).det := by
  let Mr : Matrix (Fin n) (Fin n) (restrict (Fin m) P) := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = ((restrict (Fin m) P).val : restrict (Fin m) P →+* GlobalFrames.series m P) Mr.det := by
    rw [RingHom.map_det]; rfl
  have h2 : evalAt b M.det = evalRing b hb Mr.det := by rw [h1]; rfl
  rw [h2, RingHom.map_det]; rfl

lemma good_hull (H : Hull η Ψ) (hF : IsFibration B y η Ψ) (hR : IsRelativelySeparating B y) (h : L) : IsAdmissiblePoint H.ex y h :=
  forall_good (k := k) (P := P) (ex := H.ex) B hR.2 (fun b hb j => by rw [(hull_center H hF).cst b hb, MvPowerSeries.pderiv_C]) h

lemma X_mem_span (H : Hull η Ψ) (l : Fin m) :
    (X l : GlobalFrames.series m P) ∈ Submodule.span P (Set.range H.ex) := by
  obtain ⟨τ, h0, -, hinv⟩ := hull_inverse H
  have hs := hasSubst_of_constantCoeff_zero h0
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (H.mem l)
  have e : (X l : GlobalFrames.series m P) = subst τ (H.hv l) := by
    rw [← subst_X (R := P) (S := P) (hasSubst_of_constantCoeff_zero H.zero) l, hinv]
  rw [e, ← hc, Finsupp.sum, ← substAlgHom_apply hs, map_sum]
  refine Submodule.sum_mem _ fun h _ => ?_
  rw [AlgHom.map_smul_of_tower, substAlgHom_apply, ← H.eq h, hinv]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)

theorem norm_linearPart_shift (H : Hull η Ψ) (hF : IsFibration B y η Ψ) (hR : IsRelativelySeparating B y) {b : Fin m → P}
    (hb : ∀ l, ‖b l‖ ≤ 1) :
    ‖linearPart (fun a => shiftHom H.ex H.restr b hb (y a))‖ = ‖linearPart (fun a => Ψ (y a))‖ := by
  obtain ⟨hψ, φ, hφ, h1⟩ := isUnit_jacobian H.ex y H.restr (good_hull H hF hR) (X_mem_span H)
  have e1 : linearPart (fun a => shiftHom H.ex H.restr b hb (y a)) = evalAt b (GlobalFrames.jacobian fun a => H.ex (y a)) := by
    unfold GlobalFrames.jacobian linearPart
    rw [eval_det hb (Matrix.of fun a j => pairing j (H.ex (y a))) (fun a j => isRestricted_partialDeriv j (H.restr _))]
    congr 1; ext a j
    simp only [Matrix.of_apply, shiftHom_apply]
    exact coeff_one_comp_shift hb (H.restr _) j
  have e2 : linearPart (fun a => Ψ (y a)) = linearPart (fun a => H.ex (y a)) * linearPart H.hv := by
    rw [← linearPart_subst H.zero]; simp only [H.eq]
  rw [e1, e2, norm_mul, H.jac, mul_one, norm_evalAt_unit hψ hφ h1 hb, constantCoeff_jacobian]

lemma exists_gap {f : GlobalFrames.series m P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) {c : ℝ} (hc : 0 < c)
    (h : ∀ I, I ≠ 0 → ‖coeff I f‖ < c) : ∃ c' < c, 0 ≤ c' ∧ ∀ I, I ≠ 0 → ‖coeff I f‖ ≤ c' := by
  classical
  set S := (hf (c / 2) (half_pos hc)).toFinset.filter (· ≠ 0) with hS
  have memS : ∀ I, I ≠ 0 → c / 2 ≤ ‖coeff I f‖ → I ∈ S := fun I hI h2 =>
    Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 h2, hI⟩
  by_cases hne : S.Nonempty
  · refine ⟨max (c / 2) (S.sup' hne fun I => ‖coeff I f‖),
      max_lt (by linarith) ((Finset.sup'_lt_iff hne).2 fun I hI => h I (Finset.mem_filter.1 hI).2),
      le_max_of_le_left (by linarith), fun I hI => ?_⟩
    by_cases hIS : c / 2 ≤ ‖coeff I f‖
    · exact le_max_of_le_right (Finset.le_sup' (fun I => ‖coeff I f‖) (memS I hI hIS))
    · exact le_max_of_le_left (not_le.1 hIS).le
  · refine ⟨c / 2, by linarith, by linarith, fun I hI => ?_⟩
    by_contra hIS
    exact hne ⟨I, memS I hI (not_le.1 hIS).le⟩

lemma eval_sub_lt (H : Hull η Ψ) (hF : IsFibration B y η Ψ) {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1)
    {h : L} (h0 : h ≠ 0) : ‖evalAt b (H.ex h) - η h‖ < ‖η h‖ := by
  classical
  have hη : 0 < ‖η h‖ := norm_pos_iff.2 ((map_ne_zero η).2 h0)
  obtain ⟨c', hc', hc0, hle⟩ := exists_gap (H.restr h) hη (H.cls h h0)
  have hc : constantCoeff (H.ex h) = η h := (hull_center H hF).const h
  have h0' : coeff 0 (H.ex h) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial b 0 = constantCoeff (H.ex h) := by simp [monomial_zero]
  have e : evalAt b (H.ex h) - η h =
      ∑' I, (if I = 0 then 0 else coeff I (H.ex h) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial b I) := by
    rw [← hc, eval_eq_tsum, (summable_eval hb (H.restr h)).tsum_eq_add_tsum_ite 0, h0',
      add_sub_cancel_left]
  rw [e]
  refine lt_of_le_of_lt (norm_tsum_le_of_le hc0 fun I => ?_) hc'
  split_ifs with hI
  · simp [hc0]
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomial_le_one hb I)).trans (hle I hI)

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints
