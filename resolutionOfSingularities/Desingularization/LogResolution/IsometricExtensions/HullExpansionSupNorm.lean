import Desingularization.LogResolution.IsometricExtensions.HullExpansion
import Desingularization.LogResolution.IsometricExtensions.PartialDerivativeCombinationPBasis
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslationComposition

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {y : Fin m → L}
  {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

lemma supNorm_map_of_isIsometric {Q : Type u} [NormedField Q] {i : P →+* Q} (hi : IsIsometric i) {σ : Type}
    (f : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.supNorm (map i f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  congr 1
  ext I
  exact norm_coeff_map_of_isIsometric hi f I

lemma isIsometric_of_trivialOnGraded {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) : IsIsometric g := fun x => by
  by_cases hx : x = 0
  · simp [hx]
  · exact norm_eq_of_sub_lt (hg x hx)

lemma hasBoundedCoeffs_sum_smul {σ : Type} {r : ℕ} (c : Fin r → P) (f : Fin r → MvPowerSeries σ P)
    (hf : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f s)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • f s) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf s)

lemma map_coe_algHomId {σ : Type} (f : MvPowerSeries σ P) :
    map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) f = f := by
  ext I
  simp

lemma supNorm_sum_smul_le_of_isContractingPolydisc {η' : L →ₐ[k] P} {Ψ₁ Ψ₂ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (h₁ : IsFiberSystem B y η' Ψ₁) (h₂ : IsContractingPolydisc B η' Ψ₂) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ₂ (h s)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ₁ (h s)) := by
  have hc : IsContractingPolydisc B ((AlgHom.id k P).comp η') Ψ₂ := by
    rw [AlgHom.id_comp]
    exact h₂
  obtain ⟨τ, hτ, hΨ⟩ := h₁.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) Ψ₂ hc
  have hs := hasSubst_of_constantCoeff_zero fun s => (hτ s).2
  have e : ∑ s, c s • Ψ₂ (h s) = subst τ (∑ s, c s • Ψ₁ (h s)) := by
    rw [← substAlgHom_apply hs, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AlgHom.map_smul_of_tower, substAlgHom_apply, hΨ, map_coe_algHomId]
  rw [e]
  exact (hasBoundedCoeffs_subst_and_supNorm_le (fun s => (hτ s).2) (fun s => (hτ s).1)
    (hasBoundedCoeffs_sum_smul c _ fun s => ⟨_, h₁.ctr.contr (h s)⟩)).2

lemma supNorm_sum_smul_eq_of_isFiberSystem {η' : L →ₐ[k] P} {Ψ₁ Ψ₂ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (h₁ : IsFiberSystem B y η' Ψ₁) (h₂ : IsFiberSystem B y η' Ψ₂) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ₁ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ₂ (h s)) :=
  le_antisymm (supNorm_sum_smul_le_of_isContractingPolydisc h₂ h₁.ctr c h) (supNorm_sum_smul_le_of_isContractingPolydisc h₁ h₂.ctr c h)

variable [CompleteSpace P]

lemma evalTsum_det {n : ℕ} {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1)
    (M : Matrix (Fin n) (Fin n) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) (hM : ∀ i j, Desingularization.NonarchimedeanAnalysis.IsRestricted (M i j)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b M.det = (Matrix.of fun i j => Desingularization.NonarchimedeanAnalysis.evalTsum b (M i j)).det := by
  let Mr : Matrix (Fin n) (Fin n) (tateAlgebra (Fin m) P) := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = ((tateAlgebra (Fin m) P).val : tateAlgebra (Fin m) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) Mr.det := by
    rw [RingHom.map_det]
    rfl
  have h2 : Desingularization.NonarchimedeanAnalysis.evalTsum b M.det = evalTateRingHom b hb Mr.det := by
    rw [h1]
    rfl
  rw [h2, RingHom.map_det]
  rfl

lemma pderivCombinationOf_expansion (p : ℕ) [Fact p.Prime] [CharP k p] (H : Hull η Ψ) (hF : IsFiberSystem B y η Ψ) (hR : IsRelativePBasis B y) (h : L) :
    PderivCombinationOf H.ex y h :=
  Desingularization.LogResolution.FiberSystems.PderivCombinationRelativePBasis.pderivCombinationOf_of_isRelativePBasis (k := k) (P := P) (ex := H.ex) p B hR
    (fun b hb j => by rw [(isContractingPolydisc_expansion H hF).cst b hb, MvPowerSeries.pderiv_C]) h

lemma X_mem_span_range_expansion (H : Hull η Ψ) (l : Fin m) :
    (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) ∈ Submodule.span P (Set.range H.ex) := by
  obtain ⟨τ, h0, -, hinv⟩ := exists_subst_inverse_coords H
  have hs := hasSubst_of_constantCoeff_zero h0
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (H.mem l)
  have e : (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) = subst τ (H.hv l) := by
    rw [← subst_X (R := P) (S := P) (hasSubst_of_constantCoeff_zero H.zero) l, hinv]
  rw [e, ← hc, Finsupp.sum, ← substAlgHom_apply hs, map_sum]
  refine Submodule.sum_mem _ fun h _ => ?_
  rw [AlgHom.map_smul_of_tower, substAlgHom_apply, ← H.eq h, hinv]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)

theorem norm_jacobianAtOrigin_translateAlgHom (p : ℕ) [Fact p.Prime] [CharP k p] (H : Hull η Ψ) (hF : IsFiberSystem B y η Ψ) (hR : IsRelativePBasis B y) {b : Fin m → P}
    (hb : ∀ l, ‖b l‖ ≤ 1) :
    ‖jacobianAtOrigin (fun a => translateAlgHom H.ex H.restr b hb (y a))‖ = ‖jacobianAtOrigin (fun a => Ψ (y a))‖ := by
  obtain ⟨hψ, φ, hφ, h1⟩ := isRestricted_jacobian_and_exists_inverse H.ex y H.restr (pderivCombinationOf_expansion p H hF hR) (X_mem_span_range_expansion H)
  have e1 : jacobianAtOrigin (fun a => translateAlgHom H.ex H.restr b hb (y a)) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => H.ex (y a)) := by
    unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian jacobianAtOrigin
    rw [evalTsum_det hb (Matrix.of fun a j => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv j (H.ex (y a))) (fun a j => isRestricted_formalPartialDeriv j (H.restr _))]
    congr 1
    ext a j
    simp only [Matrix.of_apply, translateAlgHom_apply]
    exact coeff_single_one_comp_translate hb (H.restr _) j
  have e2 : jacobianAtOrigin (fun a => Ψ (y a)) = jacobianAtOrigin (fun a => H.ex (y a)) * jacobianAtOrigin H.hv := by
    rw [← jacobianAtOrigin_subst H.zero]
    simp only [H.eq]
  rw [e1, e2, norm_mul, H.jac, mul_one, norm_evalTsum_eq_norm_constantCoeff_of_mul_eq_one hψ hφ h1 hb, constantCoeff_jacobian]

lemma exists_lt_forall_norm_coeff_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) {c : ℝ} (hc : 0 < c)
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

lemma norm_evalTsum_expansion_sub_lt (H : Hull η Ψ) (hF : IsFiberSystem B y η Ψ) {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1)
    {h : L} (h0 : h ≠ 0) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h) - η h‖ < ‖η h‖ := by
  classical
  have hη : 0 < ‖η h‖ := norm_pos_iff.2 ((map_ne_zero η).2 h0)
  obtain ⟨c', hc', hc0, hle⟩ := exists_lt_forall_norm_coeff_le (H.restr h) hη (H.cls h h0)
  have hc : constantCoeff (H.ex h) = η h := (isContractingPolydisc_expansion H hF).const h
  have h0' : coeff 0 (H.ex h) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b 0 = constantCoeff (H.ex h) := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h) - η h =
      ∑' I, (if I = 0 then 0 else coeff I (H.ex h) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I) := by
    rw [← hc, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, (summable_coeff_mul_monomialEval hb (H.restr h)).tsum_eq_add_tsum_ite 0, h0',
      add_sub_cancel_left]
  rw [e]
  refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hc0 fun I => ?_) hc'
  split_ifs with hI
  · simp [hc0]
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialEval_le_one hb I)).trans (hle I hI)

end

end Desingularization.LogResolution.FiberSystems.TranslationComposition
