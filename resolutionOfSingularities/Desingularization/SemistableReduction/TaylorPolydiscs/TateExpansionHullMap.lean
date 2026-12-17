import Desingularization.SemistableReduction.TaylorPolydiscs.RestrictedJacobian
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {y : Fin m → L}
  {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

lemma constantCoeff_subst_of_constantCoeff_eq_zero {σ' : Type} {R : Type u} [CommRing R]
    {a : Fin m → MvPowerSeries σ' R} (h0 : ∀ l, constantCoeff (a l) = 0) (f : MvPowerSeries (Fin m) R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs := hasSubst_of_constantCoeff_zero h0
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  rw [e, subst_add hs, subst_C, map_add, constantCoeff_subst_eq_zero hs h0 (by simp)]
  simp

lemma norm_coeff_map_of_isIsometric {Q : Type u} [NormedField Q] {i : P →+* Q} (hi : IsIsometric i) {σ : Type}
    (f : MvPowerSeries σ P) (I : σ →₀ ℕ) : ‖coeff I (map i f)‖ = ‖coeff I f‖ := by
  rw [coeff_map, hi]

lemma exists_subst_inverse_coords (H : TateExpansionHull η Ψ) : ∃ τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ l, constantCoeff (τ l) = 0) ∧
    (∀ l, CoeffsNormLeOne (τ l)) ∧ ∀ f, subst τ (subst H.hv f) = f := by
  obtain ⟨τ, h0, hI, hs⟩ := exists_subst_eq_X_of_norm_jacobianAtOrigin_eq_one H.zero H.le H.jac
  exact ⟨τ, h0, hI, subst_subst_of_subst_eq_X H.zero h0 hs⟩

lemma isContractiveFiberMap_expansion (H : TateExpansionHull η Ψ) (hF : IsUniversalPolydiscFiber B y η Ψ) : IsContractivePolydiscMap B η H.ex where
  const h := by rw [← hF.ctr.const h, ← H.eq h, constantCoeff_subst_of_constantCoeff_eq_zero H.zero]
  contr h I := by
    have hc : constantCoeff (H.ex h) = η h := by
      rw [← hF.ctr.const h, ← H.eq h, constantCoeff_subst_of_constantCoeff_eq_zero H.zero]
    by_cases h0 : h = 0
    · subst h0; simp
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, hc]
    · exact (H.cls h h0 I hI).le
  cst b hb := by
    obtain ⟨τ, -, -, hinv⟩ := exists_subst_inverse_coords H
    rw [← hinv (H.ex b), H.eq b, hF.ctr.cst b hb, subst_C]

theorem isFiberSystem_expansion (H : TateExpansionHull η Ψ) (hF : IsUniversalPolydiscFiber B y η Ψ) : IsUniversalPolydiscFiber B y η H.ex where
  ctr := isContractiveFiberMap_expansion H hF
  et := by
    have := jacobianAtOrigin_subst H.zero (fun a => H.ex (y a))
    simp only [H.eq] at this
    intro h0
    rw [h0, zero_mul] at this
    exact hF.et this
  univ := by
    intro Q _ _ _ i hi σ' _ Ψ' hc
    obtain ⟨τ0, hτ0, hΨ'⟩ := hF.univ Q i hi σ' Ψ' hc
    have hm0 : ∀ l, constantCoeff (map (i : P →+* Q) (H.hv l)) = 0 := fun l => by
      rw [constantCoeff_map, H.zero, map_zero]
    refine ⟨fun l => subst τ0 (map (i : P →+* Q) (H.hv l)), fun l => ⟨?_, ?_⟩, fun h => ?_⟩
    · exact coeffsNormLeOne_subst_of_constantCoeff_eq_zero (fun s => (hτ0 s).2) (fun s => (hτ0 s).1)
        (fun I => by rw [norm_coeff_map_of_isIsometric (i := (i : P →+* Q)) hi]; exact H.le l I)
    · rw [constantCoeff_subst_of_constantCoeff_eq_zero (fun s => (hτ0 s).2), hm0]
    · rw [hΨ' h, ← H.eq h, map_subst (hasSubst_of_constantCoeff_zero H.zero),
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hm0)
          (hasSubst_of_constantCoeff_zero fun s => (hτ0 s).2)]

lemma subst_coords_sum_smul_expansion (H : TateExpansionHull η Ψ) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    subst H.hv (∑ s, c s • H.ex (h s)) = ∑ s, c s • Ψ (h s) := by
  have hs := hasSubst_of_constantCoeff_zero H.zero
  rw [← substAlgHom_apply hs, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [AlgHom.map_smul_of_tower, substAlgHom_apply, H.eq]

lemma isRestricted_sum_smul_expansion (H : TateExpansionHull η Ψ) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ s, c s • H.ex (h s)) := by
  show _ ∈ tateAlgebra (Fin m) P
  exact Subalgebra.sum_mem _ fun s _ => Subalgebra.smul_mem _ (H.restr _) _

theorem supNorm_sum_smul_eq_sum_smul_expansion (H : TateExpansionHull η Ψ) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H.ex (h s)) := by
  obtain ⟨τ, h0, hI, hinv⟩ := exists_subst_inverse_coords H
  have hb := IsRestricted.isBounded (isRestricted_sum_smul_expansion H c h)
  rw [← subst_coords_sum_smul_expansion H c h]
  have h1 := isBounded_subst_and_supNorm_subst_le H.zero H.le hb
  refine le_antisymm h1.2 ?_
  calc Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H.ex (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (subst τ (subst H.hv (∑ s, c s • H.ex (h s)))) := by
        rw [hinv]
    _ ≤ _ := (isBounded_subst_and_supNorm_subst_le h0 hI h1.1).2

noncomputable def mapCoeffs {Q : Type u} [NormedField Q] [Algebra k Q] (i : P →ₐ[k] Q) {σ : Type}
    (ex : L →ₐ[k] MvPowerSeries σ P) : L →ₐ[k] MvPowerSeries σ Q :=
  { (MvPowerSeries.map (i : P →+* Q)).comp ex.toRingHom with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.commutes, MvPowerSeries.algebraMap_apply, map_C] }

lemma mapCoeffs_apply {Q : Type u} [NormedField Q] [Algebra k Q] (i : P →ₐ[k] Q) {σ : Type}
    (ex : L →ₐ[k] MvPowerSeries σ P) (h : L) : mapCoeffs i ex h = map (i : P →+* Q) (ex h) := rfl

lemma map_smul_eq {Q : Type u} [NormedField Q] (i : P →+* Q) {σ : Type} (a : P)
    (f : MvPowerSeries σ P) : map i (a • f) = i a • map i f := by
  ext I; simp [coeff_smul]

theorem exists_tateExpansionHull_map_of_isIsometric (H : TateExpansionHull η Ψ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
    (i : P →ₐ[k] Q) (hi : IsIsometric i) (Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q)
    (hΨ' : ∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) :
    ∃ H' : TateExpansionHull (i.comp η) Ψ', (∀ l, H'.hv l = map (i : P →+* Q) (H.hv l)) ∧
      ∀ h, H'.ex h = map (i : P →+* Q) (H.ex h) := by
  have hi' : IsIsometric (i : P →+* Q) := hi
  refine ⟨{ hv := fun l => map (i : P →+* Q) (H.hv l)
            mem := fun l => ?_
            zero := fun l => by rw [constantCoeff_map, H.zero, map_zero]
            le := fun l I => by rw [norm_coeff_map_of_isIsometric hi']; exact H.le l I
            jac := by rw [jacobianAtOrigin_map, hi', H.jac]
            ex := mapCoeffs i H.ex
            restr := fun h ε hε => by
              simpa only [mapCoeffs_apply, norm_coeff_map_of_isIsometric hi'] using H.restr h ε hε
            eq := fun h => by
              rw [mapCoeffs_apply, hΨ', ← H.eq h, map_subst (hasSubst_of_constantCoeff_zero H.zero)]
            cls := fun h h0 I hI => by
              rw [mapCoeffs_apply, norm_coeff_map_of_isIsometric hi', AlgHom.comp_apply, hi]
              exact H.cls h h0 I hI }, fun l => rfl, fun h => rfl⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (H.mem l)
  rw [← hc, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun h _ => ?_
  rw [map_smul_eq, ← hΨ']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)

end

end Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation
