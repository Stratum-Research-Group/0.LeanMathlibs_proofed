import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RestrictedJacobian
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {y : Fin m → L}
  {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

lemma constantCoeff_subst_eq_zero {σ' : Type} {R : Type u} [CommRing R]
    {a : Fin m → MvPowerSeries σ' R} (h0 : ∀ l, constantCoeff (a l) = 0) (f : MvPowerSeries (Fin m) R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs := hasSubst_of_constantCoeff_zero h0
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  rw [e, subst_add hs, subst_C, map_add, MvPowerSeries.constantCoeff_subst_eq_zero hs h0 (by simp)]
  simp

lemma norm_coeff_map {Q : Type u} [NormedField Q] {i : P →+* Q} (hi : iso i) {σ : Type}
    (f : MvPowerSeries σ P) (I : σ →₀ ℕ) : ‖coeff I (map i f)‖ = ‖coeff I f‖ := by
  rw [coeff_map, hi]

lemma hull_inverse (H : Hull η Ψ) : ∃ τ : Fin m → GlobalFrames.series m P, (∀ l, constantCoeff (τ l) = 0) ∧
    (∀ l, IntegralityCondition (τ l)) ∧ ∀ f, subst τ (subst H.hv f) = f := by
  obtain ⟨τ, h0, hI, hs⟩ := exists_subst_inverse H.zero H.le H.jac
  exact ⟨τ, h0, hI, subst_inverse_subst H.zero h0 hs⟩

lemma hull_center (H : Hull η Ψ) (hF : IsFibration B y η Ψ) : IsContraction B η H.ex where
  const h := by rw [← hF.ctr.const h, ← H.eq h, constantCoeff_subst_eq_zero H.zero]
  contr h I := by
    have hc : constantCoeff (H.ex h) = η h := by
      rw [← hF.ctr.const h, ← H.eq h, constantCoeff_subst_eq_zero H.zero]
    by_cases h0 : h = 0
    · subst h0; simp
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, hc]
    · exact (H.cls h h0 I hI).le
  cst b hb := by
    obtain ⟨τ, -, -, hinv⟩ := hull_inverse H
    rw [← hinv (H.ex b), H.eq b, hF.ctr.cst b hb, subst_C]

theorem hull_fiber (H : Hull η Ψ) (hF : IsFibration B y η Ψ) : IsFibration B y η H.ex where
  ctr := hull_center H hF
  et := by
    have := linearPart_subst H.zero (fun a => H.ex (y a))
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
    · exact hasIntegralCoeffs_subst_of_order (fun s => (hτ0 s).2) (fun s => (hτ0 s).1)
        (fun I => by rw [norm_coeff_map (i := (i : P →+* Q)) hi]; exact H.le l I)
    · rw [constantCoeff_subst_eq_zero (fun s => (hτ0 s).2), hm0]
    · rw [hΨ' h, ← H.eq h, map_subst (hasSubst_of_constantCoeff_zero H.zero),
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hm0)
          (hasSubst_of_constantCoeff_zero fun s => (hτ0 s).2)]

lemma subst_sum_hull (H : Hull η Ψ) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    subst H.hv (∑ s, c s • H.ex (h s)) = ∑ s, c s • Ψ (h s) := by
  have hs := hasSubst_of_constantCoeff_zero H.zero
  rw [← substAlgHom_apply hs, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [AlgHom.map_smul_of_tower, substAlgHom_apply, H.eq]

lemma isRestricted_sum_hull (H : Hull η Ψ) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (∑ s, c s • H.ex (h s)) := by
  show _ ∈ restrict (Fin m) P
  exact Subalgebra.sum_mem _ fun s _ => Subalgebra.smul_mem _ (H.restr _) _

theorem hull_supNorm (H : Hull η Ψ) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    supNorm (∑ s, c s • Ψ (h s)) = supNorm (∑ s, c s • H.ex (h s)) := by
  obtain ⟨τ, h0, hI, hinv⟩ := hull_inverse H
  have hb := IsRestricted.hasBoundedCoeffs (isRestricted_sum_hull H c h)
  rw [← subst_sum_hull H c h]
  have h1 := hasBoundedCoeffs_subst H.zero H.le hb
  refine le_antisymm h1.2 ?_
  calc supNorm (∑ s, c s • H.ex (h s)) = supNorm (subst τ (subst H.hv (∑ s, c s • H.ex (h s)))) := by
        rw [hinv]
    _ ≤ _ := (hasBoundedCoeffs_subst h0 hI h1.1).2

noncomputable def fieldMap {Q : Type u} [NormedField Q] [Algebra k Q] (i : P →ₐ[k] Q) {σ : Type}
    (ex : L →ₐ[k] MvPowerSeries σ P) : L →ₐ[k] MvPowerSeries σ Q :=
  { (MvPowerSeries.map (i : P →+* Q)).comp ex.toRingHom with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.commutes, MvPowerSeries.algebraMap_apply, map_C] }

lemma coeffMap_apply {Q : Type u} [NormedField Q] [Algebra k Q] (i : P →ₐ[k] Q) {σ : Type}
    (ex : L →ₐ[k] MvPowerSeries σ P) (h : L) : fieldMap i ex h = map (i : P →+* Q) (ex h) := rfl

lemma map_smul_coeff {Q : Type u} [NormedField Q] (i : P →+* Q) {σ : Type} (a : P)
    (f : MvPowerSeries σ P) : map i (a • f) = i a • map i f := by
  ext I; simp [coeff_smul]

theorem hull_base (H : Hull η Ψ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
    (i : P →ₐ[k] Q) (hi : iso i) (Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q)
    (hΨ' : ∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) :
    ∃ H' : Hull (i.comp η) Ψ', (∀ l, H'.hv l = map (i : P →+* Q) (H.hv l)) ∧
      ∀ h, H'.ex h = map (i : P →+* Q) (H.ex h) := by
  have hi' : iso (i : P →+* Q) := hi
  refine ⟨{ hv := fun l => map (i : P →+* Q) (H.hv l)
            mem := fun l => ?_
            zero := fun l => by rw [constantCoeff_map, H.zero, map_zero]
            le := fun l I => by rw [norm_coeff_map hi']; exact H.le l I
            jac := by rw [linearPart_map, hi', H.jac]
            ex := fieldMap i H.ex
            restr := fun h ε hε => by
              simpa only [coeffMap_apply, norm_coeff_map hi'] using H.restr h ε hε
            eq := fun h => by
              rw [coeffMap_apply, hΨ', ← H.eq h, map_subst (hasSubst_of_constantCoeff_zero H.zero)]
            cls := fun h h0 I hI => by
              rw [coeffMap_apply, norm_coeff_map hi', AlgHom.comp_apply, hi]
              exact H.cls h h0 I hI }, fun l => rfl, fun h => rfl⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (H.mem l)
  rw [← hc, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun h _ => ?_
  rw [map_smul_coeff, ← hΨ']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints
