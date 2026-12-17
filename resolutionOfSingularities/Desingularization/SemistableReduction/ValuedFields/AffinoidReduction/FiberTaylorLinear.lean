import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SphericalCompleteness
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

namespace FiberTaylor

lemma subfield_smul {M : Type u} [Field M] (K' : Subfield M) (c : K') (x : M) :
    c • x = (c : M) * x := by
  rw [Algebra.smul_def]; rfl

lemma map_smul_of_ringHom {σ : Type} {R S : Type u} [CommRing R] [CommRing S] (ι : R →+* S) (c : R)
    (f : MvPowerSeries σ R) : map ι (c • f) = ι c • map ι f := by
  ext I; simp [coeff_map]

lemma sum_smul_sum {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {m r : ℕ}
    (y : Fin m → R) (A : Fin m → Fin r → R) (f : Fin r → M) :
    ∑ b, y b • ∑ l, A b l • f l = ∑ q : Fin m × Fin r, (y q.1 * A q.1 q.2) • f q.2 := by
  rw [Fintype.sum_prod_type]; simp [Finset.smul_sum, smul_smul]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}
  (Y : ChartDatum p η t j hj κ)

theorem hull_map_equiv {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (ι : P →+* Q)
    (hι : ∀ x, ‖ι x‖ = ‖x‖) {ι' : Type*} [Fintype ι'] (c : ι' → Q) (h : ι' → Y.S.M) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • map ι (Y.Hj.ex (h s))) =
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • map ι (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ (h s)))) := by
  obtain ⟨e, Ψ, ⟨c₀, hc₀, hc₀0, hc₀Ψ⟩, hΨ⟩ := Y.Hj_over
  have : CompleteSpace P := completeSpace_of_sphericallyComplete Y.T.big.sph
  obtain ⟨σ', hσa, h1, h2⟩ := isAutomorphism_inv hc₀
  have hσ0 : ∀ l, constantCoeff (σ' l) = 0 := fun l => by
    have := congrArg constantCoeff (h1 l)
    rw [comp_eq_subst hc₀0, constantCoeff_subst_zero hc₀0] at this
    rw [this]; simp
  have hτQ : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map ι (c₀ l)) ∧ constantCoeff (map ι (c₀ l)) = 0 := fun l =>
    ⟨fun I => by rw [coeff_map, hι]; exact (hc₀.1 l).1 I, by rw [constantCoeff_map, hc₀0, map_zero]⟩
  have hσQ : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map ι (σ' l)) ∧ constantCoeff (map ι (σ' l)) = 0 := fun l =>
    ⟨fun I => by rw [coeff_map, hι]; exact (hσa.1 l).1 I, by rw [constantCoeff_map, hσ0, map_zero]⟩
  have hinv : ∀ l, subst (fun l => map ι (σ' l)) (map ι (c₀ l)) = X l := fun l => by
    rw [← map_subst (hasSubst_of_constantCoeff_zero hσ0), ← comp_eq_subst hσ0, h2, map_X]
  have hbd : IsBounded (∑ s, c s • map ι (Y.Hj.ex (h s))) :=
    hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_smul _ (hasBoundedCoeffs_map ι hι (hasBoundedCoeffs_of_isRestricted (Y.Hj.restr _)))
  have hsub : subst (fun l => map ι (c₀ l)) (∑ s, c s • map ι (Y.Hj.ex (h s))) =
      ∑ s, c s • map ι (Ψ (h s)) := by
    have hs : HasSubst (fun l => map ι (c₀ l)) :=
      hasSubst_of_constantCoeff_zero fun l => (hτQ l).2
    rw [← substAlgHom_apply hs, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, substAlgHom_apply, ← map_subst (hasSubst_of_constantCoeff_zero hc₀0), hc₀Ψ]
  rw [← supNorm_subst_eq hτQ hσQ hinv hbd, hsub]
  refine supNorm_congr_equiv e fun I => ?_
  simp [map_sum, coeff_map, hΨ]

theorem fiber_taylor_linear
    (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → SupportedIn {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {ι' : Type*} [Fintype ι'] (c : ι' → P) (hc : ∀ s, c s ∈ Y.Kj) (y : ι' → Y.KKj)
    (hx : ∑ s, c s * (y s : P) ∈ Y.KKj) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.tayj ⟨_, hx⟩) = ∑ s, c s • Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.tayj (y s)) := by
  have e1 : (⟨∑ s, c s * (y s : P), hx⟩ : Y.KKj) =
      ∑ s, (⟨c s, Y.Kj_le (hc s)⟩ : Y.KKj) * y s := by
    apply Subtype.ext; simp
  rw [e1, map_sum, fiber_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, fiber_mul_base _ _ (hOnly _ (hc s)), Y.tayj_c]

theorem supNorm_fiber_taylor (x : Y.KKj) :
    IsBounded (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.tayj x)) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.tayj x)) = ‖(x : P)‖ := by
  have hb : ∀ I, ‖coeff I (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.tayj x))‖ ≤ ‖(x : P)‖ := fun I => by
    rw [coeff_fiber]; exact Y.tayj_le x _
  have hbd : IsBounded (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.tayj x)) := ⟨_, hb⟩
  refine ⟨hbd, le_antisymm (supNorm_le (norm_nonneg _) hb) ?_⟩
  have := norm_coeff_le_supNorm hbd 0
  rwa [coeff_fiber, Finsupp.mapDomain_zero, coeff_zero_eq_constantCoeff_apply, Y.tayj_c] at this

theorem block_eq (E : FieldExtensionData k P) (S' : ChartPredatum p (E.i.comp η) t j) (hBC : IsBaseChange Y.S E S') {r : ℕ}
    (c : Fin r → E.Q) (h' : Fin r → S'.M) (h : Fin r → Y.S.M)
    (hh : ∀ s, ((h' s : S'.M) : K) = h s) :
    blockBound S' hj 0 c h' = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • map (E.i : P →+* E.Q) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ (h s)))) := by
  unfold blockBound
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [fiberAt_zero, hBC.2 (h s) (h' s) (hh s), fiber_map]

end

end FiberTaylor
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
