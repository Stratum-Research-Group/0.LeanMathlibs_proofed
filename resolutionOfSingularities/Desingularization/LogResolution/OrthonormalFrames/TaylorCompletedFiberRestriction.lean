import Desingularization.LogResolution.OrthonormalFrames.SphericallyCompleteOrthogonalBasis
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

namespace FiberBlockNorm

lemma subfield_smul_eq_mul {M : Type u} [Field M] (K' : Subfield M) (c : K') (x : M) :
    c • x = (c : M) * x := by
  rw [Algebra.smul_def]; rfl

lemma map_smul_eq_smul_map {σ : Type} {R S : Type u} [CommRing R] [CommRing S] (ι : R →+* S) (c : R)
    (f : MvPowerSeries σ R) : map ι (c • f) = ι c • map ι f := by
  ext I; simp [coeff_map]

lemma sum_smul_sum_eq_sum_prod {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {m r : ℕ}
    (y : Fin m → R) (A : Fin m → Fin r → R) (f : Fin r → M) :
    ∑ b, y b • ∑ l, A b l • f l = ∑ q : Fin m × Fin r, (y q.1 * A q.1 q.2) • f q.2 := by
  rw [Fintype.sum_prod_type]; simp [Finset.smul_sum, smul_smul]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}
  (Y : DescentLevel p η t j hj κ)

theorem supNorm_sum_map_expansion_eq_restrictToFiber {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (ι : P →+* Q)
    (hι : ∀ x, ‖ι x‖ = ‖x‖) {ι' : Type*} [Fintype ι'] (c : ι' → Q) (h : ι' → Y.S.M) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • map ι (Y.Hj.ex (h s))) =
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • map ι (restrictToFiber (j := j) (Y.S.Φ (h s)))) := by
  obtain ⟨e, Ψ, ⟨c₀, hc₀, hc₀0, hc₀Ψ⟩, hΨ⟩ := Y.Hj_over
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  obtain ⟨σ', hσa, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hc₀
  have hσ0 : ∀ l, constantCoeff (σ' l) = 0 := fun l => by
    have := congrArg constantCoeff (h1 l)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hc₀0, constantCoeff_subst_of_constantCoeff_eq_zero hc₀0] at this
    rw [this]; simp
  have hτQ : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map ι (c₀ l)) ∧ constantCoeff (map ι (c₀ l)) = 0 := fun l =>
    ⟨fun I => by rw [coeff_map, hι]; exact (hc₀.1 l).1 I, by rw [constantCoeff_map, hc₀0, map_zero]⟩
  have hσQ : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map ι (σ' l)) ∧ constantCoeff (map ι (σ' l)) = 0 := fun l =>
    ⟨fun I => by rw [coeff_map, hι]; exact (hσa.1 l).1 I, by rw [constantCoeff_map, hσ0, map_zero]⟩
  have hinv : ∀ l, subst (fun l => map ι (σ' l)) (map ι (c₀ l)) = X l := fun l => by
    rw [← map_subst (hasSubst_of_constantCoeff_zero hσ0), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hσ0, h2, map_X]
  have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • map ι (Y.Hj.ex (h s))) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_map ι hι (hasBoundedCoeffs_of_isRestricted (Y.Hj.restr _)))
  have hsub : subst (fun l => map ι (c₀ l)) (∑ s, c s • map ι (Y.Hj.ex (h s))) =
      ∑ s, c s • map ι (Ψ (h s)) := by
    have hs : HasSubst (fun l => map ι (c₀ l)) :=
      hasSubst_of_constantCoeff_zero fun l => (hτQ l).2
    rw [← MvPowerSeries.substAlgHom_apply hs, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, MvPowerSeries.substAlgHom_apply, ← map_subst (hasSubst_of_constantCoeff_zero hc₀0), hc₀Ψ]
  rw [← supNorm_subst_eq_of_inverse hτQ hσQ hinv hbd, hsub]
  refine supNorm_congr_equiv e fun I => ?_
  simp [map_sum, coeff_map, hΨ]

theorem restrictToFiber_taylorCompleted_sum
    (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {ι' : Type*} [Fintype ι'] (c : ι' → P) (hc : ∀ s, c s ∈ Y.Kj) (y : ι' → Y.KKj)
    (hx : ∑ s, c s * (y s : P) ∈ Y.KKj) :
    restrictToFiber (j := j) (Y.tayj ⟨_, hx⟩) = ∑ s, c s • restrictToFiber (j := j) (Y.tayj (y s)) := by
  have e1 : (⟨∑ s, c s * (y s : P), hx⟩ : Y.KKj) =
      ∑ s, (⟨c s, Y.Kj_le (hc s)⟩ : Y.KKj) * y s := by
    apply Subtype.ext; simp
  rw [e1, map_sum, restrictToFiber_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, restrictToFiber_mul_of_varsSubset _ _ (hOnly _ (hc s)), Y.tayj_c]

theorem supNorm_restrictToFiber_taylorCompleted (x : Y.KKj) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictToFiber (j := j) (Y.tayj x)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (restrictToFiber (j := j) (Y.tayj x)) = ‖(x : P)‖ := by
  have hb : ∀ I, ‖coeff I (restrictToFiber (j := j) (Y.tayj x))‖ ≤ ‖(x : P)‖ := fun I => by
    rw [coeff_restrictToFiber]; exact Y.tayj_le x _
  have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictToFiber (j := j) (Y.tayj x)) := ⟨_, hb⟩
  refine ⟨hbd, le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) hb) ?_⟩
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hbd 0
  rwa [coeff_restrictToFiber, Finsupp.mapDomain_zero, coeff_zero_eq_constantCoeff_apply, Y.tayj_c] at this

theorem blockNorm_eq_supNorm_sum_restrictToFiber (E : BigIsometricExtension k P) (S' : TangentModelData p (E.i.comp η) t j) (hBC : IsBaseChange Y.S E S') {r : ℕ}
    (c : Fin r → E.Q) (h' : Fin r → S'.M) (h : Fin r → Y.S.M)
    (hh : ∀ s, ((h' s : S'.M) : K) = h s) :
    blockNorm S' hj 0 c h' = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • map (E.i : P →+* E.Q) (restrictToFiber (j := j) (Y.S.Φ (h s)))) := by
  unfold blockNorm
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [fiberAt_zero, hBC.2 (h s) (h' s) (hh s), restrictToFiber_map]

end

end FiberBlockNorm
end Desingularization.LogResolution.DeckTransformations
