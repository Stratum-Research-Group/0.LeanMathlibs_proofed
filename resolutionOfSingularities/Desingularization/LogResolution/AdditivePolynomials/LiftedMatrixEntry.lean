import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.AdditivePolynomials.IsometricAutomorphism
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E}
  (Dh : IsometricAutomorphismData U E red φ₂) (hred : IsReductionHomOnIntegral U red) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (hL : EvalSmallIffMemMapIdeal U red φ₁)
  (hφ : ∀ a : coeffValuationSubring U.K', φ₁ (IsLocalRing.residue _ a) = red (U.taylor (a : U.K')))
  {Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))} (F : WeightEchelonBasis U.I Cb)
  (l : Fin F.m → (Fin U.M →₀ ℕ) →₀ Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (Yx : Fin F.m → MvPolynomial (Fin U.M) (coeffValuationSubring U.K'))

noncomputable def residueLift (c : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') : coeffValuationSubring U.K' := Classical.choose (IsLocalRing.residue_surjective c)

lemma residue_residueLift (c : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') : IsLocalRing.residue _ (residueLift c) = c :=
  Classical.choose_spec (IsLocalRing.residue_surjective c)

noncomputable def liftedMatrixEntry (i i' : Fin F.m) : integralSubring U :=
  (l i').sum fun β c => integralTaylorHom U (residueLift c) * (substitutedPolynomial Dh.Θ Dh.cc (Yx i)).coeff β

include hred hL hφ

lemma reductionHom_liftedMatrixEntry (hY : ∀ i, reduceCoeffs U.K' (Yx i) = F.y i) (i i' : Fin F.m) :
    reductionHom hred (liftedMatrixEntry Dh F l Yx i i') = coeffPairing φ₁ (l i') (linearSubst Dh.residueMatrix (map φ₂ (F.y i))) := by
  rw [liftedMatrixEntry, coeffPairing, Finsupp.sum, (reductionHom hred).map_finsetSum, ← hY i, ← Dh.map_reductionHom_eq_linearSubst_residueMatrix hred φ₁ hL]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only []
  rw [map_mul, coeff_map, reductionHom_apply, coe_integralTaylorHom, ← hφ, residue_residueLift]

theorem norm_equiv_sub_liftedMatrixEntry_lt_one (hI : IsReductionKernelIdeal U.K' U.x U.I) (hY : ∀ i, reduceCoeffs U.K' (Yx i) = F.y i)
    (Θ' : Matrix (Fin F.m) (Fin F.m) E) (hΘ' : ∀ i i', Θ' i i' = coeffPairing φ₁ (l i') (linearSubst Dh.residueMatrix (map φ₂ (F.y i))))
    (h3 : ∀ i, linearSubst Dh.residueMatrix (map φ₂ (F.y i)) - ∑ i', C (Θ' i i') * map φ₁ (F.y i') ∈ U.I.map (map φ₁))
    (yt : Fin F.m → U.AA) (hyt : ∀ i, IsCongrLiftModIdeal U.K' U.x U.I (yt i : P) (F.y i)) (i : Fin F.m) :
    ‖Dh.H (U.jA (yt i)) - ∑ i', U.jO (liftedMatrixEntry Dh F l Yx i i') * U.jA (yt i')‖ < 1 := by
  let T : MvPolynomial (Fin U.M) (integralSubring U) :=
    substitutedPolynomial Dh.Θ Dh.cc (Yx i) - ∑ i', C (liftedMatrixEntry Dh F l Yx i i') * map (integralTaylorHom U) (Yx i')
  have hmem : map (reductionHom hred) T ∈ U.I.map (map φ₁) := by
    simp only [T, RingHom.map_sub, (MvPolynomial.map (reductionHom hred)).map_finsetSum, map_mul, map_C, Dh.map_reductionHom_eq_linearSubst_residueMatrix hred φ₁ hL, map_reductionHom_map_integralTaylorHom hred φ₁ hφ, hY,
      reductionHom_liftedMatrixEntry Dh hred φ₁ hL hφ F l Yx hY, ← hΘ']
    exact h3 i
  have hT := (norm_eval₂_frame_lt_one_iff_mem_map_residueIdeal hred φ₁ hL T).2 hmem
  simp only [T, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_C, Dh.eval₂_substitutedPolynomial hred φ₁ hL, eval₂_map_integralTaylorHom] at hT
  have hc : ∀ i, ‖((evalFrame U (Yx i) - yt i : U.AA) : P)‖ < 1 := fun i => by
    push_cast; rw [coe_evalFrame]
    have h1 := IsCongrLiftModIdeal.evalIntegral hI (Yx i)
    rw [hY] at h1
    exact h1.norm_sub_lt_one hI (hyt i)
  exact norm_sub_sum_lt_one_of_congr Dh.H Dh.iso (fun i' => liftedMatrixEntry Dh F l Yx i i') _ _ _ _ (hc i) hc hT
end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
