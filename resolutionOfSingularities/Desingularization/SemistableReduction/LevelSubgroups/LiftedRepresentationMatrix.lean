import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.LevelSubgroups.AutomorphismLifts
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FrameSetting k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E}
  (Dh : AutomorphismLiftData U E red φ₂) (hred : IsReductionHom U red) (φ₁ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E) (hL : ReductionDetectsIdeal U red φ₁)
  (hφ : ∀ a : valuationSubring U.K', φ₁ (IsLocalRing.residue _ a) = red (U.taylor (a : U.K')))
  {Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))} (F : WeightEchelonBasis U.I Cb)
  (l : Fin F.m → (Fin U.M →₀ ℕ) →₀ Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (Yx : Fin F.m → MvPolynomial (Fin U.M) (valuationSubring U.K'))

noncomputable def residueLift (c : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') : valuationSubring U.K' := Classical.choose (IsLocalRing.residue_surjective c)

lemma residue_residueLift (c : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') : IsLocalRing.residue _ (residueLift c) = c :=
  Classical.choose_spec (IsLocalRing.residue_surjective c)

noncomputable def liftedRepMatrix (i i' : Fin F.m) : integralSubring U :=
  (l i').sum fun β c => taylorHom U (residueLift c) * (substitutedPolynomial Dh.Θ Dh.cc (Yx i)).coeff β

include hred hL hφ

lemma reductionHom_liftedRepMatrix (hY : ∀ i, reduceIntegral U.K' (Yx i) = F.y i) (i i' : Fin F.m) :
    reductionHom hred (liftedRepMatrix Dh F l Yx i i') = coeffPairing φ₁ (l i') (linearSubst Dh.residueMatrix (map φ₂ (F.y i))) := by
  rw [liftedRepMatrix, coeffPairing, Finsupp.sum, RingHom.map_finsetSum, ← hY i, ← Dh.map_reductionHom_eq_residueMatrix hred φ₁ hL]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only []
  rw [map_mul, coeff_map, reductionHom_apply, coe_taylorHom, ← hφ, residue_residueLift]

theorem norm_ringEquiv_sub_liftedRepMatrix_sum_lt_one (hI : DescribesIdeal U.K' U.x U.I) (hY : ∀ i, reduceIntegral U.K' (Yx i) = F.y i)
    (Θ' : Matrix (Fin F.m) (Fin F.m) E) (hΘ' : ∀ i i', Θ' i i' = coeffPairing φ₁ (l i') (linearSubst Dh.residueMatrix (map φ₂ (F.y i))))
    (h3 : ∀ i, linearSubst Dh.residueMatrix (map φ₂ (F.y i)) - ∑ i', C (Θ' i i') * map φ₁ (F.y i') ∈ U.I.map (map φ₁))
    (yt : Fin F.m → U.AA) (hyt : ∀ i, IsLiftModIdeal U.K' U.x U.I (yt i : P) (F.y i)) (i : Fin F.m) :
    ‖Dh.H (U.jA (yt i)) - ∑ i', U.jO (liftedRepMatrix Dh F l Yx i i') * U.jA (yt i')‖ < 1 := by
  let T : MvPolynomial (Fin U.M) (integralSubring U) :=
    substitutedPolynomial Dh.Θ Dh.cc (Yx i) - ∑ i', C (liftedRepMatrix Dh F l Yx i i') * map (taylorHom U) (Yx i')
  have hmem : map (reductionHom hred) T ∈ U.I.map (map φ₁) := by
    simp only [T, RingHom.map_sub, RingHom.map_finsetSum, map_mul, map_C, Dh.map_reductionHom_eq_residueMatrix hred φ₁ hL, map_reductionHom_map_taylorHom hred φ₁ hφ, hY,
      reductionHom_liftedRepMatrix Dh hred φ₁ hL hφ F l Yx hY, ← hΘ']
    exact h3 i
  have hT := (norm_eval₂_lt_one_iff_map_mem hred φ₁ hL T).2 hmem
  simp only [T, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_C, Dh.eval₂_substitutedPolynomial_eq_ringEquiv hred φ₁ hL, eval₂_map_taylorHom] at hT
  have hc : ∀ i, ‖((evalFrame U (Yx i) - yt i : U.AA) : P)‖ < 1 := fun i => by
    push_cast; rw [coe_evalFrame]
    have h1 := IsLiftModIdeal.evalIntegral_reduceIntegral hI (Yx i)
    rw [hY] at h1
    exact h1.norm_sub_lt_one hI (hyt i)
  exact norm_map_sub_sum_lt_one_of_norm_sub_lt_one Dh.H Dh.iso (fun i' => liftedRepMatrix Dh F l Yx i i') _ _ _ _ (hc i) hc hT
end
end Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
