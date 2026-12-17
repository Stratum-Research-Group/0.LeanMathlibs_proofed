import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LiftingData
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} {E : Type u} [Field E] {red : U.O → E} {φ₂ : residue U.K' →+* E}
  (Dh : LiftingData U E red φ₂) (hred : HasGoodReduction U red) (φ₁ : residue U.K' →+* E) (hL : IsValidLastCoordinate U red φ₁)
  (hφ : ∀ a : valuationField U.K', φ₁ (IsLocalRing.residue _ a) = red (U.taylorExpansion (a : U.K')))
  {Cb : Subalgebra (residue U.K') (MvPolynomial (Fin U.M) (residue U.K'))} (F : CoordinateFrame U.I Cb)
  (l : Fin F.m → (Fin U.M →₀ ℕ) →₀ residue U.K') (Yx : Fin F.m → MvPolynomial (Fin U.M) (valuationField U.K'))

noncomputable def liftReduction (c : residue U.K') : valuationField U.K' := Classical.choose (IsLocalRing.residue_surjective c)

lemma ringLift_spec (c : residue U.K') : IsLocalRing.residue _ (liftReduction c) = c :=
  Classical.choose_spec (IsLocalRing.residue_surjective c)

noncomputable def transitionSeries (i i' : Fin F.m) : integralSubring U :=
  (l i').sum fun β c => taylorExpansionIntegral U (liftReduction c) * (twistedSeries Dh.Θ Dh.cc (Yx i)).coeff β

include hred hL hφ

lemma integralReduction_theta (hY : ∀ i, reduceIntegral U.K' (Yx i) = F.y i) (i i' : Fin F.m) :
    reduceIntegralSubring hred (transitionSeries Dh F l Yx i i') = pairing φ₁ (l i') (substitution Dh.generator (map φ₂ (F.y i))) := by
  rw [transitionSeries, pairing, Finsupp.sum, RingHom.map_finsetSum, ← hY i, ← Dh.reduction_secondDerivative hred φ₁ hL]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only []
  rw [map_mul, coeff_map, integralReduction_apply, taylorExpansion_coe, ← hφ, ringLift_spec]

theorem basic_identity (hI : descendedIdeal U.K' U.x U.I) (hY : ∀ i, reduceIntegral U.K' (Yx i) = F.y i)
    (Θ' : Matrix (Fin F.m) (Fin F.m) E) (hΘ' : ∀ i i', Θ' i i' = pairing φ₁ (l i') (substitution Dh.generator (map φ₂ (F.y i))))
    (h3 : ∀ i, substitution Dh.generator (map φ₂ (F.y i)) - ∑ i', C (Θ' i i') * map φ₁ (F.y i') ∈ U.I.map (map φ₁))
    (yt : Fin F.m → U.AA) (hyt : ∀ i, representationRing U.K' U.x U.I (yt i : P) (F.y i)) (i : Fin F.m) :
    ‖Dh.H (U.jA (yt i)) - ∑ i', U.jO (transitionSeries Dh F l Yx i i') * U.jA (yt i')‖ < 1 := by
  let T : MvPolynomial (Fin U.M) (integralSubring U) :=
    twistedSeries Dh.Θ Dh.cc (Yx i) - ∑ i', C (transitionSeries Dh F l Yx i i') * map (taylorExpansionIntegral U) (Yx i')
  have hmem : map (reduceIntegralSubring hred) T ∈ U.I.map (map φ₁) := by
    simp only [T, RingHom.map_sub, RingHom.map_finsetSum, map_mul, map_C, Dh.reduction_secondDerivative hred φ₁ hL, map_taylorExpansion hred φ₁ hφ, hY,
      integralReduction_theta Dh hred φ₁ hL hφ F l Yx hY, ← hΘ']
    exact h3 i
  have hT := (last_mem_ideal hred φ₁ hL T).2 hmem
  simp only [T, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_C, Dh.eval_secondDerivative hred φ₁ hL, eval_taylorExpansion] at hT
  have hc : ∀ i, ‖((evalAlgebra U (Yx i) - yt i : U.AA) : P)‖ < 1 := fun i => by
    push_cast; rw [evaluation_coe]
    have h1 := representationRing.intCast hI (Yx i)
    rw [hY] at h1
    exact h1.of_norm_sub_lt_one hI (hyt i)
  exact combination_eq Dh.H Dh.iso (fun i' => transitionSeries Dh F l Yx i i') _ _ _ _ (hc i) hc hT
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
