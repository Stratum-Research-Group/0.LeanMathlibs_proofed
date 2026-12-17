import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.Specialization
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockConjugacy
open Polynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields UniqueFactorizationMonoid
open scoped Classical

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem orbitProd_isIntegral {p : ℕ} [Fact p.Prime] (hU : HullDynamics.universalExtension.{u}) : muOrbit.{u} p := by
  intro H _ _ _ _ P K' Kc Pc m w y hmaxi hK'P hsph hcard1 hcard2 hG hKc hy hPc mc fc hmc hfc
    ω ρ hω hroot
  have : CompleteSpace P := Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete.completeSpace_of_sphericallyComplete hmaxi.sph
  have hyi : IsIntegral Kc y := hy.isIntegral
  have hle := completedBase_le_closedSubfield hK'P hKc hPc
  have hfc' : ∀ i, IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
      (((minpoly Pc y).coeff i : Pc) : H) = evalAt w (MvPowerSeries.map P.subtype (fc i)) :=
    fun i => ⟨(hfc i).1, (hfc i).2.1, (hfc i).2.2.symm⟩
  set T := (evaluation hG).range with hT
  set muH := (muPolynomial hle y).map Pc.subtype with hmuH
  have hmuc : ∀ i, muH.coeff i = (((minpoly Kc y).coeff i : Kc) : H) := fun i => by
    rw [hmuH, coeff_map]; unfold muPolynomial; rw [coeff_map]; rfl
  have hmuT : ∀ i, muH.coeff i ∈ T := fun i =>
    ⟨⟨mc i, (hmc i).1⟩, by rw [evalMap_apply, hmuc]; exact (hmc i).2⟩
  have horb : ∀ q ∈ normalizedFactors (muPolynomial hle y), q ∈ orbit hG hPc hle y (K' := K') := fun q hq =>
    factorSet_mem_orbit (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc hle y hyi fc hfc' q hq
  have htw : ∀ (g : P ≃+* P) (hg : MemGamma P K' g) (i : ℕ),
      (((minpoly Pc y).map (hatEquiv hG Pc hPc g hg).toRingHom).map Pc.subtype).coeff i =
        evaluation hG ⟨_, isRestricted_twist g hg.1 (fc i) (hfc i).1⟩ := by
    intro g hg i
    rw [evalMap_apply, coeff_map, coeff_twist hG hPc y fc hfc' g hg i]
    rfl
  have hqT : ∀ q ∈ normalizedFactors (muPolynomial hle y), ∀ i, (q.map Pc.subtype).coeff i ∈ T := by
    intro q hq i
    obtain ⟨g, hg, rfl⟩ := ((mem_orbit hG hPc hle y).1 (horb q hq)).2
    exact ⟨_, (htw g hg i).symm⟩
  have e1 : muH = ((normalizedFactors (muPolynomial hle y)).map fun q => q.map Pc.subtype).prod := by
    rw [hmuH]
    conv_lhs => rw [orbitProd_eq_prod hle y hyi]
    rw [Polynomial.map_multiset_prod]
  have hprod : lift T muH =
      ((normalizedFactors (muPolynomial hle y)).map fun q => lift T (q.map Pc.subtype)).prod := by
    apply Polynomial.map_injective T.subtype Subtype.val_injective
    rw [lift_map T muH hmuT, Polynomial.map_multiset_prod, Multiset.map_map, e1]
    congr 1
    apply Multiset.map_congr rfl
    intro q hq
    simp only [Function.comp_apply]
    exact (lift_map T _ (hqT q hq)).symm
  have hsp : ∀ (F : H[X]) (hF : ∀ i, F.coeff i ∈ T) (c : ℕ → baseRing P m)
      (hc : ∀ i, evaluation hG (c i) = F.coeff i) (i : ℕ),
      ((lift T F).map (specialization hG ω hω)).coeff i = evalAt ω (c i).1 := by
    intro F hF c hc i
    rw [coeff_map, coeff_lift T F hF i]
    have : (⟨F.coeff i, hF i⟩ : T) = ⟨evaluation hG (c i), ⟨c i, rfl⟩⟩ := Subtype.ext (hc i).symm
    rw [this]
    exact specialize_apply hG ω hω (c i) ⟨c i, rfl⟩
  have hdeg : ∀ (F : H[X]) (hF : ∀ i, F.coeff i ∈ T),
      ((lift T F).map (specialization hG ω hω)).natDegree < F.natDegree + 1 := fun F hF =>
    Nat.lt_succ_of_le ((natDegree_map_le).trans (natDegree_lift T F hF).le)
  have hmudeg : muH.natDegree = (minpoly Kc y).natDegree := by
    rw [hmuH, natDegree_map_eq_of_injective Subtype.val_injective]
    unfold muPolynomial
    exact natDegree_map_eq_of_injective (Subfield.inclusion hle).injective _
  have h0 : ((lift T muH).map (specialization hG ω hω)).eval ρ = 0 := by
    rw [eval_eq_sum_range' (hmudeg ▸ hdeg muH hmuT)]
    rw [← hroot]
    apply Finset.sum_congr rfl
    intro i _
    rw [hsp muH hmuT (fun i => ⟨mc i, (hmc i).1⟩)
      (fun i => by rw [evalMap_apply, hmuc]; exact (hmc i).2) i]
  rw [hprod, Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map,
    Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  obtain ⟨q, hq, hzq⟩ := h0
  obtain ⟨g, hg, rfl⟩ := ((mem_orbit hG hPc hle y).1 (horb q hq)).2
  refine ⟨g, fun x => hg.1 x, fun x hx => Subtype.ext (hg.2 x hx), ?_⟩
  simp only [Function.comp_apply] at hzq
  set F := ((minpoly Pc y).map (hatEquiv hG Pc hPc g hg).toRingHom).map Pc.subtype with hF
  have hFdeg : F.natDegree = (minpoly Pc y).natDegree := by
    rw [hF, natDegree_map_eq_of_injective Subtype.val_injective,
      natDegree_map_eq_of_injective (f := (hatEquiv hG Pc hPc g hg).toRingHom)
        (hatEquiv hG Pc hPc g hg).injective]
  rw [eval_eq_sum_range' (hFdeg ▸ hdeg F (hqT _ hq))] at hzq
  rw [← hzq]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsp F (hqT _ hq) (fun i => ⟨_, isRestricted_twist g hg.1 (fc i) (hfc i).1⟩)
    (fun i => (htw g hg i).symm) i]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
