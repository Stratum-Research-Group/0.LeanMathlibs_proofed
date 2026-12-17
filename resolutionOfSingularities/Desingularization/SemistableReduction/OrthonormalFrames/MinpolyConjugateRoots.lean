import Desingularization.SemistableReduction.OrthonormalFrames.PolydiscSpecialization
import Desingularization.SemistableReduction.InitialFrames.FiniteTatePresentations
open Polynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames.PerfectClosureApproximation UniqueFactorizationMonoid
open scoped Classical

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames

theorem rootOfMinpolyConjugate_of_isometryExtends {p : ℕ} [Fact p.Prime] (hU : UniversalPolydiscs.IsometryExtends.{u}) : RootOfMinpolyConjugate.{u} p := by
  intro H _ _ _ _ P K' Kc Pc m w y hmaxi hK'P hsph hcard1 hcard2 hG hKc hy hPc mc fc hmc hfc
    ω ρ hω hroot
  have : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hmaxi.sph
  have hyi : IsIntegral Kc y := hy.isIntegral
  have hle := closure_adjoinSubfield_le hK'P hKc hPc
  have hfc' : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
      (((minpoly Pc y).coeff i : Pc) : H) = Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map P.subtype (fc i)) :=
    fun i => ⟨(hfc i).1, (hfc i).2.1, (hfc i).2.2.symm⟩
  set T := (evalAtPoint hG).range with hT
  set muH := (minpolyMap hle y).map Pc.subtype with hmuH
  have hmuc : ∀ i, muH.coeff i = (((minpoly Kc y).coeff i : Kc) : H) := fun i => by
    rw [hmuH, coeff_map]; unfold minpolyMap; rw [coeff_map]; rfl
  have hmuT : ∀ i, muH.coeff i ∈ T := fun i =>
    ⟨⟨mc i, (hmc i).1⟩, by rw [evalAtPoint_apply, hmuc]; exact (hmc i).2⟩
  have horb : ∀ q ∈ normalizedFactors (minpolyMap hle y), q ∈ minpolyOrbit hG hPc hle y (K' := K') := fun q hq =>
    mem_minpolyOrbit_of_mem_normalizedFactors (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc hle y hyi fc hfc' q hq
  have htw : ∀ (g : P ≃+* P) (hg : IsIsometricFixing P K' g) (i : ℕ),
      (((minpoly Pc y).map (closureRingEquiv hG Pc hPc g hg).toRingHom).map Pc.subtype).coeff i =
        evalAtPoint hG ⟨_, isRestr_map_of_norm_eq g hg.1 (fc i) (hfc i).1⟩ := by
    intro g hg i
    rw [evalAtPoint_apply, coeff_map, minpoly_map_closureRingEquiv_coeff hG hPc y fc hfc' g hg i]
    rfl
  have hqT : ∀ q ∈ normalizedFactors (minpolyMap hle y), ∀ i, (q.map Pc.subtype).coeff i ∈ T := by
    intro q hq i
    obtain ⟨g, hg, rfl⟩ := ((mem_minpolyOrbit_iff hG hPc hle y).1 (horb q hq)).2
    exact ⟨_, (htw g hg i).symm⟩
  have e1 : muH = ((normalizedFactors (minpolyMap hle y)).map fun q => q.map Pc.subtype).prod := by
    rw [hmuH]
    conv_lhs => rw [minpolyMap_eq_prod_normalizedFactors hle y hyi]
    rw [Polynomial.map_multiset_prod]
  have hprod : liftOfCoeffMem T muH =
      ((normalizedFactors (minpolyMap hle y)).map fun q => liftOfCoeffMem T (q.map Pc.subtype)).prod := by
    apply Polynomial.map_injective T.subtype Subtype.val_injective
    rw [liftOfCoeffMem_map_subtype T muH hmuT, Polynomial.map_multiset_prod, Multiset.map_map, e1]
    congr 1
    apply Multiset.map_congr rfl
    intro q hq
    simp only [Function.comp_apply]
    exact (liftOfCoeffMem_map_subtype T _ (hqT q hq)).symm
  have hsp : ∀ (F : H[X]) (hF : ∀ i, F.coeff i ∈ T) (c : ℕ → restrictedSubring P m)
      (hc : ∀ i, evalAtPoint hG (c i) = F.coeff i) (i : ℕ),
      ((liftOfCoeffMem T F).map (specialization hG ω hω)).coeff i = Desingularization.NonarchimedeanAnalysis.evalTsum ω (c i).1 := by
    intro F hF c hc i
    rw [coeff_map, coeff_liftOfCoeffMem T F hF i]
    have : (⟨F.coeff i, hF i⟩ : T) = ⟨evalAtPoint hG (c i), ⟨c i, rfl⟩⟩ := Subtype.ext (hc i).symm
    rw [this]
    exact specialization_apply hG ω hω (c i) ⟨c i, rfl⟩
  have hdeg : ∀ (F : H[X]) (hF : ∀ i, F.coeff i ∈ T),
      ((liftOfCoeffMem T F).map (specialization hG ω hω)).natDegree < F.natDegree + 1 := fun F hF =>
    Nat.lt_succ_of_le ((natDegree_map_le).trans (natDegree_liftOfCoeffMem T F hF).le)
  have hmudeg : muH.natDegree = (minpoly Kc y).natDegree := by
    rw [hmuH, natDegree_map_eq_of_injective Subtype.val_injective]
    unfold minpolyMap
    exact natDegree_map_eq_of_injective (Subfield.inclusion hle).injective _
  have h0 : ((liftOfCoeffMem T muH).map (specialization hG ω hω)).eval ρ = 0 := by
    rw [eval_eq_sum_range' (hmudeg ▸ hdeg muH hmuT)]
    rw [← hroot]
    apply Finset.sum_congr rfl
    intro i _
    rw [hsp muH hmuT (fun i => ⟨mc i, (hmc i).1⟩)
      (fun i => by rw [evalAtPoint_apply, hmuc]; exact (hmc i).2) i]
  rw [hprod, Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map,
    Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  obtain ⟨q, hq, hzq⟩ := h0
  obtain ⟨g, hg, rfl⟩ := ((mem_minpolyOrbit_iff hG hPc hle y).1 (horb q hq)).2
  refine ⟨g, fun x => hg.1 x, fun x hx => Subtype.ext (hg.2 x hx), ?_⟩
  simp only [Function.comp_apply] at hzq
  set F := ((minpoly Pc y).map (closureRingEquiv hG Pc hPc g hg).toRingHom).map Pc.subtype with hF
  have hFdeg : F.natDegree = (minpoly Pc y).natDegree := by
    rw [hF, natDegree_map_eq_of_injective Subtype.val_injective,
      natDegree_map_eq_of_injective (f := (closureRingEquiv hG Pc hPc g hg).toRingHom)
        (closureRingEquiv hG Pc hPc g hg).injective]
  rw [eval_eq_sum_range' (hFdeg ▸ hdeg F (hqT _ hq))] at hzq
  rw [← hzq]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsp F (hqT _ hq) (fun i => ⟨_, isRestr_map_of_norm_eq g hg.1 (fc i) (hfc i).1⟩)
    (fun i => (htw g hg i).symm) i]

end Desingularization.SemistableReduction.AffinoidFrames
