import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ClassSumNonvanishing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ClassSumNonunitMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartBaseChangeRelations
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialValuation

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

universe u

section

variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {p : ℕ} [Fact p.Prime]
  {κd : Type u} [Field κd] [CharP κd p] {redd : Λ →+* κd} {eed md : ℕ} {sbd : Fin eed → Λ} {td : Fin md → Λ} {phd : Λ →+* Λ}
  {A : Subalgebra Λ K} {r : ℕ} {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

theorem monoidAlgebraLift_eq_zero_of_evalMonomials_eq_zero (hBC : ToricChartBaseChangeRelations Λ) (hB : FrobeniusLiftBase Λ p κd redd sbd td phd) (hpu : ¬ IsUnit (p : Λ))
    (T : SubalgebraToricChart p A Q e α) (hQ'T : IsToric Q') (hQQ' : Q ≤ Q') (hα' : IsInterior Q' α)
    {W : Type u} [CommRing W] (θ : A →+* W) (χ : Multiplicative Q' →* W)
    (hχ : ∀ q (hq : q ∈ Q), χ (Multiplicative.ofAdd ⟨q, hQQ' hq⟩) = θ ⟨unitMonomial e q, T.emem q hq⟩)
    (f : AddMonoidAlgebra A Q') (hf : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.evalMonomials A Q' e f = 0) : monoidAlgebraLift θ χ f = 0 := by
  rw [evalMonomials_eq_sum] at hf
  have key := hBC p κd redd eed md sbd td phd hB K A Q Q' e α hpu T hQ'T hQQ' hα' W θ χ
    (fun q hq _ => hχ q hq)
    f.coeff.support f.coeff (by rw [← hf]; exact Finset.sum_congr rfl (fun q _ => mul_comm _ _))
  rw [monoidAlgebraLift_eq_sum, ← key]
  exact Finset.sum_congr rfl (fun q _ => mul_comm _ _)

end

theorem classSumNotMemNonunitMonomialIdeal_of_baseChange {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] (hM : ToricChartMonomialProperties Λ) (hBC : ToricChartBaseChangeRelations Λ) :
    ClassSumNotMemNonunitMonomialIdeal Λ := by
  classical
  intro p _ κ₀ _ _ red ee m sb t ph hB K _ _ _ A A' r Q Q' e α hpu T T' hQQ' hA' R hR R' hR' hRR' s h hEx c q₀ hq₀ hcs hc hH
  obtain ⟨P, hP, rfl⟩ := hR
  obtain ⟨P', hP', rfl⟩ := hR'
  have hF := faceOf_unitExponents (P' := P') hA'
  obtain ⟨dd, κ, sec, hκs, hker⟩ := exists_linearMap_section_ker_eq_span_inter hF hQQ' T.toric.2.1
  have hq₀c : q₀ ∈ c := (hc q₀ hq₀).2 (by rw [sub_self, unitMonomial_zero]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.isUnitIn_one _)
  have hcl : ∀ q ∈ c, q - q₀ ∈ Submodule.span ℤ (unitFaceOfLocalization A' P' e Q') := fun q hq =>
    sub_mem_span_of_isUnitIn_unitMonomial_sub hM hB hpu T' ⟨P', hP', rfl⟩ (hQQ' (hEx.1 (hcs hq))) (hQQ' (hEx.1 hq₀)) ((hc q (hcs hq)).1 hq)
  obtain ⟨w, hwF, hw⟩ := exists_add_mem_of_mem_span hF c (fun q => q - q₀) hcl
  obtain ⟨β, hβP, hβ⟩ := exists_mul_mem_of_mem_localizationAt hP c h (fun q hq => (hEx.2.2 q (hcs hq)).1)
  obtain ⟨d, hd, hdH⟩ := exists_mul_mem_spanIn_of_mem_spanIn_localizationAt hP' hH
  have hG : ∀ a ∈ Q', ∀ b ∈ {m | m ∈ Q' ∧ m ∉ unitFaceOfLocalization A' P' e Q'}, a + b ∈ {m | m ∈ Q' ∧ m ∉ unitFaceOfLocalization A' P' e Q'} :=
    fun a ha b hb => ⟨Q'.add_mem ha hb.1, fun h' => hb.2 ((hF.add a ha b hb.1).1 h').2⟩
  have hdH' : (d : K) * (∑ q ∈ c, unitMonomial e (q - q₀) * h q) ∈
      spanIn A' {y | ∃ m ∈ Q', m ∈ {m | m ∈ Q' ∧ m ∉ unitFaceOfLocalization A' P' e Q'} ∧ y = unitMonomial e m} := by
    refine spanIn_mono ?_ hdH
    rintro f ⟨q, hq, rfl, hn⟩
    exact ⟨q, hq, ⟨hq, fun h' => hn.2 h'.2⟩, rfl⟩
  obtain ⟨fR0, hfR0, hsupp⟩ := exists_evalMonomials_eq_support_subset hA' hG hdH'
  obtain ⟨fd, hfd⟩ := exists_evalMonomials_eq (A := A) (Q' := Q') (e := e) hA' d.2
  set fX : AddMonoidAlgebra A Q' := ∑ x ∈ c.attach, AddMonoidAlgebra.single
    (⟨(x : Fin r → ℤ) - q₀ + w, (hw x x.2).1⟩ : Q') (⟨(β : K) * h x, hβ x x.2⟩ : A)
  set fR : AddMonoidAlgebra A Q' := AddMonoidAlgebra.single (⟨w, hwF.1⟩ : Q') β * fR0
  have hX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.evalMonomials A Q' e fX = (β : K) * unitMonomial e w * ∑ q ∈ c, unitMonomial e (q - q₀) * h q := by
    simp only [fX, map_sum, evalMonomials_single]
    rw [Finset.sum_attach c (fun x => (β : K) * h x * unitMonomial e (x - q₀ + w)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [unitMonomial_add]
    ring
  have hrel : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.evalMonomials A Q' e (fd * fX - fR) = 0 := by
    rw [map_sub, map_mul, map_mul, hfd, hX, hfR0, evalMonomials_single]
    simp only [Subtype.coe_mk]
    ring
  haveI := monomialMaxIdeal_localizationAt_isPrime hM hB hpu T (contractIdeal_isPrime (le_of_eq_adjoin_union_unitMonomial hA') hP')
  have hwd := monoidAlgebraLift_eq_zero_of_evalMonomials_eq_zero hBC hB hpu T T'.toric hQQ' T'.αint (constantRingHom (dd := dd) hA' (P' := P') (Q := Q) (e := e))
    (faceCharacter hA' hP' T hQQ' κ sec hker hκs) (faceCharacter_ofAdd_eq_constantRingHom hA' hP' T hQQ' κ sec hker hκs) _ hrel
  rw [map_sub, map_mul, sub_eq_zero] at hwd
  have hR0 : monoidAlgebraLift (constantRingHom (dd := dd) hA' (P' := P') (Q := Q) (e := e))
      (faceCharacter hA' hP' T hQQ' κ sec hker hκs) fR = 0 := by
    simp only [fR, map_mul]
    rw [monoidAlgebraLift_eq_sum _ _ fR0, Finset.sum_eq_zero, mul_zero]
    intro q hq
    show _ * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace.faceCharacter _ e κ sec _ (q : Fin r → ℤ) = 0
    rw [faceCharacter_of_not_mem _ _ _ _ _ (hsupp q hq).2, mul_zero]
  have hd_ne := monoidAlgebraLift_ne_zero_of_isUnitIn_evalMonomials hA' hP' T hQQ' κ sec hker hκs fd
    (by rw [hfd]; exact (isUnitIn_localizationAt_iff hP' d).2 hd)
  have hX_ne := monoidAlgebraLift_classSum_ne_zero hM hB hpu hA' hP hP' hRR' T hQQ' κ sec hker hκs hEx hcs hq₀c hw hβP hβ
  exact mul_ne_zero hd_ne hX_ne (hwd.trans hR0)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialValuation
