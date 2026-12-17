import Desingularization.SemistableReduction.SameTranscendenceDegree.GoodChartInduction
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.InductionOnRank
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem trdeg_eq_of_isIntegral {l K : IntermediateField k Ω} (hle : l ≤ K) (h : ∀ a ∈ K, IsIntegral l a) :
    Algebra.trdeg k l = Algebra.trdeg k K := by
  let _ : Algebra l K := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower k l K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul l K := (faithfulSMul_iff_algebraMap_injective l K).2 (algebraMap l K).injective
  let φ : K →ₐ[l] Ω := { K.val.toRingHom with commutes' := fun _ => rfl }
  have : Algebra.IsAlgebraic l K :=
    ⟨fun x => ((isIntegral_algHom_iff φ Subtype.val_injective).1 (h x x.2)).isAlgebraic⟩
  rw [← trdeg_add_eq k l (A := K), (trdeg_eq_zero : Algebra.trdeg l K = 0), add_zero]

theorem transcendental_of_trdeg_sup_eq_add_one {l : IntermediateField k Ω} {U : Ω} (hfin : Algebra.trdeg k l < Cardinal.aleph0)
    (h : Algebra.trdeg k (l ⊔ k⟮U⟯ : IntermediateField k Ω) = Algebra.trdeg k l + 1) : Transcendental l U := by
  intro halg
  have hle : l ⊔ k⟮U⟯ ≤ (algebraicClosure l Ω).restrictScalars k := by
    refine sup_le (fun x hx => ?_) ?_
    · rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨x, hx⟩ : l)
    · rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_restrictScalars,
        mem_algebraicClosure_iff]
      exact halg
  have h2 := trdeg_eq_of_isIntegral (le_sup_left : l ≤ l ⊔ k⟮U⟯) fun a ha => by
    have := hle ha
    rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at this
    exact this.isIntegral
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hfin
  rw [← h2, hn] at h
  exact absurd (by exact_mod_cast h : n = n + 1) (by omega)

theorem sameRatRankResTrdeg_henselization (hRS : ImmediateExtensions.RatRankResTrdegImmediateAndMonotone k Ω w) (hB : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w) {F E : IntermediateField k Ω}
    (hE : (E : Set Ω) = Desingularization.henselization w F) : SameRatRankResTrdeg w F E := by
  have hFE : F ≤ E := fun x hx => by
    have := (hB F).2.1 hx
    rw [← hE] at this; exact this
  refine (hRS F E hFE).1 fun a ha h0 => ?_
  obtain ⟨c, hc, hlt⟩ := ((hB F).2.2.2 E hE).1 a ha h0
  exact ⟨c, isIntegral_algebraMap (R := F) (x := (⟨c, hc⟩ : F)), hlt⟩

theorem exists_mem_valuation_pos_lt_one (hA : LocalMonomialization.AbhyankarInequality k Ω w) (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) {K l : IntermediateField k Ω}
    (hK : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w K)) (hr : Desingularization.rationalRank (Desingularization.restrict w l) = Desingularization.rationalRank (Desingularization.restrict w K)) :
    ∃ c ∈ l, 0 < w c ∧ w c < 1 := by
  obtain ⟨x, hx0, hx1⟩ := hK.2.2
  have h1K : 1 ∈ {m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x} := by
    refine ⟨fun _ => x, fun _ h => hx0 (by rw [show x = 0 from h, map_zero]), fun a ha => ?_⟩
    rw [Fin.prod_univ_one, zpow_eq_one_iff_right₀ zero_le hx1] at ha
    funext i; rw [Subsingleton.elim i 0]; exact ha
  have hbdd := (hA K hK.1 fun c hc => hw c hc).1
  have h1 : 1 ≤ Desingularization.rationalRank (Desingularization.restrict w K) := le_csSup hbdd h1K
  rw [← hr] at h1
  obtain ⟨m, ⟨y, hy⟩, hm⟩ : ∃ m ∈ {m | ∃ y : Fin m → l, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w l) y}, 1 ≤ m := by
    by_contra hne
    push Not at hne
    have : Desingularization.rationalRank (Desingularization.restrict w l) ≤ 0 := csSup_le' fun m hm => by have := hne m hm; omega
    omega
  let i0 : Fin m := ⟨0, hm⟩
  have hy1 : Desingularization.restrict w l (y i0) ≠ 1 := by
    intro h
    have := hy.2 (Pi.single i0 1) (by
      rw [Finset.prod_eq_single i0 (fun j _ hj => by simp [hj]) (by simp)]
      simp [h])
    simpa using congrFun this i0
  have hy0 : (y i0 : Ω) ≠ 0 := fun h => hy.1 i0 (Subtype.ext h)
  have hpos : 0 < w (y i0 : Ω) := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact hy0
  have hy1' : w (y i0 : Ω) ≠ 1 := hy1
  rcases lt_or_gt_of_ne hy1' with h | h
  · exact ⟨y i0, (y i0).2, hpos, h⟩
  · refine ⟨(y i0 : Ω)⁻¹, inv_mem (y i0).2, ?_, ?_⟩
    · rw [map_inv₀]; exact inv_pos.2 hpos
    · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h

theorem coeffsMem_one {l : IntermediateField k Ω} : CoeffsMem l (1 : Polynomial Ω) := fun n => by
  rw [coeff_one]; split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem coeffsMem_mul {l : IntermediateField k Ω} {P Q : Polynomial Ω} (hP : CoeffsMem l P) (hQ : CoeffsMem l Q) :
    CoeffsMem l (P * Q) := fun n => by
  rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (hP _) (hQ _)

theorem exists_coeffsMem_polynomial_isMonomial_of_eval (hM : Charts.ChartMonomialProperties k Ω w) {l : IntermediateField k Ω} {U : Ω}
    {A A₀ : Subalgebra k Ω} (hA : IsAffineModel w l A) (hA₀ : IsAffineModel w (l ⊔ k⟮U⟯) A₀)
    (hAA : A₀ = A ⊔ Algebra.adjoin k {U}) (Ψ : Finset Ω) (hΨ : ∀ ψ ∈ Ψ, ψ ∈ l ⊔ k⟮U⟯ ∧ ψ ≠ 0) :
    ∃ P : Polynomial Ω, CoeffsMem l P ∧ P ≠ 0 ∧ P.eval U ∈ A₀ ∧
      ∀ C : MonomialChart w (l ⊔ k⟮U⟯), A₀ ≤ C.R → C.IsMonomial (P.eval U) → ∀ ψ ∈ Ψ, C.IsMonomial ψ := by
  classical
  induction Ψ using Finset.induction_on with
  | empty =>
    exact ⟨1, coeffsMem_one, one_ne_zero, by rw [eval_one]; exact one_mem _, fun _ _ _ ψ h => absurd h (by simp)⟩
  | insert ψ Ψ hnot ih =>
    obtain ⟨P, hPc, hP0, hPA, hP⟩ := ih fun φ hφ => hΨ φ (Finset.mem_insert_of_mem hφ)
    obtain ⟨hψL, hψ0⟩ := hΨ ψ (Finset.mem_insert_self ψ Ψ)
    obtain ⟨g, hg, h, hh, rfl⟩ := (hA₀.2.2 ψ).1 hψL
    have hh0 : h ≠ 0 := by rintro rfl; simp at hψ0
    have hg0 : g ≠ 0 := by rintro rfl; simp at hψ0
    have hg' := hg
    have hh' := hh
    rw [hAA] at hg' hh'
    obtain ⟨G, hGc, rfl⟩ := mem_sup_adjoin_singleton_iff.1 hg'
    obtain ⟨H, hHc, rfl⟩ := mem_sup_adjoin_singleton_iff.1 hh'
    have hG0 : G ≠ 0 := by rintro rfl; simp at hg0
    have hH0 : H ≠ 0 := by rintro rfl; simp at hh0
    refine ⟨G * H * P, coeffsMem_mul (coeffsMem_mul (fun i => hA.le_toSubalgebra (hGc i)) fun i => hA.le_toSubalgebra (hHc i)) hPc,
      mul_ne_zero (mul_ne_zero hG0 hH0) hP0, by
        rw [eval_mul, eval_mul]; exact mul_mem (mul_mem hg hh) hPA, ?_⟩
    intro C hR hm φ hφ
    rw [eval_mul, eval_mul] at hm
    have hgR := hR hg
    have hhR := hR hh
    have hpR := hR hPA
    have mg : C.IsMonomial (G.eval U) :=
      (hM _ C).2.1 _ hgR _ (mul_mem hhR hpR) (by rwa [← mul_assoc])
    have mh : C.IsMonomial (H.eval U) :=
      (hM _ C).2.1 _ hhR _ (mul_mem hgR hpR) (by
        rw [show H.eval U * (G.eval U * P.eval U) = G.eval U * H.eval U * P.eval U by ring]; exact hm)
    have mp : C.IsMonomial (P.eval U) :=
      (hM _ C).2.1 _ hpR _ (mul_mem hgR hhR) (by
        rw [show P.eval U * (G.eval U * H.eval U) = G.eval U * H.eval U * P.eval U by ring]; exact hm)
    rcases Finset.mem_insert.1 hφ with rfl | hφ
    · exact mg.div mh
    · exact hP C hR mp φ hφ

end Desingularization.SemistableReduction.GoodCharts.InductionOnRank

namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.InductionOnRank

theorem monomializationOfTerminal_of_existsGoodChartSmallForAllStates {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hc : ExistsGoodChartSmallForAllStates k Ω w) (hO : LocalMonomialization.LocalMonomializationSingleModelAndDirected k Ω w)
    (hH : Charts.LocalUniformizationOfHenselizationEq k Ω w) (hM : Charts.ChartMonomialProperties k Ω w) (hRS : ImmediateExtensions.RatRankResTrdegImmediateAndMonotone k Ω w)
    (hB : ImmediateExtensions.HenselizationIsImmediateIdempotent k Ω w) (hA : LocalMonomialization.AbhyankarInequality k Ω w) : LocalMonomialization.MonomializationOfTerminal k Ω w := by
  intro K l T hK hT hE
  obtain ⟨hlft, htr, hhens, hr, hs⟩ := hT
  set L := (l ⊔ k⟮T⟯ : IntermediateField k Ω) with hLdef
  obtain ⟨E, hE'⟩ := (hB K).1
  have hEL : (E : Set Ω) = Desingularization.henselization w L := hE'.trans hhens.symm
  have hRSK := sameRatRankResTrdeg_henselization hRS hB hE'
  have hRSL := sameRatRankResTrdeg_henselization hRS hB hEL
  have hKE : K ≤ E := fun x hx => by
    have := (hB K).2.1 hx; rw [← hE'] at this; exact this
  have hLE : L ≤ E := fun x hx => by
    have := (hB L).2.1 hx; rw [← hEL] at this; exact this
  have htrK := trdeg_eq_of_isIntegral hKE fun a ha =>
    (show a ∈ Desingularization.henselization w K by rw [← hE']; exact ha).1.isIntegral
  have htrL := trdeg_eq_of_isIntegral hLE fun a ha =>
    (show a ∈ Desingularization.henselization w L by rw [← hEL]; exact ha).1.isIntegral
  have htrLl : Algebra.trdeg k L = Algebra.trdeg k l + 1 := by rw [htrL, ← htrK, ← htr]
  have hfin : Algebra.trdeg k l < Cardinal.aleph0 := by
    have := hlft; exact trdeg_lt_aleph0 k l
  obtain ⟨c, hcl, hc0, hc1⟩ := exists_mem_valuation_pos_lt_one hA hw hK hr
  obtain ⟨n, hn⟩ : ∃ n : ℕ, w c ^ n * w T < 1 := by
    rcases eq_or_ne (w T) 0 with h0 | h0
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (pos_iff_ne_zero.2 h0)) hc1
      refine ⟨n, ?_⟩
      calc w c ^ n * w T < (w T)⁻¹ * w T := mul_lt_mul_of_pos_right hn (pos_iff_ne_zero.2 h0)
        _ = 1 := inv_mul_cancel₀ h0
  have hc0' : c ≠ 0 := by rintro rfl; simp at hc0
  have hU1 : w (c ^ n * T) < 1 := by rw [map_mul, map_pow]; exact hn
  have hLU : (l ⊔ k⟮c ^ n * T⟯ : IntermediateField k Ω) = L := by
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rw [adjoin_simple_le_iff]
      exact mul_mem (pow_mem ((le_sup_left : l ≤ L) hcl) n)
        ((le_sup_right : k⟮T⟯ ≤ L) (mem_adjoin_simple_self k T))
    · refine sup_le le_sup_left ?_
      rw [adjoin_simple_le_iff]
      have hmem : c ^ n * T / c ^ n ∈ (l ⊔ k⟮c ^ n * T⟯ : IntermediateField k Ω) :=
        div_mem ((le_sup_right : k⟮c ^ n * T⟯ ≤ _) (mem_adjoin_simple_self k _))
          (pow_mem ((le_sup_left : l ≤ _) hcl) n)
      rwa [mul_div_cancel_left₀ T (pow_ne_zero n hc0')] at hmem
  have hUtr : Transcendental l (c ^ n * T) := transcendental_of_trdeg_sup_eq_add_one hfin (by rw [hLU]; exact htrLl)
  have hvl : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w l) := ⟨hlft, fun c hc => hw c hc, ⟨⟨c, hcl⟩, hc0.ne', hc1.ne⟩⟩
  have hSame : SameRatRankResTrdeg w l (l ⊔ k⟮c ^ n * T⟯) := by
    rw [hLU]; exact ⟨hr.trans (hRSK.1.trans hRSL.1.symm), hs.trans (hRSK.2.trans hRSL.2.symm)⟩
  have hst : IsAdmissibleState w l (c ^ n * T) := ⟨hvl, hUtr, hSame, Or.inl hU1⟩
  obtain ⟨A, hA', -⟩ := exists_isAffineModel_forall_mem hw l hlft ∅ (by simp)
  have hA₀ := hA'.sup_adjoin hw {c ^ n * T} (by simpa using hU1.le)
  simp only [Finset.coe_singleton] at hA₀
  have hEU : HasLocalMonomialization w (l ⊔ k⟮c ^ n * T⟯) := by
    refine (hO _).1 _ hA₀ fun Ψ hΨ => ?_
    obtain ⟨P, hPc, hP0, -, hP⟩ := exists_coeffsMem_polynomial_isMonomial_of_eval hM hA' hA₀ rfl Ψ hΨ
    obtain ⟨C, hgood, -⟩ := hc l _ P hE hst hP0 hPc 0 ⟨fun i => by simp, by simp⟩ _ rfl A hA' ∅ (by simp)
    exact ⟨C, hgood.1, hP C hgood.1.1 hgood.2.2.1⟩
  have hfL := hA₀.essFiniteType
  rw [hLU] at hEU hfL
  exact hH L K hfL hK.1 hhens hEU

end Desingularization.SemistableReduction.GoodCharts
