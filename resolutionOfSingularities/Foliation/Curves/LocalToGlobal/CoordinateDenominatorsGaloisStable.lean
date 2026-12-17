import Foliation.Curves.LocalToGlobal.CoordinateDenominators

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem norm_towerCoord_lt_one (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    ‖c.normalizedCoord p‖ < 1 := by
  have ht := hS.extendedTower_spec
  obtain ⟨-, -, -, -, -, -, -, hmax, -⟩ := (h7 S.extendedTower ht.2.2.2.2.2.1 c hc).2 S.extendedTower.numBlocks le_rfl
  exact (hmax ⟨c.normalizedCoord p, towerCoord_mem_towerRing_top c p⟩).2 (Ideal.subset_span (Or.inr ⟨p, p.1.isLt, rfl⟩))

theorem coordinate_monomialDenominators_and_galoisStable (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S) (hL2 : ValuationRingPreimageHenselian S)
    (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
    (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT)
    (hμ : ∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField)
    [hreg : IsRegularLocalRing (S.chartInterKummer c (S.scaleExponent s0 M))]
    (hspan : Ideal.span {a : S.chartInterKummer c (S.scaleExponent s0 M) | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
      ∃ i, (a : E) = S.scaledParam (S.scaleExponent s0 M) i} = maximalIdeal (S.chartInterKummer c (S.scaleExponent s0 M)))
    (hdim : ringKrullDim (S.chartInterKummer c (S.scaleExponent s0 M)) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞))
    (hIntSt : ∀ x, x ∈ S.kummerExtension c → IsIntegral S.affineRing x → x ∈ S.chartInterKummer c (S.scaleExponent s0 M))
    (Co : Finset E) (hCo : (Co : Set E) = S.chartCoords c (S.scaleExponent s0 M)) :
    ∃ α s : E → E,
      (∀ x ∈ Co, (α x ∈ S.kummerExtension c ∧ IsIntegral S.affineRing (α x)) ∧ s x ∈ S.affineRing ∧ s x ≠ 0 ∧ x = α x / s x ∧
        ∃ (u : E) (e : Fin S.frame.valueRank → ℕ), u ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∧ u ≠ 0 ∧ u⁻¹ ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∧
          s x = u * ∏ i, S.chartMonomialCoord c i ^ e i) ∧
      (∀ σ : E ≃ₐ[S.functionField] E, ∀ x ∈ Co, σ x ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∨
        (σ x ≠ 0 ∧ (σ x)⁻¹ ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∧
          ∃ (u : E) (e : Fin S.frame.valueRank → ℕ), u ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∧ u ≠ 0 ∧ u⁻¹ ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∧
            σ (α x) = u * ∏ i, S.chartMonomialCoord c i ^ e i)) := by
  classical
  have hc : c.IsTowerChart := hMB.1
  have hM := mv_mem_divisibleValueGroup_and_Lat hCM hMB
  have hMl : ∀ i, S.scaleExponent s0 M i ∈ c.lattice := fun i => (hM i).2
  set St := S.chartInterKummer c (S.scaleExponent s0 M) with hStdef
  have hex := exists_hasMonomialDenominator hS hOK h1 hL2 hL4 hD5 h7 hCM hMB hspan hdim
  let α : E → E := fun x => if h : x ∈ S.chartCoords c (S.scaleExponent s0 M) then (hex x h).choose else 0
  let s : E → E := fun x => if h : x ∈ S.chartCoords c (S.scaleExponent s0 M) then (hex x h).choose_spec.choose else 0
  have hαs : ∀ x (h : x ∈ S.chartCoords c (S.scaleExponent s0 M)), HasMonomialDenominator St (S.kummerExtension c) S.affineRing (S.chartMonomialCoord c) x (α x) (s x) := by
    intro x h
    have e1 : α x = (hex x h).choose := dif_pos h
    have e2 : s x = (hex x h).choose_spec.choose := dif_pos h
    rw [e1, e2]; exact (hex x h).choose_spec.choose_spec
  refine ⟨α, s, fun x hx => ?_, fun σ x hx => ?_⟩
  · exact hαs x (hCo ▸ hx)
  · have hx' : x ∈ S.chartCoords c (S.scaleExponent s0 M) := hCo ▸ hx
    have hxS := mem_Stil_of_mem_Co hS h1 h7 hc hMl hx'
    obtain ⟨-, hm', hN'⟩ := m'_pos_and_dvd hS hc
    have hNL := (NL_pos_and_mul_mem_valueClosure hS hc).1
    let σ' : E →ₐ[S.functionField] E := σ.toAlgHom
    have hσ : ∀ z, σ' z = σ z := fun _ => rfl
    have hzeta : ∀ ζ : E, ζ ^ S.kummerDegree c = 1 → ζ ∈ St ∧ ζ⁻¹ ∈ St := fun ζ hζ =>
      ⟨rootOfUnity_mem_Stil hS h1 h7 hc hμ _ hζ, rootOfUnity_mem_Stil hS h1 h7 hc hμ _ (by rw [inv_pow, hζ, inv_one])⟩
    have hmono : ∀ {N : ℕ}, N ∣ S.kummerDegree c → ∀ ζ : E, ζ ^ N = 1 → ζ ^ S.kummerDegree c = 1 := by
      intro N hN ζ hζ; obtain ⟨d, hd⟩ := hN; rw [hd, pow_mul, hζ, one_pow]
    rcases hx' with ((hx' | hx') | hx') | hx'
    · obtain ⟨j, rfl⟩ := hx'
      left; rw [algEquiv_apply_eq_of_mem_base σ (up_frameParam_mem_baseField hS h1 j)]; exact hxS
    · obtain ⟨i, rfl⟩ := hx'
      left
      obtain ⟨ζ, hζ, e⟩ := isRootOfUnityMultiple_chartMonomialCoord hS h1 hc σ' i
      rw [← hσ, e]; exact Subalgebra.mul_mem _ (hzeta ζ (hmono hN' ζ hζ)).1 hxS
    · obtain ⟨p, rfl⟩ := hx'
      have hρ := hc.radius_mem_lattice p
      have hρQ := lat_subset_divisibleValueGroup hc _ hρ
      obtain ⟨ζ, hζ, eζ⟩ := isRootOfUnityMultiple_X hS h1 hc σ' hρ
      have hζ' := hzeta ζ (hmono hN' ζ hζ)
      have hζ0 : ζ ≠ 0 := by intro h; rw [h, zero_pow hNL.ne'] at hζ; exact zero_ne_one hζ
      set c0 := S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p))) with hc0def
      have hσu : σ (S.residueEvalInv (c.normalizedCoord p)) = ζ⁻¹ * (S.residueEvalInv (c.normalizedCoord p) + c0) := by
        rw [up_towerCoord_eq hS h1 hc p, map_mul, map_sub, map_inv₀, ← hσ, ← hσ (S.liftedMonomial _), apply_eq_self_of_mem_base σ' (up_towerElement_mem_baseField hS h1 p), eζ,
          hc0def, LiftAlgebra.X_neg h1 hS hρQ]
        field_simp
        ring
      obtain ⟨-, -, -, hpart3⟩ := galoisAction_on_chartCoordinates hS h1 h7 hCM hMB σ
      obtain ⟨-, -, -, hzero, hSorInv⟩ := hpart3 p
      rcases hSorInv with hc0S | hc0i
      · left; rw [hσu]; exact Subalgebra.mul_mem _ hζ'.2 (Subalgebra.add_mem _ hxS hc0S)
      · by_cases hc00 : c0 = 0
        · left; rw [hσu, hc00, add_zero]; exact Subalgebra.mul_mem _ hζ'.2 hxS
        rcases hzero with h0 | ⟨v, hv, hv0, hvi, b, hb⟩
        · exact absurd h0 hc00
        right
        have hOsh := henselRing_le_Osh hS hL2 hD5 hc hM
        have huK : c.normalizedCoord p ∈ algClosureInCompletion S.residueField := mem_Ka_of_mem_towerRing_top hS h7 hc (towerCoord_mem_towerRing_top c p)
        have hevu : S.residueEval (S.residueEvalInv (c.normalizedCoord p)) = c.normalizedCoord p := (up_mem_liftFieldAlgClosure_and_ev_up h1 huK).2
        have hw : ¬ ‖S.residueEval (1 + c0⁻¹ * S.residueEvalInv (c.normalizedCoord p))‖ < 1 := by
          have hc0R := (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hc0i).1
          have hle : ‖S.residueEval c0⁻¹‖ ≤ 1 := norm_ev_le_one_of_mem_henselRing hS hL2 hD5 hc hM hc0R
          have hlt : ‖S.residueEval (c0⁻¹ * S.residueEvalInv (c.normalizedCoord p))‖ < 1 := by
            rw [hS.residueEval_mul _ (hOsh hc0R) _ (hOsh (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hxS).1), hevu, norm_mul]
            calc ‖S.residueEval c0⁻¹‖ * ‖c.normalizedCoord p‖ ≤ 1 * ‖c.normalizedCoord p‖ := by gcongr
              _ < 1 := by rw [one_mul]; exact norm_towerCoord_lt_one hS h7 hc p
          rw [hS.residueEval_add _ S.strictHenselization.one_mem _ (S.strictHenselization.mul_mem (hOsh hc0R) (hOsh (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hxS).1)), ev_one_of_isStandard hS]
          have := norm_one_sub_eq_one_of_norm_lt_one (a := -S.residueEval (c0⁻¹ * S.residueEvalInv (c.normalizedCoord p))) (by rw [norm_neg]; exact hlt)
          rw [sub_neg_eq_add] at this
          rw [this]; exact lt_irrefl 1
        have hwS : 1 + c0⁻¹ * S.residueEvalInv (c.normalizedCoord p) ∈ St := Subalgebra.add_mem _ (Subalgebra.one_mem _)
          (Subalgebra.mul_mem _ hc0i hxS)
        obtain ⟨hw0, hwi⟩ := inverse_mem_henselRing_of_norm_ev_eq_one hS hL2 hD5 hc hM (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hwS).1 hw
        have hwiS : (1 + c0⁻¹ * S.residueEvalInv (c.normalizedCoord p))⁻¹ ∈ St := mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.2 ⟨hwi, inv_mem (mem_chartInterKummer_iff_mem_henselRing_and_kummerExtension.1 hwS).2⟩
        have hσu' : σ (S.residueEvalInv (c.normalizedCoord p)) = ζ⁻¹ * c0 * (1 + c0⁻¹ * S.residueEvalInv (c.normalizedCoord p)) := by
          rw [hσu]; field_simp; ring
        refine ⟨by rw [hσu']; exact mul_ne_zero (mul_ne_zero (inv_ne_zero hζ0) hc00) hw0, ?_, ?_⟩
        · rw [hσu', mul_inv, mul_inv, inv_inv]
          exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hζ'.1 hc0i) hwiS
        · obtain ⟨⟨hαK, hαI⟩, hsA, hs0, hxe, u', e', hu', hu0', hui', hse⟩ := hαs _ (Or.inl (Or.inr ⟨p, rfl⟩))
          have hxe' : S.residueEvalInv (c.normalizedCoord p) = α (S.residueEvalInv (c.normalizedCoord p)) / s (S.residueEvalInv (c.normalizedCoord p)) := hxe
          have hαeq : α (S.residueEvalInv (c.normalizedCoord p)) = s (S.residueEvalInv (c.normalizedCoord p)) * S.residueEvalInv (c.normalizedCoord p) := by
            rw [eq_div_iff hs0] at hxe'; rw [← hxe']; ring
          have hσα : σ (α (S.residueEvalInv (c.normalizedCoord p))) = (u' * ζ⁻¹ * v * (1 + c0⁻¹ * S.residueEvalInv (c.normalizedCoord p))) *
              ∏ i, S.chartMonomialCoord c i ^ ((e' i : ℤ) + b i) := by
            have hb' : c0 = v * ∏ i, S.chartMonomialCoord c i ^ b i := hb
            rw [hαeq, map_mul, algEquiv_apply_eq_of_mem_base σ (hS.affineRing_le hsA), hσu', hse, hb']
            have hx0 : ∀ i, S.chartMonomialCoord c i ≠ 0 := fun i => LiftAlgebra.X_ne_zero h1 hS (hc.isBaseChart.exponent_mem i)
            have : ∏ i, S.chartMonomialCoord c i ^ ((e' i : ℤ) + b i) = (∏ i, S.chartMonomialCoord c i ^ e' i) * ∏ i, S.chartMonomialCoord c i ^ b i := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [zpow_add₀ (hx0 i), zpow_natCast]
            rw [this]; ring
          have hUS : u' * ζ⁻¹ * v * (1 + c0⁻¹ * S.residueEvalInv (c.normalizedCoord p)) ∈ St :=
            Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hu' hζ'.2) hv) hwS
          have hU0 : u' * ζ⁻¹ * v * (1 + c0⁻¹ * S.residueEvalInv (c.normalizedCoord p)) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero hu0' (inv_ne_zero hζ0)) hv0) hw0
          have hUi : (u' * ζ⁻¹ * v * (1 + c0⁻¹ * S.residueEvalInv (c.normalizedCoord p)))⁻¹ ∈ St := by
            rw [mul_inv, mul_inv, mul_inv, inv_inv]
            exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hui' hζ'.1) hvi) hwiS
          have hmemS : σ (α (S.residueEvalInv (c.normalizedCoord p))) ∈ St := by
            refine hIntSt _ ?_ (isIntegral_algEquiv_apply S.functionField S.affineRing (fun a ha => hS.affineRing_le ha) σ hαI)
            haveI := ktil_normal hS h1 hc
            haveI : IsAlgClosed E := hS.isAlgClosed
            haveI : Algebra.IsAlgebraic S.functionField E := hS.isAlgebraic
            haveI : IsAlgClosure S.functionField E := ⟨hS.isAlgClosed, hS.isAlgebraic⟩
            haveI : Normal S.functionField E := IsAlgClosure.normal S.functionField E
            have hmap := (IntermediateField.normal_iff_forall_map_eq (K := S.kummerExtension c)).1 inferInstance σ'
            rw [← hσ, ← hmap]
            exact ⟨_, hαK, rfl⟩
          rw [hσα] at hmemS
          have hnn := monomial_exponents_nonneg_of_mem_Stil hS h1 h7 hc hMl hspan hdim hUS hU0 hUi _ hmemS
          refine ⟨_, fun i => ((e' i : ℤ) + b i).toNat, hUS, hU0, hUi, ?_⟩
          rw [hσα]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← zpow_natCast, Int.toNat_of_nonneg (hnn i)]
    · obtain ⟨i, rfl⟩ := hx'
      left
      have h1' := isRootOfUnityMultiple_of_dvd σ' hm' (isRootOfUnityMultiple_n hS σ' i)
      have h2' := isRootOfUnityMultiple_of_dvd σ' hN' (isRootOfUnityMultiple_X hS h1 hc σ' (hMl i))
      obtain ⟨ζ, hζ, e⟩ := isRootOfUnityMultiple_mul σ' h1' (isRootOfUnityMultiple_inv σ' h2')
      have : σ (S.scaledParam (S.scaleExponent s0 M) i) = ζ * S.scaledParam (S.scaleExponent s0 M) i := by
        rw [← hσ]; unfold scaledParam; rw [div_eq_mul_inv]; exact e
      rw [this]; exact Subalgebra.mul_mem _ (hzeta ζ hζ).1 hxS

end

end Foliation.Curves.LocalToGlobal
