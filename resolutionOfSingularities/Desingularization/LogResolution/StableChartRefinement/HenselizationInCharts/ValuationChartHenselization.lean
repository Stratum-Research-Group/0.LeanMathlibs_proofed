import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PMonomialExpansion
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators

theorem exists_valuationChart_localHenselization_eq [CompleteSpace Ω] [IsAlgClosed Ω] [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ κ' : Subfield Ω} {K : IntermediateField k Ω} {A₁ A₂ A' : Subalgebra k Ω}
    {C₂ C₀ : ValuationChart (normValuation Ω) K} {ϑ : K →ₐ[k] Ω} {hκ : ∀ c : κ, (c : Ω) ∈ K} {C' : ValuationChart (normValuation Ω) ϑ.fieldRange} {S' : Finset Ω}
    (hκ' : ∀ z, z ∈ κ' ↔ ∃ c : κ, ϑ ⟨c, hκ c⟩ = z) (hlk : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : κ, ‖ϑ ⟨c, hκ c⟩ - c‖ ≤ ρ)
    (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) (hT' : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) ϑ.fieldRange) (hr0 : 0 < C'.r) (hA₂ : IsAffineModel κ (normValuation Ω) K A₂)
    (hR₂ : C₂.R = centerSubalgebra (normValuation Ω) A₂) (hG' : C'.IsCenterOfFiniteType κ') (hG₀ : C₀.IsCenterOfFiniteType κ) (h20 : C₂.R ≤ C₀.R) (hr : C'.r = C₀.r)
    (hϑ : ∀ f : K, (f : Ω) ∈ A₁ → ϑ f ∈ localHenselization κ C₂.R) (h2l : C₂.R ≤ (isBoundedAlgebraOverGround_centerRing (p := ringExpChar Ω) hG').henselizationSubalgebra)
    (hDen : C'.HasMonomialDenominators ((A₁.comap K.val).map ϑ)) (hS' : A' = Algebra.adjoin k ((κ' : Set Ω) ∪ S'))
    (hR' : C'.R = centerSubalgebra (normValuation Ω) A') (h0H : ∀ f ∈ C₀.R, f ∈ centerRingClosure C')
    (hmono : ∀ b ∈ C₀.R, IsUnitTimesMonomial (normValuation Ω) (centerRingClosure C') C'.x b → C₀.IsMonomial b)
    (hden : ∀ f ∈ C₀.R, ∃ b ∈ C₂.R, IsUnitTimesMonomial (normValuation Ω) (centerRingClosure C') C'.x b ∧ f * b ∈ C₂.R)
    (hx₂ : ∀ i, IsUnitTimesMonomial (normValuation Ω) (centerRingClosure C') C'.x (C₂.x i)) (hS'q : ∀ f ∈ S', ∃ g ∈ C₀.R, ‖f - g‖ < 1)
    (hκl : ∀ c : κ, ϑ ⟨c, hκ c⟩ ∈ localHenselization κ C₂.R)
    (htt : ∀ i, ∃ g ∈ C₀.R, ∃ z ∈ centerRingClosure C', g = C'.coords i + (∏ l, C'.x l) ^ ringExpChar Ω * z)
    (hun : ∀ i, ∃ e ∈ centerRingClosure C', normValuation Ω e = 1 ∧ C₀.x (Fin.cast hr i) = C'.x i * e) :
    ∃ C₀ : ValuationChart (normValuation Ω) K, C₀.IsCenterOfFiniteType κ ∧ C₀.HasMonomialDenominators A₂ ∧ C₂.IsDominatedBy C₀ ∧ localHenselization κ C₀.R = localHenselization κ' C'.R ∧
      ∃ hr : C'.r = C₀.r, ∀ i, C'.x i / C₀.x (Fin.cast hr i) ∈ localHenselization κ C₀.R ∧ ‖C'.x i / C₀.x (Fin.cast hr i)‖ = 1 := by
  classical
  set H' := isBoundedAlgebraOverGround_centerRing (p := ringExpChar Ω) hG'
  have H₀ : IsBoundedAlgebraOverGround (ringExpChar Ω) κ C₀.R := isBoundedAlgebraOverGround_centerRing hG₀
  have hd' := isNoetherianLocalClosure_centerRing hk (ringExpChar Ω) C' hT'
  have hD₂ : C₀.HasMonomialDenominators C₂.R := ⟨h20, fun f hf => by
    obtain ⟨b, hb, h1, h2⟩ := hden f hf; exact ⟨b, hb, hmono b (h20 hb) h1, h2⟩⟩
  have hA2 : A₂ ≤ C₂.R := hR₂ ▸ le_centerSubalgebra A₂
  have hDA : C₀.HasMonomialDenominators A₂ := hD₂.of_hasMonomialDenIn (hA2.trans h20) fun g hg => by
    rw [hR₂] at hg
    obtain ⟨u, hu, d, hd, h1, rfl⟩ := hg
    exact ⟨d, hd, C₀.isMonomial_of_valuation_eq_one (h20 (hA2 hd)) h1, by rw [div_mul_cancel₀ _ (ne_zero_of_valuation_eq_one h1)]; exact hu⟩
  have hHH : centerRingClosure C' ≤ centerRingClosure C₀ := by
    refine centerRingClosure_le_topologicalClosure C' hd' C₀.R.toSubring h0H ?_ fun j => ?_
    · let T : Subalgebra k Ω :=
        { carrier := {f | ‖f‖ ≤ 1 ∧ ∃ g ∈ C₀.R, ‖f - g‖ < 1}
          mul_mem' := by
            rintro a b ⟨a1, g, hg, a2⟩ ⟨b1, g', hg', b2⟩
            refine ⟨by rw [norm_mul]; exact mul_le_one₀ a1 (norm_nonneg _) b1, g * g', mul_mem hg hg', ?_⟩
            rw [show a * b - g * g' = a * (b - g') + (a - g) * g' by ring]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
            exacts [(mul_le_of_le_one_left (norm_nonneg _) a1).trans_lt b2,
              (mul_le_of_le_one_right (norm_nonneg _) (H₀.le _ hg')).trans_lt a2]
          add_mem' := by
            rintro a b ⟨a1, g, hg, a2⟩ ⟨b1, g', hg', b2⟩
            refine ⟨DualDerivations.norm_add_le_of_le a1 b1, g + g', add_mem hg hg', ?_⟩
            rw [add_sub_add_comm]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a2 b2)
          algebraMap_mem' := fun c => ⟨H₀.le _ (C₀.R.algebraMap_mem c), _, C₀.R.algebraMap_mem c, by simp⟩ }
      have hA'R : A' ≤ C'.R := hR' ▸ le_centerSubalgebra A'
      have hA : A' ≤ T := by
        rw [hS'] at hA'R ⊢
        refine Algebra.adjoin_le fun x hx => ⟨H'.le _ (hA'R (Algebra.subset_adjoin hx)), ?_⟩
        rcases hx with hx | hx
        · obtain ⟨c, rfl⟩ := (hκ' x).1 hx
          obtain ⟨ρ, h1, h2⟩ := hlk
          exact ⟨c, H₀.gr _ c.2, (h2 c).trans_lt h1⟩
        · exact hS'q x hx
      intro f hf
      rw [hR'] at hf
      obtain ⟨u, hu, d, hd, h1, rfl⟩ := hf
      obtain ⟨-, g, hg, h2⟩ := hA hd
      have d1 := normValuation_eq_one_iff.1 h1
      have g1 := norm_eq_one_of_norm_sub_lt_one d1 h2
      have d0 : d ≠ 0 := ne_zero_of_valuation_eq_one h1
      have g0 : g ≠ 0 := norm_ne_zero_iff.1 (by rw [g1]; exact one_ne_zero)
      have : d⁻¹ ∈ T := ⟨by rw [norm_inv, d1, inv_one], g⁻¹, C₀.inv_mem hg (normValuation_eq_one_iff.2 g1), by
        rw [show d⁻¹ - g⁻¹ = -(d - g) * (d⁻¹ * g⁻¹) by field_simp; ring, norm_mul, norm_neg, norm_mul, norm_inv, norm_inv, d1, g1]
        simpa using h2⟩
      rw [div_eq_mul_inv]; exact (mul_mem (hA hu) this).2
    · obtain ⟨g, hg, z, hz, e⟩ := htt (paramToIdx C' (finSumFinEquiv.symm j))
      refine ⟨⟨g, h0H g hg⟩, hg, ?_⟩
      let xH : Fin C'.r → centerRingClosure C' := fun l => toCenterRingClosure C' (paramInRing C' (finSumFinEquiv (.inl l)))
      have ex : ∀ l, (xH l : Ω) = C'.x l := fun l => by
        change C'.params (finSumFinEquiv.symm (finSumFinEquiv (.inl l))) = _
        rw [Equiv.symm_apply_apply]; rfl
      have : (toCenterRingClosure C' ∘ paramInRing C') j - ⟨g, h0H g hg⟩ = -((∏ l, xH l) ^ ringExpChar Ω * ⟨z, hz⟩) := Subtype.ext (by
        push_cast [ex]
        rw [e, ← params_eq_coords_paramToIdx]; change C'.params _ - _ = _; ring)
      rw [this]
      refine neg_mem (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (Fact.out : (ringExpChar Ω).Prime).two_le
        (Ideal.pow_mem_pow ?_ _)))
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, hr0⟩)]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, rfl⟩)
  have h0l : C₀.R ≤ H'.henselizationSubalgebra := fun f hf => by
    obtain ⟨b, hb, h1, h2⟩ := hden f hf
    have b0 : b ≠ 0 := (hmono b (h20 hb) h1).ne_zero
    rw [← mul_div_cancel_right₀ f b0]
    exact H'.mem_henselizationSubalgebra_iff.2 (div_mem_localHenselization_of_mem_closure hk _ hG' hT' (H'.mem_henselizationSubalgebra_iff.1 (h2l h2)) (H'.mem_henselizationSubalgebra_iff.1 (h2l hb)) (by rw [mul_div_cancel_right₀ f b0]; exact h0H f hf))
  have hC'H : ∀ f ∈ C'.R, f ∈ centerRingClosure C' := fun f hf => C'.R.toSubring.le_topologicalClosure hf
  have h'l : C'.R ≤ H₀.henselizationSubalgebra := fun f hf => by
    obtain ⟨_, ⟨b, hb, rfl⟩, mb, a, ha, hab⟩ := hDen.2 f hf
    have e : f = ϑ a / ϑ b := (eq_div_iff (show ϑ b ≠ 0 from mb.ne_zero)).2 hab.symm
    rw [e]
    exact H₀.mem_henselizationSubalgebra_iff.2 (div_mem_localHenselization_of_mem_closure hk _ hG₀ hT (localHenselization_mono κ h20 (hϑ a ha)) (localHenselization_mono κ h20 (hϑ b hb)) (e ▸ hHH (hC'H f hf)))
  let lam : κ →+* Ω := ϑ.toRingHom.comp (κ.subtype.codRestrict K.toSubfield hκ)
  have hlam : lam.fieldRange = κ' := by ext z; rw [hκ']; rfl
  let E : κ ≃+* κ' := lam.rangeRestrictFieldEquiv.trans (RingEquiv.subfieldCongr hlam)
  let lam' : κ' →+* Ω := κ.subtype.comp E.symm.toRingHom
  have hlam' : lam'.fieldRange = κ := by
    ext z
    exact ⟨fun ⟨c, hc⟩ => hc ▸ (E.symm c).2, fun hz => ⟨E ⟨z, hz⟩, by simp [lam']⟩⟩
  have heq : localHenselization κ C₀.R = localHenselization κ' C'.R := by
    apply Set.Subset.antisymm
    · have := H'.localHenselization_fieldRange_subset lam' (hlk.imp fun ρ h => ⟨h.1, fun c => by
        obtain ⟨c, rfl⟩ := E.surjective c
        have : lam' (E c) = c := by simp [lam']
        rw [this, norm_sub_rev]; exact h.2 c⟩) (fun c => h0l (H₀.gr _ (E.symm c).2)) h0l
      rwa [hlam'] at this
    · have := H₀.localHenselization_fieldRange_subset lam hlk (fun c => H₀.mem_henselizationSubalgebra_iff.2 (localHenselization_mono κ h20 (hκl c))) h'l
      rwa [hlam] at this
  refine ⟨C₀, hG₀, hDA, ⟨hD₂, fun i => hmono _ (h20 (C₂.x_mem i).1) (hx₂ i)⟩, heq, hr, fun i => ?_⟩
  obtain ⟨e, he, h1, h⟩ := hun i
  have e' : C'.x i / C₀.x (Fin.cast hr i) = e⁻¹ := by
    have := C'.monomialCoords_ne_zero i
    have := ne_zero_of_valuation_eq_one h1
    rw [h]; field_simp
  refine ⟨div_mem_localHenselization_of_denominator_mem hk _ hG₀ hT (H₀.mem_henselizationSubalgebra_iff.1 (h'l (C'.x_mem i).1)) (C₀.mem_of_mem_centerRing (C₀.x_mem _).1) ?_, ?_⟩
  · rw [e']; exact hHH (hd'.loc.inv e he (normValuation_eq_one_iff.1 h1))
  · rw [e', norm_inv, normValuation_eq_one_iff.1 h1, inv_one]

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
