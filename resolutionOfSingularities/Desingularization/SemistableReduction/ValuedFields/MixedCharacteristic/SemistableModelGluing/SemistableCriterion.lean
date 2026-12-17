import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RootApproximation
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.AlgebraicallyClosedValued
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.SmoothModelExistence
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.RootCloseness
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.HenselianInvariance
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GlobalSemistableModel
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion Desingularization.SemistableReduction.RegularModels.ChartExpansion.RootDistance

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_semistableModel_of_isSemistable [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] {ϑ : ℝ≥0} (hϑ1 : w (p : Ω) < ϑ) (hϑ2 : ϑ < 1) (hR : IsRefinement k Ω w) (hB : ValuedFieldExtensions.HenselizationUniversalProperty k Ω w)
    (hI : ValuedFieldExtensions.HenselizationHasIsomorphicValueGroup k Ω w) (hRC : ReductionImplications.ReductionSteps.IsRamifiedReducible Ω w p) (h2 : ReductionImplications.ReductionSteps.IsAffineTwoReducible k Ω w p ϑ) {l : IntermediateField k Ω} {U : Ω}
    {ψ : Finset (Polynomial Ω)} {a : Ω} {j : ℕ} (hU : w U = 1) (hA : ChartData w p l U a j 1)
    (hO : OutsideAffineLocus w l U ψ (U ^ p ^ j - a) (1 ^ p ^ j)) : OutsideAffineHenselizationLocus w l U ψ (U ^ p ^ j - a) (1 ^ p ^ j) := by
  classical
  intro h hh K hK A hAff Ψ hΨ
  obtain ⟨hc, hs⟩ := hh
  have hq : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hlt : w (U ^ p ^ j - a) < 1 := by simpa using hA.2.1
  have hUq : w (U ^ p ^ j) = 1 := by rw [map_pow, hU, one_pow]
  have ha1 : w a ≤ 1 := by
    have e : a = U ^ p ^ j - (U ^ p ^ j - a) := by ring
    rw [e]; exact (Valuation.map_sub _ _ _).trans (max_le hUq.le hlt.le)
  obtain ⟨Q, r, hdec, hQ, hr, hdeg⟩ := Desingularization.SemistableReduction.RegularModels.ChartExpansion.RootDistance.modByMonic_add_div hc hA.1 ha1 hq
  have hev : h.eval U = (U ^ p ^ j - a) * Q.eval U + r.eval U := by
    rw [hdec]; simp
  have hQ1 : w (Q.eval U) ≤ 1 := RootDistance.eval_le_one (fun i => (hQ i).2) hU.le
  have hrU : w (r.eval U) < 1 := by
    have e : r.eval U = h.eval U - (U ^ p ^ j - a) * Q.eval U := by rw [hev]; ring
    rw [e]; refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs ?_)
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hQ1) hlt
  have hroots : ∀ τ ∈ r.roots, 1 ≤ w (U - τ) := by
    intro τ hτ
    have hr0 : r ≠ 0 := ne_zero_of_mem_roots hτ
    have hτ0 : r.eval τ = 0 := (mem_roots hr0).1 hτ
    rcases Nat.eq_zero_or_pos j with hj | hj
    · exfalso
      subst hj
      have : r.natDegree = 0 := by simpa using hdeg
      rw [eq_C_of_natDegree_eq_zero this, roots_C] at hτ
      simp at hτ
    · obtain ⟨⟨E, hE⟩, hsub, -, hE'⟩ := hB l
      have hd : ∀ T, LocalUniformization.dist w T E = LocalUniformization.dist w T l := (hE' E hE).2.2
      have hlE : ∀ b ∈ l, b ∈ E := fun b hb => by
        have : b ∈ (E : Set Ω) := hE ▸ hsub hb
        exact this
      have hdU : LocalUniformization.dist w U E = 1 := by
        rw [hd]
        refine le_antisymm ?_ (le_dist fun b hb => ?_)
        · have := dist_le (w := w) U (zero_mem l); simpa [hU] using this
        · have := hA.2.2 0 hj b hb; simpa using this
      have hminE : ∀ i < j, ∀ b ∈ E, LocalUniformization.dist w U E ^ p ^ i ≤ w (U ^ p ^ i - b) := fun i hi b hb => by
        rw [hdU, one_pow]
        refine le_trans ?_ (dist_le _ hb)
        rw [hd]; exact le_dist fun c hc => by have := hA.2.2 i hi c hc; simpa using this
      have hAD : ReductionImplications.ReductionSteps.affineData w p ϑ E U 0 a j (LocalUniformization.dist w U E) := by
        refine ⟨hlE a hA.1, E.zero_mem, fun _ => ⟨E.zero_mem, ?_⟩, ?_, ?_⟩
        · simpa [hdU, hU] using hϑ1
        · rw [hdU, sub_zero, one_pow]; exact hlt
        · intro i hi c' hc' b hb
          by_contra hcon
          rw [not_le] at hcon
          have h3 := hRC U c' 0 b i
          have hR' : w (U - 0) ≤ w (U - c') := by
            rw [sub_zero, hU, ← hdU]; exact dist_le _ hc'.1
          rw [max_eq_left hR', sub_zero, sub_zero] at h3
          have h4 := hminE i hi (b + c' ^ p ^ i) (E.add_mem hb (pow_mem hc'.1 (p ^ i)))
          have h5 : w (p : Ω) * w (U - c') ^ p ^ i < LocalUniformization.dist w U E ^ p ^ i :=
            hc'.2.trans_le (mul_le_of_le_one_left' hϑ2.le)
          exact absurd (h4.trans h3) (not_le.2 (max_lt hcon h5))
      have := h2 E U 0 a j (hI l E hE) hAD r hr0 (fun i => hlE _ (hr i).1) hdeg τ hτ0
      rwa [hdU] at this
  have hrc : ∀ i, w (r.coeff i) < 1 := fun i => (coeff_le_eval hU.le hroots i).trans_lt hrU
  let Ψ' := Ψ ∪ Q.support.image Q.coeff ∪ r.support.image r.coeff
  have hΨ' : ∀ b ∈ Ψ', b ∈ l ∧ b ≠ 0 := by
    intro b hb
    simp only [Ψ', Finset.mem_union, Finset.mem_image, mem_support_iff] at hb
    rcases hb with (hb | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact hΨ b hb
    · exact ⟨(hQ i).1, hi⟩
    · exact ⟨(hr i).1, hi⟩
  obtain ⟨C, hG, β, hβ, hβw, hfβ⟩ := hO K hK A hAff Ψ' hΨ'
  have hCoeffHasCenter : ∀ i, Q.coeff i ≠ 0 → C.HasCenterOn (Q.coeff i) := fun i hi => hG.2.1 _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, mem_support_iff.2 hi, rfl⟩)))
  have hSr : ∀ i, r.coeff i ≠ 0 → C.HasCenterOn (r.coeff i) := fun i hi => hG.2.1 _
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, mem_support_iff.2 hi, rfl⟩))
  obtain ⟨C', hG', hSβ, hle, -, hF, hB'⟩ := refine_of_good hR hG hβ
  refine ⟨C', good_sub hG' (fun b hb => Finset.mem_union_left _ (Finset.mem_union_left _ hb)),
    hB' _ _ ⟨β, hβ, hβw, hfβ⟩, ?_⟩
  have hUR : U ∈ C.R := mem_of_good hG
  have hβ0 : β ≠ 0 := MonomialChart.monomial.ne_zero hβ
  have hβF : C'.IsContainedInFull β := hSβ.2.2 (by simpa using hβw)
  have hfF : C'.IsContainedInFull (U ^ p ^ j - a) := by
    rw [← div_mul_cancel₀ (U ^ p ^ j - a) hβ0]; exact MonomialChart.IsContainedInFull.mul_left (hle hfβ) hβF
  have hQR : Q.eval U ∈ C.R := eval_sub_mem (coeffVal_mem hCoeffHasCenter fun i => (hQ i).2) hUR
  have hrF : C.IsContainedInFull (r.eval U) := eval_of_full_subring (coeffVal_of_full_subring hSr hrc) hUR
  rw [hev, mul_comm]
  exact MonomialChart.IsContainedInFull.add (MonomialChart.IsContainedInFull.mul_left (hle hQR) hfF) (hF _ hrF)

theorem isSemistable_of_dvr [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] {ϑ : ℝ≥0} (hϑ1 : w (p : Ω) < ϑ) (hϑ2 : ϑ < 1) (hw : ValuedFieldExtensions.trivialValuation k Ω w)
    (hR : IsRefinement k Ω w) (hB : ValuedFieldExtensions.HenselizationUniversalProperty k Ω w) (hI : ValuedFieldExtensions.HenselizationHasIsomorphicValueGroup k Ω w) (hRC : ReductionImplications.ReductionSteps.IsRamifiedReducible Ω w p) (h2 : ReductionImplications.ReductionSteps.IsAffineTwoReducible k Ω w p ϑ) :
    ReductionImplications.ReductionSteps.ExistsModelOverHenselization k Ω w p ϑ := by
  intro l U ψ
  refine ⟨fun hU h0 => dist_le_of_eval hR hU h0, fun c a j ρ _ hA hc hO => ?_,
    fun a ρ ha h1 h2' h3 h0 => mem_of_dist_lt hw hR ha h1 h2' h3 h0⟩
  rcases hc with hU | ⟨hU, rfl, rfl⟩
  · exact coeff_le_of_dist_le hR hU hO
  · have hA' : ChartData w p l U a j 1 := by
      refine ⟨hA.1, by simpa using hA.2.2.2.1, fun i hi b hb => ?_⟩
      have := hA.2.2.2.2 i hi 0 ⟨l.zero_mem, by simpa [hU] using hϑ1⟩ b hb
      simpa using this
    simpa using exists_semistableModel_of_isSemistable hϑ1 hϑ2 hR hB hI hRC h2 hU hA' (by simpa using hO)

theorem isSemistable_of_exists_model : ReductionImplications.ReductionSteps.ExistsModelOfHenselization.{u} := fun hA2 p _ k _ _ Ω _ _ _ w hc hG hp ϑ h1 h2 => by
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  exact isSemistable_of_dvr h1 h2 (Or.inr hG) (ValuationCharts.ChartConstruction.refine hG) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_iff_exists_root (Or.inr hG)) (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy.isIso_of_isAlgClosedNontrivialCountableValued (Or.inr hG))
    (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.root_close_bound_forall p k Ω w hc hG hp) (hA2 p k Ω w hc hG hp ϑ h1 h2)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GlobalSemistableModel
