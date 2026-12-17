import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
open IntermediateField Polynomial Cardinal
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace DualDerivations
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem ratRank_restrict_eq_zero_of_valuation_eq_one {K : IntermediateField k Ω} (htr : ∀ f ∈ K, f ≠ 0 → w f = 1) :
    Desingularization.rationalRank (Desingularization.restrict w K) = 0 := by
  refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
  rintro m ⟨x, hx⟩
  by_contra hm
  have hm' : 0 < m := Nat.pos_of_ne_zero (by omega)
  set i : Fin m := ⟨0, hm'⟩
  have h1 : Desingularization.restrict w K (x i) = 1 := by
    simp only [Desingularization.restrict, Valuation.comap_apply]
    exact htr _ (x i).2 (fun h => hx.1 i (Subtype.ext h))
  have := hx.2 (Pi.single i 1) (by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp [h1])
  simpa using congrFun this i

theorem resIndep_of_algebraicIndependent {K : IntermediateField k Ω} (htr : ∀ f ∈ K, f ≠ 0 → w f = 1) {n : ℕ}
    {x : Fin n → K} (hx : AlgebraicIndependent k x) : Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w K) x := by
  intro P hP
  simp only [Desingularization.restrict, Valuation.comap_apply]
  refine htr _ (MvPolynomial.aeval x P).2 fun h => hP ?_
  exact hx.eq_zero_of_aeval_eq_zero P (Subtype.ext h)

theorem trdeg_le_resTrdeg_of_valuation_eq_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hA : AbhyankarInequality k Ω w)
    {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) (htr : ∀ f ∈ K, f ≠ 0 → w f = 1) :
    Algebra.trdeg k K ≤ (Desingularization.residueTrdeg k (Desingularization.restrict w K) : Cardinal) := by
  obtain ⟨-, hb, -⟩ := hA K hK hw
  obtain ⟨S, hS⟩ := exists_isTranscendenceBasis k K
  have key : ∀ (n : ℕ) (e : Fin n → S), Function.Injective e → n ≤ Desingularization.residueTrdeg k (Desingularization.restrict w K) := by
    intro n e he
    exact le_csSup hb ⟨_, resIndep_of_algebraicIndependent htr (hS.1.comp e he)⟩
  rw [← hS.cardinalMk_eq_trdeg]
  have hfin : Finite S := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    have := key (Desingularization.residueTrdeg k (Desingularization.restrict w K) + 1)
      (fun i => Infinite.natEmbedding S i) (fun a b h => Fin.ext ((Infinite.natEmbedding S).injective h))
    omega
  have : Fintype S := Fintype.ofFinite S
  rw [Cardinal.mk_fintype]
  exact_mod_cast key _ (Fintype.equivFin S).symm (Fintype.equivFin S).symm.injective

end DualDerivations
open Desingularization.SemistableReduction.Charts.DualDerivations

theorem localUniformizationOfTrivial_of_chartExists {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hA : AbhyankarInequality k Ω w) (hM : ChartExistsOfParameters k Ω w) : LocalUniformizationOfTrivial k Ω w := by
  intro K hK htr A hAff Ψ hΨ
  have hAK : A ≤ K.toSubalgebra := hAff.le_toSubalgebra
  have hctr : ∀ f, f ∈ localizationAtCenterSubalgebra w A ↔ f ∈ K := by
    intro f; constructor
    · rintro ⟨g, hg, h, hh, -, rfl⟩; exact div_mem (hAK hg) (hAK hh)
    · intro hf
      obtain ⟨g, hg, h, hh, rfl⟩ := (hAff.2.2 f).1 hf
      by_cases h0 : h = 0
      · rw [h0, div_zero]; exact zero_mem _
      · exact ⟨g, hg, h, hh, htr h (hAK hh) h0, rfl⟩
  obtain ⟨W, hWK, hWi⟩ := exists_resIndep_fin_resTrdeg hw hA hK
  have hr0 := ratRank_restrict_eq_zero_of_valuation_eq_one (w := w) htr
  have hmax : ∀ f ∈ localizationAtCenterSubalgebra w A, w f < 1 →
      MemIdealSpan (localizationAtCenterSubalgebra w A) (Sum.elim (Fin.elim0 : Fin 0 → Ω) (Fin.elim0 : Fin 0 → Ω)) f := by
    intro f hf h1
    have hfK := (hctr f).1 hf
    by_cases h0 : f = 0
    · rw [h0]; exact MemIdealSpan.zero
    · exact absurd (htr f hfK h0) (ne_of_lt h1)
  have hdim : ((0 + 0 + Desingularization.residueTrdeg k (Desingularization.restrict w K) : ℕ) : Cardinal.{u}) = Algebra.trdeg k K := by
    obtain ⟨-, -, hle⟩ := hA K hK hw
    rw [hr0] at hle
    simp only [zero_add] at hle ⊢
    exact le_antisymm hle (trdeg_le_resTrdeg_of_valuation_eq_one hw hA hK htr)
  obtain ⟨C, hCR, -⟩ := hM K A 0 0 (Desingularization.residueTrdeg k (Desingularization.restrict w K)) Fin.elim0 Fin.elim0 W hAff
    (fun i => i.elim0) (fun j => j.elim0) (fun l => (hctr _).2 (hWK l)) hmax (ResidueAndValueIndependence.valIndep_of_isEmpty w) hWi
    hr0.symm rfl hdim
  refine ⟨C, ⟨hCR ▸ le_localizationAtCenterSubalgebra A, ?_⟩, fun ψ hψ => ?_⟩
  · intro f hf
    rw [hCR] at hf
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
    have h0 : h ≠ 0 := fun h0 => by simp [h0] at h1
    refine ⟨h, hh, C.isMonomial_of_valuation_eq_one (hCR ▸ le_localizationAtCenterSubalgebra A hh) h1, ?_⟩
    rw [div_mul_cancel₀ _ h0]; exact hg
  · obtain ⟨hψK, hψ0⟩ := hΨ ψ hψ
    have h1 := htr ψ hψK hψ0
    have hR : ψ ∈ C.R := hCR ▸ (hctr ψ).2 hψK
    exact ⟨C.isMonomial_of_valuation_eq_one hR h1, fun _ => hR, fun h => absurd h1 (ne_of_lt h)⟩

end Desingularization.SemistableReduction.Charts
