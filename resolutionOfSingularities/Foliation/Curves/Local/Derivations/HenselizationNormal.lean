import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.Derivations.HenselizationNormalStep

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem isIntegrallyClosed_henselizationIn (K : IntermediateField k Ω) (hE2b : HenselizationInNormalForm K) (_h : IsStandardSetup K) : HenselizationInIntegrallyClosed K := by
  intro hK S hS1 hSn
  have : CharZero k := hK.1
  have : IsUltrametricDist Ω := hK.2.1
  have hS := hK.2.2
  have : IsAlgClosed Ω := hS.isAlgClosed
  classical

  let O : Subalgebra k Ω :=
    { (Algebra.normLeOneValuationSubring Ω).toSubring.toSubsemiring with
      algebraMap_mem' := fun c => by
        show algebraMap k Ω c ∈ Algebra.normLeOneValuationSubring Ω
        rw [Algebra.mem_normLeOneValuationSubring_iff]
        by_cases hc : c = 0
        · simp [hc]
        · exact (hS.norm_algebraMap_eq_one c hc).le }
  have hmemO : ∀ x : Ω, x ∈ O ↔ ‖x‖ ≤ 1 := fun x => Algebra.mem_normLeOneValuationSubring_iff x
  have hOH : IsDominatedHenselianSubring O := by
    refine ⟨⟨fun h hh => (hmemO h).mp hh, fun h _ h1 => (hmemO _).mpr (by rw [norm_inv, h1, inv_one])⟩,
      ?_⟩
    intro F hFm hFc h0 _
    obtain ⟨η, hη, hηs⟩ := exists_small_root_of_monic_of_norm_coeff_le_one hFm (fun i => (hmemO _).mp (hFc i)) h0
    exact ⟨η, (hmemO η).mpr hηs.le, hη, hηs⟩
  set H := henselizationIn k (S : Set Ω) with hHdef
  have hmemH : ∀ x, x ∈ H ↔ ∀ H' : Subalgebra k Ω, (S : Set Ω) ⊆ H' ∧ IsDominatedHenselianSubring H' → x ∈ H' := by
    intro x; rw [hHdef, henselizationIn, Algebra.mem_sInf]; exact Iff.rfl
  have hSO : (S : Set Ω) ⊆ O := fun s hs => (hmemO s).mpr (hS1 s hs)
  have hH1 : ∀ x ∈ H, ‖x‖ ≤ 1 := fun x hx => (hmemO x).mp ((hmemH x).mp hx O ⟨hSO, hOH⟩)
  have hHH : IsDominatedHenselianSubring H := by
    refine ⟨⟨hH1, fun h hh h1 => (hmemH _).mpr fun H' hH' => hH'.2.1.2 h ((hmemH h).mp hh H' hH') h1⟩,
      ?_⟩
    intro F hFm hFc h0 h1
    have hFc1 : ∀ i, ‖F.coeff i‖ ≤ 1 := fun i => hH1 _ (hFc i)
    obtain ⟨η, hη, hηs⟩ := exists_small_root_of_monic_of_norm_coeff_le_one hFm hFc1 h0
    refine ⟨η, (hmemH η).mpr fun H' hH' => ?_, hη, hηs⟩
    obtain ⟨η', hη'H, hη'r, hη's⟩ :=
      hH'.2.2 F hFm (fun i => (hmemH _).mp (hFc i) H' hH') h0 h1
    rw [small_root_unique_of_norm_coeff_one_eq_one hFc1 h1 hη hη'r hηs hη's]; exact hη'H
  have hSH : ∀ x ∈ S, x ∈ H := fun x hx => (hmemH x).mpr fun H' hH' => hH'.1 hx
  have hinvH : ∀ x ∈ H, ‖x‖ = 1 → x⁻¹ ∈ H := fun x hx h1 => hHH.1.2 x hx h1

  have hhensA : ∀ A : Subalgebra k Ω, S ≤ A → A ≤ H → henselizationIn k (A : Set Ω) = H := by
    intro A hSA hAH
    apply le_antisymm
    · exact sInf_le ⟨fun x hx => hAH hx, hHH⟩
    · exact sInf_le_sInf fun H' hH' => ⟨fun x hx => hH'.1 (hSA hx), hH'.2⟩

  have hrootH : ∀ (G : Polynomial Ω) (η : Ω), G.Monic → (∀ i, G.coeff i ∈ H) →
      ‖G.coeff 0‖ < 1 → ‖G.coeff 1‖ = 1 → G.IsRoot η → ‖η‖ < 1 → η ∈ H := by
    intro G η hGm hGc h0 h1 hη hηs
    obtain ⟨η', hη'H, hη'r, hη's⟩ := hHH.2 G hGm hGc h0 h1
    rw [small_root_unique_of_norm_coeff_one_eq_one (fun i => hH1 _ (hGc i)) h1 hη hη'r hηs hη's]; exact hη'H
  have haevalH : ∀ (A : Subalgebra k Ω), A ≤ H → ∀ (P : Polynomial A) {η : Ω}, η ∈ H →
      aeval η P ∈ H := by
    intro A hAH P η hη
    rw [aeval_def, ← eval_map]
    apply eval_mem_subalgebra_of_coeff_mem H _ _ hη
    intro i; rw [coeff_map]; exact hAH (P.coeff i).2

  let Good : Subalgebra k Ω → Prop := fun A =>
    S ≤ A ∧ A ≤ H ∧ IsIntegrallyClosed A ∧ ∀ a ∈ A, ‖a‖ = 1 → a⁻¹ ∈ A
  have hlocH : ∀ (A : Subalgebra k Ω), A ≤ H → ∀ η ∈ H, localizedAdjoinNormOne A η ≤ H := by
    rintro A hAH η hη _ ⟨P, Q, hQ, rfl⟩
    rw [div_eq_mul_inv]
    exact H.mul_mem (haevalH A hAH P hη) (hinvH _ (haevalH A hAH Q hη) hQ)
  have hgood0 : Good (localizedAdjoinNormOne S 0) := by
    refine ⟨subset_localizedAdjoinNormOne S 0, hlocH S (fun x hx => hSH x hx) 0 H.zero_mem, ?_,
      fun a ha h1 => inv_mem_localizedAdjoinNormOne S 0 ha h1⟩
    have := hSn
    exact isIntegrallyClosed_localizedAdjoinNormOne S hS1 (by simp) X (monic_X) (by simp) (by simp)
  have hstep : ∀ A, Good A → ∀ e ∈ H, ∃ A', Good A' ∧ A ≤ A' ∧ e ∈ A' := by
    rintro A ⟨hSA, hAH, hAic, hAinv⟩ e he
    have hA1 : ∀ a ∈ A, ‖a‖ ≤ 1 := fun a ha => hH1 a (hAH ha)
    have heA : e ∈ henselizationIn k (A : Set Ω) := by rw [hhensA A hSA hAH]; exact he
    obtain ⟨P, Q, G, η, hcoef, hGm, hG0, hG1, hηr, hηs, hQ1, hPQ⟩ := hE2b hK A hA1 hAic e heA
    have hqA : ∀ y, (∃ a ∈ A, ∃ s ∈ A, ‖s‖ = 1 ∧ y = a / s) → y ∈ A := by
      rintro y ⟨a, ha, s, hs, hs1, rfl⟩
      rw [div_eq_mul_inv]; exact A.mul_mem ha (hAinv s hs hs1)
    have hlift : ∀ p : Polynomial Ω, (∀ i, p.coeff i ∈ A) → p ∈ lifts (algebraMap A Ω) := by
      intro p hp; rw [lifts_iff_coeff_lifts]; intro i; exact ⟨⟨_, hp i⟩, rfl⟩
    obtain ⟨GA, hGA, -, hGAm⟩ :=
      lifts_and_natDegree_eq_and_monic (hlift G fun i => hqA _ (hcoef i).2.2) hGm
    obtain ⟨PA, hPA⟩ := (mem_lifts _).mp (hlift P fun i => hqA _ (hcoef i).1)
    obtain ⟨QA, hQA⟩ := (mem_lifts _).mp (hlift Q fun i => hqA _ (hcoef i).2.1)
    have haev : ∀ (p : Polynomial A), aeval η p = (p.map (algebraMap A Ω)).eval η := by
      intro p; rw [aeval_def, eval_map]
    have hηH : η ∈ H := hrootH G η hGm (fun i => hAH (hqA _ (hcoef i).2.2)) hG0 hG1 hηr hηs
    have hGc1 : ∀ i, ‖G.coeff i‖ ≤ 1 := fun i => hA1 _ (hqA _ (hcoef i).2.2)
    refine ⟨localizedAdjoinNormOne A η, ⟨le_trans hSA (subset_localizedAdjoinNormOne A η), hlocH A hAH η hηH, ?_,
      fun a ha h1 => inv_mem_localizedAdjoinNormOne A η ha h1⟩, subset_localizedAdjoinNormOne A η, ?_⟩
    · have := hAic
      refine isIntegrallyClosed_localizedAdjoinNormOne A hA1 hηs.le GA hGAm ?_ ?_
      · rw [haev, hGA]; exact hηr
      · rw [haev, ← derivative_map, hGA]
        exact norm_derivative_eval_eq_one_of_norm_coeff_one hGc1 hG1 hηs
    · refine ⟨PA, QA, ?_, ?_⟩
      · rw [haev, hQA]; exact hQ1
      · rw [haev, haev, hPA, hQA]; exact hPQ
  have hfin : ∀ T : Finset Ω, (↑T : Set Ω) ⊆ H → ∃ A, Good A ∧ (↑T : Set Ω) ⊆ A := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨_, hgood0, by simp⟩
    | insert e T _ ih =>
      intro hT
      rw [Finset.coe_insert, Set.insert_subset_iff] at hT
      obtain ⟨A, hA, hTA⟩ := ih hT.2
      obtain ⟨A', hA', hAA', heA'⟩ := hstep A hA e hT.1
      refine ⟨A', hA', ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨heA', hTA.trans (fun x hx => hAA' hx)⟩

  rw [isIntegrallyClosed_subalgebra_iff]
  rintro x ⟨a, ha, b, hb, rfl⟩ ⟨f, hfm, hfx⟩
  let T : Finset Ω := insert a (insert b
    ((Finset.range (f.natDegree + 1)).image fun i => ((f.coeff i : H) : Ω)))
  have hTH : (↑T : Set Ω) ⊆ H := by
    intro z hz
    simp only [T, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, Finset.mem_range] at hz
    rcases hz with rfl | rfl | ⟨i, _, rfl⟩
    · exact ha
    · exact hb
    · exact (f.coeff i).2
  obtain ⟨A, ⟨_, hAH, hAic, _⟩, hTA⟩ := hfin T hTH
  have hfc : ∀ i, ((f.coeff i : H) : Ω) ∈ A := by
    intro i
    by_cases hi : i ≤ f.natDegree
    · apply hTA
      simp only [T, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image, Set.mem_image,
        Finset.mem_coe, Finset.mem_range]
      exact Or.inr (Or.inr ⟨i, Nat.lt_succ_of_le hi, rfl⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]; exact A.zero_mem
  have hl : f.map (algebraMap H Ω) ∈ lifts (algebraMap A Ω) := by
    rw [lifts_iff_coeff_lifts]; intro i; rw [coeff_map]; exact ⟨⟨_, hfc i⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl (hfm.map _)
  have hxA : IsIntegral A (a / b) := ⟨q, hqm, by rw [← eval_map, hq, eval_map]; exact hfx⟩
  have hmemA := (isIntegrallyClosed_subalgebra_iff A).mp hAic (a / b)
    ⟨a, hTA (by simp [T]), b, hTA (by simp [T]), rfl⟩ hxA
  exact hAH hmemA

end Foliation.Curves.Local.Derivations
