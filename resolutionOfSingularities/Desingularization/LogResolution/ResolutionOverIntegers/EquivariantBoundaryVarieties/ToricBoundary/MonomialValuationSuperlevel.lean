import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AntichainMonomialExpansion
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

def superlevelSet {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (lam : (Fin r → ℤ) →+ ℤ) (t : ℤ) : Set (Fin r → ℤ) :=
  {q | q ∈ Q ∧ t ≤ lam q}

theorem isMonoidIdeal_superlevelSet {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (lam : (Fin r → ℤ) →+ ℤ)
    (hlam0 : ∀ q ∈ Q, 0 ≤ lam q) (t : ℤ) : IsMonoidIdeal Q (superlevelSet Q lam t) := by
  refine ⟨fun x hx => hx.1, ?_⟩
  rintro a ⟨haQ, ha⟩ b hb
  refine ⟨Q.add_mem haQ hb, ?_⟩
  rw [map_add]
  have := hlam0 b hb
  omega

theorem le_of_forall_coe_le_imp_coe_le (x y : WithTop ℤ) (H : ∀ t : ℤ, (t : WithTop ℤ) ≤ x → (t : WithTop ℤ) ≤ y) : x ≤ y := by
  induction y using WithTop.recTopCoe with
  | top => exact le_top
  | coe m =>
    induction x using WithTop.recTopCoe with
    | top => exact absurd (WithTop.coe_le_coe.mp (H (m + 1) le_top)) (by omega)
    | coe n => exact H n le_rfl

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : k} {S : Type u}
  [CommRing S] [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem nonempty_of_eq_sum_monomialOrZero_of_ne_zero {f : LocalizationQuotient z FF} (hf : f ≠ 0) {s : Finset (Fin r → ℤ)}
    {h : (Fin r → ℤ) → LocalizationQuotient z FF} (hfe : f = ∑ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) : s.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (fun he => hf (by rw [hfe, he, Finset.sum_empty]))

theorem localizationQuotient_mul_ne_zero (hA : QuotientMonomialIdealProperties k) (hyp : FlatToricBoundaryHypotheses k Q p S z FF) {f g : LocalizationQuotient z FF} (hf : f ≠ 0)
    (hg : g ≠ 0) : f * g ≠ 0 := by
  classical
  have hF := isFaceOfSaturated_unitFace hyp
  obtain ⟨A, h, hAQ, hAa, hAh, hfe⟩ := exists_isAntichainModFace_monomial_expansion hyp f
  obtain ⟨B, h', hBQ, hBa, hBh, hge⟩ := exists_isAntichainModFace_monomial_expansion hyp g
  obtain ⟨C, hC, htot⟩ := exists_total_isSeparatingCone hF
  obtain ⟨a0, ha0, hma⟩ := exists_least_mem_of_total hC htot A (nonempty_of_eq_sum_monomialOrZero_of_ne_zero hf hfe)
  obtain ⟨b0, hb0, hmb⟩ := exists_least_mem_of_total hC htot B (nonempty_of_eq_sum_monomialOrZero_of_ne_zero hg hge)
  have hpair : ∀ q ∈ A, ∀ q' ∈ B, (q = a0 ∧ q' = b0) ∨ q + q' ∈ (∅ : Set (Fin r → ℤ)) ∨
      q + q' ∉ divisorsModFace Q (unitFace k Q S z) (a0 + b0) := by
    intro q hq q' hq'
    by_cases hd : q + q' ∈ divisorsModFace Q (unitFace k Q S z) (a0 + b0)
    · exact Or.inl (eq_and_eq_of_add_dvd_add_least hC hF (eq_of_sub_mem_faceGroup_of_isAntichainModFace hF hAa) (eq_of_sub_mem_faceGroup_of_isAntichainModFace hF hBa) ha0 hb0 hma hmb hq hq' hd.2)
    · exact Or.inr (Or.inr hd)
  have hk := sum_mul_sum_not_mem_monomialIdeal_union hA hyp hAQ hBQ h h' hAh hBh ha0 hb0 isMonoidIdeal_empty (fun _ _ h => h) hpair
  intro h0
  rw [hfe, hge] at h0
  exact hk (by rw [h0]; exact zero_mem _)

theorem isDomain_localizationQuotient (hA : QuotientMonomialIdealProperties k) (hyp : FlatToricBoundaryHypotheses k Q p S z FF) : IsDomain (LocalizationQuotient z FF) := by
  have hloc := isLocalRing_localizationQuotient hyp
  have : NoZeroDivisors (LocalizationQuotient z FF) := ⟨fun {a b} hab => by
    by_contra hc
    push Not at hc
    exact localizationQuotient_mul_ne_zero hA hyp hc.1 hc.2 hab⟩
  exact NoZeroDivisors.to_isDomain _

theorem sum_mem_monomialIdeal_superlevelSet_iff (hA : QuotientMonomialIdealProperties k) (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (lam : (Fin r → ℤ) →+ ℤ)
    (hlam0 : ∀ q ∈ Q, 0 ≤ lam q) (hlamF : ∀ q ∈ unitFace k Q S z, lam q = 0)
    {s : Finset (Fin r → ℤ)} {h : (Fin r → ℤ) → LocalizationQuotient z FF} (hsQ : ↑s ⊆ (Q : Set (Fin r → ℤ)))
    (hsa : IsAntichainModFace Q (unitFace k Q S z) s) (hh : ∀ q ∈ s, h q ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z)) (t : ℤ) :
    (∑ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) ∈ monomialIdeal k Q (LocalizationQuotient z FF) (superlevelSet Q lam t) ↔ ∀ q ∈ s, t ≤ lam q := by
  have hE := isMonoidIdeal_superlevelSet lam hlam0 t
  rw [(hA Q p S z FF hyp).2.2.2 _ hE s h hsQ hsa hh]
  constructor
  · intro H q hq
    obtain ⟨f, hf, -, hle⟩ := (monomialOrZero_mem_monomialIdeal_iff hA hyp hE (hsQ hq)).mp (H q hq)
    rwa [map_add, hlamF f hf, add_zero] at hle
  · intro H q hq
    refine (monomialOrZero_mem_monomialIdeal_iff hA hyp hE (hsQ hq)).mpr ⟨0, (isFaceOfSaturated_unitFace hyp).zero, ?_, ?_⟩
    · rw [add_zero]; exact hsQ hq
    · rw [add_zero]; exact H q hq

noncomputable def monomialValuation (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (lam : (Fin r → ℤ) →+ ℤ) (f : LocalizationQuotient z FF) : WithTop ℤ := by
  classical
  exact if f = 0 then ⊤ else (Classical.choose (exists_isAntichainModFace_monomial_expansion hyp f)).inf (fun q => ((lam q : ℤ) : WithTop ℤ))

theorem monomialValuation_zero (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (lam : (Fin r → ℤ) →+ ℤ) : monomialValuation hyp lam 0 = ⊤ := by
  unfold monomialValuation; simp

theorem mem_monomialIdeal_superlevelSet_iff_le_monomialValuation (hA : QuotientMonomialIdealProperties k) (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (lam : (Fin r → ℤ) →+ ℤ)
    (hlam0 : ∀ q ∈ Q, 0 ≤ lam q) (hlamF : ∀ q ∈ unitFace k Q S z, lam q = 0) (f : LocalizationQuotient z FF) (t : ℤ) :
    f ∈ monomialIdeal k Q (LocalizationQuotient z FF) (superlevelSet Q lam t) ↔ (t : WithTop ℤ) ≤ monomialValuation hyp lam f := by
  classical
  by_cases hf : f = 0
  · rw [hf, monomialValuation_zero]; simp
  · unfold monomialValuation
    rw [if_neg hf]
    obtain ⟨h, hsQ, hsa, hh, hfe⟩ := Classical.choose_spec (exists_isAntichainModFace_monomial_expansion hyp f)
    conv_lhs => rw [hfe]
    rw [sum_mem_monomialIdeal_superlevelSet_iff hA hyp lam hlam0 hlamF hsQ hsa hh t, Finset.le_inf_iff]
    simp only [WithTop.coe_le_coe]

theorem monomialValuation_sum_eq_inf (hA : QuotientMonomialIdealProperties k) (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (lam : (Fin r → ℤ) →+ ℤ)
    (hlam0 : ∀ q ∈ Q, 0 ≤ lam q) (hlamF : ∀ q ∈ unitFace k Q S z, lam q = 0)
    {s : Finset (Fin r → ℤ)} {h : (Fin r → ℤ) → LocalizationQuotient z FF} (hsQ : ↑s ⊆ (Q : Set (Fin r → ℤ)))
    (hsa : IsAntichainModFace Q (unitFace k Q S z) s) (hh : ∀ q ∈ s, h q ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z)) :
    monomialValuation hyp lam (∑ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ)) := by
  have H : ∀ t : ℤ, (t : WithTop ℤ) ≤ monomialValuation hyp lam (∑ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) ↔
      (t : WithTop ℤ) ≤ s.inf (fun q => ((lam q : ℤ) : WithTop ℤ)) := by
    intro t
    rw [← mem_monomialIdeal_superlevelSet_iff_le_monomialValuation hA hyp lam hlam0 hlamF, sum_mem_monomialIdeal_superlevelSet_iff hA hyp lam hlam0 hlamF hsQ hsa hh t,
      Finset.le_inf_iff]
    simp only [WithTop.coe_le_coe]
  exact le_antisymm (le_of_forall_coe_le_imp_coe_le _ _ (fun t ht => (H t).mp ht))
    (le_of_forall_coe_le_imp_coe_le _ _ (fun t ht => (H t).mpr ht))

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
