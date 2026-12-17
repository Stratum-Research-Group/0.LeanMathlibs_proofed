import Mathlib

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IsWeaklyRegularOfHeightOfListEqLength

universe u

open IsLocalRing CategoryTheory Abelian RingTheory.Sequence

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

def HasRegularSequenceOfLength (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) : Prop :=
  ∃ rs : List R, rs.length = n ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ IsRegular M rs

omit [IsNoetherianRing R] in
lemma maximalIdeal_smul_top_lt_top (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Nontrivial M] : maximalIdeal R • (⊤ : Submodule R M) < ⊤ := by
  refine lt_top_iff_ne_top.mpr (Ne.symm ?_)
  refine Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator ?_
  intro y hy
  exact maximalIdeal_le_jacobson _ hy

omit [IsNoetherianRing R] in
lemma support_quotient_maximalIdeal :
    Module.support R (R ⧸ maximalIdeal R) = PrimeSpectrum.zeroLocus (maximalIdeal R) := by
  rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]

lemma hasRegularSequenceOfLength_quotSMulTop {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] {n : ℕ}
    (h : HasRegularSequenceOfLength (R := R) M (n + 1)) {x : R} (hx : x ∈ maximalIdeal R) (reg : IsSMulRegular M x) :
    HasRegularSequenceOfLength (R := R) (QuotSMulTop x M) n := by
  obtain ⟨rs, hlen, hmem, hreg⟩ := h
  have : Nontrivial M := hreg.nontrivial
  have hext := ModuleCat.subsingleton_ext_of_exists_isRegular (maximalIdeal R)
    (ModuleCat.of R (R ⧸ maximalIdeal R)) support_quotient_maximalIdeal.le (ModuleCat.of R M)
    (maximalIdeal_smul_top_lt_top M) rs hmem hreg
  rw [hlen] at hext
  have : Nontrivial (QuotSMulTop x M) := nontrivial_quotSMulTop_of_mem_maximalIdeal M hx
  have hS : (ModuleCat.smulShortComplex (ModuleCat.of R M) x).ShortExact :=
    IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R M) reg
  have hE : ∀ i < n, Subsingleton (Ext (ModuleCat.of R (R ⧸ maximalIdeal R))
      (ModuleCat.of R (QuotSMulTop x M)) i) := by
    intro i hi
    have key : ∀ y : Ext (ModuleCat.of R (R ⧸ maximalIdeal R))
        (ModuleCat.smulShortComplex (ModuleCat.of R M) x).X₃ i, y = 0 := by
      intro y
      have h0 : y.comp hS.extClass (rfl : i + 1 = i + 1) = 0 :=
        (hext (i + 1) (by omega)).elim _ _
      obtain ⟨y2, hy2⟩ := Ext.covariant_sequence_exact₃ _ hS y rfl h0
      have hs : Subsingleton (Ext (ModuleCat.of R (R ⧸ maximalIdeal R))
          (ModuleCat.smulShortComplex (ModuleCat.of R M) x).X₂ i) := hext i (by omega)
      rw [← hy2, Subsingleton.elim y2 0, Ext.zero_comp]
    exact ⟨fun a b => (key a).trans (key b).symm⟩
  exact ModuleCat.exists_isRegular_of_exists_subsingleton_ext (maximalIdeal R) n
    (ModuleCat.of R (QuotSMulTop x M)) (maximalIdeal_smul_top_lt_top _)
    (ModuleCat.of R (R ⧸ maximalIdeal R)) support_quotient_maximalIdeal hE

lemma hasRegularSequenceOfLength_quotient_ofList_smul_top (n : ℕ) : ∀ (rs : List R) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M], (∀ r ∈ rs, r ∈ maximalIdeal R) → IsWeaklyRegular M rs →
    HasRegularSequenceOfLength (R := R) M (n + rs.length) → HasRegularSequenceOfLength (R := R) (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) n
  | [], M, _, _, _, _, _, h => by
    obtain ⟨ss, h1, h2, h3⟩ := h
    refine ⟨ss, by simpa using h1, h2, ?_⟩
    exact (LinearEquiv.isRegular_congr
      (Submodule.quotEquivOfEqBot _ (by simp)).symm ss).mp h3
  | r :: rs, M, _, _, _, hm, hw, h => by
    rw [isWeaklyRegular_cons_iff] at hw
    have h' : HasRegularSequenceOfLength (R := R) (QuotSMulTop r M) (n + rs.length) :=
      hasRegularSequenceOfLength_quotSMulTop (by simpa [Nat.add_assoc] using h) (hm r (by simp)) hw.1
    obtain ⟨ss, h1, h2, h3⟩ :=
      hasRegularSequenceOfLength_quotient_ofList_smul_top n rs (QuotSMulTop r M) (fun s hs => hm s (by simp [hs])) hw.2 h'
    refine ⟨ss, h1, h2, ?_⟩
    exact (LinearEquiv.isRegular_congr
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs) ss).mpr h3

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IsWeaklyRegularOfHeightOfListEqLength

end
