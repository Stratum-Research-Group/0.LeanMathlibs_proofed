import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.ProjectiveReembedding.ProjectiveEmbeddingAndHyperplanes
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.RadicalViaPoints
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.HomogeneousForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.VeroneseEmbedding
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart MvPolynomial
universe u

section
variable (Λ : Type u) [CommRing Λ]

theorem memRadicalOfNonUnitAtGeneralizations : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.MemRadicalOfNonUnitAtGeneralizations Λ := by
  intro K _ _ _ X π R f hX hπ hR hf H
  obtain ⟨⟨s, -, -, hsC, rfl⟩, -⟩ := hX
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  have hAX : spec A ⊆ ⋃ A ∈ s, spec A := Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, hSA, -, hπS⟩ := hπ A (hsC A hA) hAX
  obtain ⟨P, hP, rfl⟩ := hRA
  refine ⟨hf, ?_⟩
  obtain ⟨n, hn⟩ := SpanIdealLocalization.exists_pow_mem_spanIn_of_forall_mem_nonUnitsIn hP hSA hf (fun Q hQ hQP hSQ => by
    refine H (localizationAt A Q) (hAX ⟨Q, hQ, rfl⟩) ?_ ?_
    · intro x hx
      obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hP).1 hx
      exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hQ).2 ⟨a, b, fun h => hb (hQP h), rfl⟩
    · rw [hπS _ ⟨Q, hQ, rfl⟩]
      intro h1
      obtain ⟨x, hx, d, hd, e⟩ := SpanIdealLocalization.exists_eq_div_of_mem_spanIn_localizationAt hQ hSA hSQ h1
      apply hd
      have h2 := (eq_div_iff (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hd)).1 e
      rw [one_mul] at h2
      rw [show d = x from Subtype.ext h2]
      exact hx)
  refine ⟨n, ?_⟩
  rw [hπS _ ⟨P, hP, rfl⟩]
  exact Submodule.subset_span hn

open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.Veronese in
theorem existsVeroneseReembeddingWithForm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.ExistsVeroneseReembeddingWithForm Λ := by
  intro K _ _ _ X N s d G hd hG hs hX hG0
  refine ⟨Fintype.card (MonomialOfDegree N d), veroneseCoords s G, ?_, ?_, ?_⟩
  · intro a
    induction a using Fin.lastCases with
    | last => rw [veroneseCoords_last]; exact hG0
    | cast i => rw [veroneseCoords_castSucc]; exact evalMonomial_ne_zero hs _
  · refine ⟨fun R hR => ?_, hX.2⟩
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (hX.1 hR)
    exact Set.mem_iUnion.2 ⟨monomialIndex (linearTimesPowMonomial hd b b), by rw [projectiveChart_veroneseCoords_eq hd hs G hG]; exact hb⟩
  · intro a R hR ha
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (hX.1 hR)
    have hbR := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.Veronese.le_of_mem_spec hb
    refine ⟨b, hbR, ?_⟩
    have key := aeval_div_of_isHomogeneous s b G hG
    have hsb : s b ^ d ≠ 0 := pow_ne_zero _ (hs b)
    have hgb : veroneseCoords s G (monomialIndex (linearTimesPowMonomial hd b b)) / veroneseCoords s G a ∈ R := ha (div_mem_projectiveChart _ _ _)
    rw [veroneseCoords_monomialIndex, evalMonomial_linearTimesPowMonomial_self] at hgb
    have hGb : MvPolynomial.aeval (fun i => s i / s b) G ∈ R :=
      hbR (aeval_mem _ _ (fun j => div_mem_projectiveChart s b j) G)
    induction a using Fin.lastCases with
    | last =>
      rw [veroneseCoords_last] at hgb ⊢
      have hne : MvPolynomial.aeval (fun i => s i / s b) G ≠ 0 := by
        rw [key]; exact div_ne_zero hG0 hsb
      refine ⟨(MvPolynomial.aeval (fun i => s i / s b) G)⁻¹,
        ⟨?_, inv_ne_zero hne, by rw [inv_inv]; exact hGb⟩, ?_⟩
      · rw [key, inv_div]; exact hgb
      · rw [div_self hG0, mul_inv_cancel₀ hne]
    | cast i =>
      rw [veroneseCoords_castSucc] at hgb ⊢
      set m := (Fintype.equivFin (MonomialOfDegree N d)).symm i
      have hm := evalMonomial_ne_zero (d := d) hs m
      refine ⟨s b ^ d / evalMonomial s m, ⟨hgb, div_ne_zero hsb hm, ?_⟩, ?_⟩
      · rw [inv_div]; exact hbR (evalMonomial_div_pow_mem_projectiveChart s m b)
      · rw [veroneseCoords_last, key]; field_simp

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem existsHomogeneousFormInBoundaryUnitAt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.ExistsHomogeneousFormInBoundaryUnitAt Λ p κ red s t φ := by
  intro hD K _ _ _ F N s hs hXo u hu h1u
  have hB : ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hD
  have hI : IdealSheafProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD
  obtain ⟨a0, hua0⟩ : ∃ a0, u ∈ spec (projectiveChart (k := Λ) s a0) := Set.mem_iUnion.mp (hXo.1 hu)
  obtain ⟨h0, hh0A, hh0U, S, -, -, hSD, hSgen⟩ := ExistsClosedEmbeddingIntoAmbient.exists_away_neighborhood_of_isOpenSubspace hB hs hXo F.idl hu hua0
  have hAD : projectiveChart (k := Λ) s a0 ≤ away (projectiveChart (k := Λ) s a0) h0 :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hDle : ∀ R : Subalgebra Λ K, projectiveChart (k := Λ) s a0 ≤ R → h0⁻¹ ∈ R →
      away (projectiveChart (k := Λ) s a0) h0 ≤ R := fun R h1 h2 =>
    Algebra.adjoin_le (Set.union_subset h1 (Set.singleton_subset_iff.mpr h2))
  have hAu : projectiveChart (k := Λ) s a0 ≤ u := Homogenization.le_of_mem_spec hB hua0
  have hDu := hDle u hAu hh0U.2.2
  have huD : u ∈ spec (away (projectiveChart (k := Λ) s a0) h0) := hB.mid hua0 hAD hDu
  have hπu := (hSgen u huD).2
  obtain ⟨σ, hσS, hσU⟩ : ∃ σ ∈ S, IsUnitIn u σ := by
    by_contra hne
    push Not at hne
    have hsub : S ⊆ nonUnitsIn u := fun x hx => ⟨hDu (hSD hx), hne x hx⟩
    have h1 : (1 : K) ∈ spanIn u (nonUnitsIn u) := by
      have : (1 : K) ∈ spanIn u S := hπu ▸ h1u
      exact Submodule.span_mono hsub this
    rw [hB.nonU_add ((hB.spec_iff).1 hua0).1] at h1
    exact h1.2 (Homogenization.isUnitIn_one u)
  obtain ⟨m, hm⟩ := (hB.mem_away hh0A hh0U.2.1).1 (hSD hσS)
  obtain ⟨H0, e0, hH0, hH0v⟩ := Homogenization.exists_isHomogeneous_aeval_eq_of_mem_projectiveChart (Λ := Λ) hs hh0A
  obtain ⟨C0, e1, hC0, hC0v⟩ := Homogenization.exists_isHomogeneous_aeval_eq_of_mem_projectiveChart (Λ := Λ) hs hm
  set c := h0 ^ m * σ with hc
  set G1 : MvPolynomial (Fin (N + 1)) Λ := X a0 * H0 * C0 with hG1
  set d1 := 1 + e0 + e1 with hd1
  have hG1h : G1.IsHomogeneous d1 := ((isHomogeneous_X Λ a0).mul hH0).mul hC0
  set g : Fin (N + 1) → K := fun b => aeval (fun i => s i / s b) G1 with hg
  have hgf : ∀ b, g b = s a0 / s b * aeval (fun i => s i / s b) H0 *
      aeval (fun i => s i / s b) C0 := by
    intro b; simp [hg, hG1, map_mul, aeval_X]
  have hgv : ∀ b, g b = (s a0 / s b) ^ d1 * (h0 * c) := by
    intro b; rw [hgf, hH0v, hC0v, hd1]; ring
  have hgR : ∀ b (R : Subalgebra Λ K), projectiveChart (k := Λ) s b ≤ R → g b ∈ R :=
    fun b R hb => hb (Homogenization.aeval_div_mem_projectiveChart s b G1)
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ hh0U.2.1) hσU.2.1
  have hg0 : ∀ b, g b ≠ 0 := fun b => by
    rw [hgv]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (hs a0) (hs b))) (mul_ne_zero hh0U.2.1 hc0)
  have hrad : ∀ b, ∀ R ∈ F.X, projectiveChart (k := Λ) s b ≤ R → g b ∈ radicalIn R (F.π R) := by
    intro b R hRX hb
    refine memRadicalOfNonUnitAtGeneralizations Λ K F.X F.π R (g b) F.var F.idl hRX (hgR b R hb) ?_
    intro R' hR'X hRR' h1
    have hb' : projectiveChart (k := Λ) s b ≤ R' := hb.trans hRR'
    refine ⟨hgR b R' hb', fun hU => h1 ?_⟩
    have ht : s a0 / s b ∈ R' := hb' (ExistsClosedEmbeddingIntoAmbient.div_mem_projectiveChart s b a0)
    have hH : aeval (fun i => s i / s b) H0 ∈ R' := hb' (Homogenization.aeval_div_mem_projectiveChart s b H0)
    have hC : aeval (fun i => s i / s b) C0 ∈ R' := hb' (Homogenization.aeval_div_mem_projectiveChart s b C0)
    rw [hgf] at hU
    have htU : IsUnitIn R' (s a0 / s b) := Homogenization.isUnitIn_left_of_mul (Homogenization.isUnitIn_left_of_mul hU (R'.mul_mem ht hH) hC) ht hH
    have hinv : s b / s a0 ∈ R' := by have := htU.2.2; rwa [inv_div] at this
    have hA' : projectiveChart (k := Λ) s a0 ≤ R' := Homogenization.projectiveChart_le_of_div_mem hs hb' hinv
    obtain ⟨b2, hb2⟩ : ∃ b2, R' ∈ spec (projectiveChart (k := Λ) s b2) :=
      Set.mem_iUnion.mp (hXo.1 hR'X)
    have hR'A : R' ∈ spec (projectiveChart (k := Λ) s a0) :=
      ExistsClosedEmbeddingIntoAmbient.mem_spec_projectiveChart_of_dominates hB hs hb2 ⟨le_rfl, subset_rfl⟩
        (fun i => hA' (ExistsClosedEmbeddingIntoAmbient.div_mem_projectiveChart s a0 i))
    have hh0R : h0 ∈ R' := hA' hh0A
    have hcR : c ∈ R' := hA' hm
    have hU2 : IsUnitIn R' (h0 * c * (s a0 / s b) ^ d1) := by
      have e : s a0 / s b * aeval (fun i => s i / s b) H0 * aeval (fun i => s i / s b) C0 =
          h0 * c * (s a0 / s b) ^ d1 := by rw [← hgf, hgv]; ring
      rw [← e]; exact hU
    have hhcU : IsUnitIn R' (h0 * c) := Homogenization.isUnitIn_left_of_mul hU2 (R'.mul_mem hh0R hcR) (R'.pow_mem ht _)
    have hh0U' : IsUnitIn R' h0 := Homogenization.isUnitIn_left_of_mul hhcU hh0R hcR
    have hcU : IsUnitIn R' c := Homogenization.isUnitIn_left_of_mul (by rwa [mul_comm] at hhcU) hcR hh0R
    have hDR' := hDle R' hA' hh0U'.2.2
    have hR'D : R' ∈ spec (away (projectiveChart (k := Λ) s a0) h0) := hB.mid hR'A hAD hDR'
    have hπR' := (hSgen R' hR'D).2
    have hσR : σ ∈ R' := hDR' (hSD hσS)
    have hσU' : IsUnitIn R' σ := Homogenization.isUnitIn_left_of_mul (by rw [mul_comm]; exact hcU) hσR (R'.pow_mem hh0R _)
    rw [hπR']
    have : (1 : K) = (⟨σ⁻¹, hσU'.2.2⟩ : R') • σ := by
      show (1 : K) = σ⁻¹ * σ; rw [inv_mul_cancel₀ hσU'.2.1]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hσS)
  set gI : IdealSheaf Λ K := fun R => spanIn R {x | ∃ b, projectiveChart (k := Λ) s b ≤ R ∧ x = g b} with hgI
  have hgspan : ∀ (R : Subalgebra Λ K) b, projectiveChart (k := Λ) s b ≤ R → gI R = spanIn R {g b} := by
    intro R b hb
    show (Submodule.span R {x | ∃ b, projectiveChart (k := Λ) s b ≤ R ∧ x = g b} : Set K) =
      (Submodule.span R {g b} : Set K)
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨b', hb', rfl⟩
      have e : g b' = (s b / s b') ^ d1 * g b := by
        have e2 : s b / s b' * (s a0 / s b) = s a0 / s b' := by field_simp [hs b, hs b']
        rw [hgv, hgv b, ← e2, mul_pow]; ring
      have hx : (s b / s b') ^ d1 ∈ R := R.pow_mem (hb' (ExistsClosedEmbeddingIntoAmbient.div_mem_projectiveChart s b' b)) _
      show g b' ∈ Submodule.span R {g b}
      rw [e]
      exact Submodule.smul_mem _ (⟨_, hx⟩ : R) (Submodule.mem_span_singleton_self _)
    · exact Submodule.span_mono (by rintro _ rfl; exact ⟨b, hb, rfl⟩)
  have hgIdl : IsCoherentIdeal F.X gI := by
    refine hI.loc fun R hRX => ?_
    obtain ⟨b, hbR⟩ : ∃ b, R ∈ spec (projectiveChart (k := Λ) s b) := Set.mem_iUnion.mp (hXo.1 hRX)
    obtain ⟨C, hC, hRC, -⟩ := hXo.2 R hRX
    obtain ⟨f, hfC, hfU, hsub⟩ := hB.spread hRC (Set.finite_range (fun i => s i / s b))
      (by rintro _ ⟨i, rfl⟩; exact Homogenization.le_of_mem_spec hB hbR (ExistsClosedEmbeddingIntoAmbient.div_mem_projectiveChart s b i))
    obtain ⟨hAc, hAsp⟩ := hB.away_chart hC hfC hfU.2.1
    have hbA : projectiveChart (k := Λ) s b ≤ away C f := Algebra.adjoin_le hsub
    refine ⟨away C f, {g b}, hAc, by rw [hAsp]; exact ⟨hRC, hfU⟩,
      ⟨Set.singleton_subset_iff.mpr (hgR b _ hbA),
        fun R' hR' => hgspan R' b (hbA.trans (Homogenization.le_of_mem_spec hB hR'))⟩,
      g b, rfl, hg0 b⟩
  have hcos : IsCosupportedIn F.X F.π gI := by
    intro R hRX x hx
    obtain ⟨b, hbR⟩ : ∃ b, R ∈ spec (projectiveChart (k := Λ) s b) := Set.mem_iUnion.mp (hXo.1 hRX)
    have hb := Homogenization.le_of_mem_spec hB hbR
    rw [hgspan R b hb] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨-, n, hn⟩ := hrad b R hRX hb
    refine ⟨R.mul_mem r.2 (hgR b R hb), n, ?_⟩
    rw [smul_pow]; exact Submodule.smul_mem _ _ hn
  obtain ⟨M0, hM0⟩ := hI.pow_le F.var F.idl hgIdl hcos
  refine ⟨d1 * (M0 + 1), Nat.mul_pos (by omega) (Nat.succ_pos _), G1 ^ (M0 + 1), hG1h.pow _,
    fun b R hRX hb => ?_, fun b hb => ?_⟩
  · rw [map_pow]
    apply hM0 (M0 + 1) (Nat.le_succ _) R hRX
    have hgb : g b ∈ gI R := by
      show g b ∈ (Submodule.span R {x | ∃ b, projectiveChart (k := Λ) s b ≤ R ∧ x = g b} : Set K)
      exact Submodule.subset_span ⟨b, hb, rfl⟩
    exact Submodule.pow_mem_pow _ (Submodule.subset_span hgb) _
  · rw [map_pow]
    refine ExistsClosedEmbeddingIntoAmbient.isUnitIn_pow hB ?_ _
    show IsUnitIn u (g b)
    rw [hgv]
    have htU : IsUnitIn u (s a0 / s b) := ⟨hb (ExistsClosedEmbeddingIntoAmbient.div_mem_projectiveChart s b a0), div_ne_zero (hs a0) (hs b),
      by rw [inv_div]; exact hAu (ExistsClosedEmbeddingIntoAmbient.div_mem_projectiveChart s a0 b)⟩
    exact ExistsClosedEmbeddingIntoAmbient.isUnitIn_mul_of_chartAxioms hB (ExistsClosedEmbeddingIntoAmbient.isUnitIn_pow hB htU _)
      (ExistsClosedEmbeddingIntoAmbient.isUnitIn_mul_of_chartAxioms hB hh0U (ExistsClosedEmbeddingIntoAmbient.isUnitIn_mul_of_chartAxioms hB (ExistsClosedEmbeddingIntoAmbient.isUnitIn_pow hB hh0U _) hσU))
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
