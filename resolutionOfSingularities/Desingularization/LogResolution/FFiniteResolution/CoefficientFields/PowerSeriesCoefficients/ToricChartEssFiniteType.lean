import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricChartWithBoundary
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.InitialPowerInvariant
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricPPowerSpan

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

theorem exists_subset_of_cover_card_le_char (T : AddSubgroup Ω) (H : ℕ → AddSubgroup Ω) :
    ∀ n, n ≤ p → (∀ g ∈ T, ∃ ρ < n, g ∈ H ρ) → ∃ ρ < n, ∀ g ∈ T, g ∈ H ρ := by
  have hp : p.Prime := Fact.out
  intro n
  induction n with
  | zero =>
    intro _ h
    obtain ⟨ρ, hρ, -⟩ := h 0 T.zero_mem
    omega
  | succ n ih =>
    intro hn h
    by_cases hA : ∀ g ∈ T, ∃ ρ < n, g ∈ H ρ
    · obtain ⟨ρ, hρ, hT⟩ := ih (by omega) hA
      exact ⟨ρ, by omega, hT⟩
    push Not at hA
    obtain ⟨a, haT, ha⟩ := hA
    by_cases hB : ∀ g ∈ T, g ∈ H n
    · exact ⟨n, by omega, hB⟩
    push Not at hB
    obtain ⟨b, hbT, hb⟩ := hB
    have haN : a ∈ H n := by
      obtain ⟨ρ, hρ, h'⟩ := h a haT
      rcases (by omega : ρ < n ∨ ρ = n) with h1 | h1
      · exact absurd h' (ha ρ h1)
      · exact h1 ▸ h'
    have key : ∀ k : Fin p, ∃ ρ : Fin n, b + (k : ℕ) • a ∈ H ρ := by
      intro k
      obtain ⟨ρ, hρ, h'⟩ := h (b + (k : ℕ) • a) (T.add_mem hbT (T.nsmul_mem haT _))
      rcases (by omega : ρ < n ∨ ρ = n) with h1 | h1
      · exact ⟨⟨ρ, h1⟩, h'⟩
      · exfalso; subst h1; apply hb
        have := (H ρ).sub_mem h' ((H ρ).nsmul_mem haN k)
        simpa using this
    choose f hf using key
    obtain ⟨k, k', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
    have main : ∀ k k' : Fin p, k' < k → f k = f k' → False := by
      intro k k' hlt hfe
      set ρ := f k with hρdef
      have h1 := hf k
      have h2 := hf k'
      rw [← hfe] at h2
      set d := (k : ℕ) - k' with hd
      have hdk : (k : ℕ) = k' + d := by
        have : (k' : ℕ) < k := hlt
        omega
      have hda : d • a ∈ H ρ := by
        have := (H ρ).sub_mem h1 h2
        rw [hdk, add_nsmul] at this
        simpa using this
      have hd0 : 0 < d := by
        have : (k' : ℕ) < k := hlt
        omega
      have hdp : d < p := by have := k.2; omega
      have hcop : Nat.Coprime d p := (Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt hd0 hdp))
      obtain ⟨c, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
      have hca : (d * c) • a = a := by
        rw [nsmul_eq_mul]
        have e : ((d * c : ℕ) : Ω) = 1 := by
          have := Nat.mod_add_div (d * c) p
          rw [hc.2] at this
          rw [← this]; push_cast
          rw [CharP.cast_eq_zero Ω p]; ring
        rw [e, one_mul]
      have : a ∈ H ρ := by
        rw [← hca, mul_nsmul]
        exact (H ρ).nsmul_mem hda c
      exact ha ρ (f k).2 this
    rcases lt_or_gt_of_ne hne with h | h
    · exact (main k' k h heq.symm).elim
    · exact (main k k' h heq).elim

variable (w : Valuation Ω ℝ≥0)

def powMulMemPSpanAddSubgroup (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {N : ℕ} (τ : Fin N → Ω) (μ : Ω) (hμ : μ ∈ adicCompletion w R)
    (ρ : ℕ) : AddSubgroup Ω where
  carrier := {g | g ∈ adicCompletion w R ∧ ∃ m : ℕ, μ ^ (p * m + ρ) * g ∈ pPowerSpan p w R τ}
  zero_mem' := ⟨mem_adicCompletion_of_mem w R R.zero_mem, 0, by rw [mul_zero]; exact zero_mem_pPowerSpan R τ⟩
  add_mem' := by
    rintro f g ⟨hf, m1, h1⟩ ⟨hg, m2, h2⟩
    refine ⟨add_mem_adicCompletion w R hf hg, m1 + m2, ?_⟩
    have e : μ ^ (p * (m1 + m2) + ρ) * (f + g) =
        (μ ^ m2) ^ p * (μ ^ (p * m1 + ρ) * f) + (μ ^ m1) ^ p * (μ ^ (p * m2 + ρ) * g) := by ring
    rw [e]
    exact add_mem_pPowerSpan R τ (frobenius_mul_mem_pPowerSpan R hw τ h1 ((completionSubring w R hw).pow_mem hμ _))
      (frobenius_mul_mem_pPowerSpan R hw τ h2 ((completionSubring w R hw).pow_mem hμ _))
  neg_mem' := by
    rintro f ⟨hf, m, h⟩
    refine ⟨neg_mem_adicCompletion w R hf, m, ?_⟩
    rw [mul_neg]; exact neg_mem_pPowerSpan R τ h

theorem exists_pow_mul_mem_pPowerSpan (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1) {N : ℕ} (τ : Fin N → Ω) (μ : Ω)
    (hμ : μ ∈ adicCompletion w R)
    (hinv : ∀ f ∈ adicCompletion w R, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w R) ∧
      μ ^ K * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p) :
    ∀ f ∈ adicCompletion w R, ∃ m : ℕ, μ ^ (p * m) * f ∈ pPowerSpan p w R τ := by
  have hp : p.Prime := Fact.out
  have hcov := exists_subset_of_cover_card_le_char (p := p) (completionSubring w R hw).toAddSubgroup (powMulMemPSpanAddSubgroup w R hw τ μ hμ) p le_rfl (by
    intro g hg
    obtain ⟨K, a, ha, he⟩ := hinv g hg
    refine ⟨K % p, Nat.mod_lt _ hp.pos, hg, K / p, ?_⟩
    rw [Nat.div_add_mod]
    exact ⟨a, ha, he⟩)
  obtain ⟨ρ, hρ, hall⟩ := hcov
  intro f hf
  have hg : μ ^ (p - ρ) * f ∈ adicCompletion w R := mul_mem_adicCompletion w R hw ((completionSubring w R hw).pow_mem hμ _) hf
  obtain ⟨-, m, hm⟩ := hall _ hg
  refine ⟨m + 1, ?_⟩
  have e : μ ^ (p * m + ρ) * (μ ^ (p - ρ) * f) = μ ^ (p * (m + 1)) * f := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    rw [add_assoc, Nat.add_sub_cancel' hρ.le, Nat.mul_succ]
  rw [← e]; exact hm

theorem exists_prod_pow_mul_mem_of_mem_closure (Rs : Subring Ω) {r : ℕ} (X : Fin r → Ω) (hX : ∀ i, X i ∈ Rs) (hX0 : ∀ i, X i ≠ 0)
    {r' : ℕ} (x' : Fin r' → Ω) (B : Fin r' → Fin r → ℤ) (hB : ∀ j, x' j = ∏ i, X i ^ B j i) :
    ∀ u ∈ Subring.closure ((Rs : Set Ω) ∪ Set.range x'), ∃ Nn : ℕ, (∏ i, X i) ^ Nn * u ∈ Rs := by
  have hμ : (∏ i, X i) ∈ Rs := Rs.prod_mem fun i _ => hX i
  intro u hu
  refine Subring.closure_induction (p := fun u _ => ∃ Nn : ℕ, (∏ i, X i) ^ Nn * u ∈ Rs) ?_ ?_ ?_ ?_ ?_ ?_ hu
  · rintro x (hx | ⟨j, rfl⟩)
    · exact ⟨0, by simpa using hx⟩
    · refine ⟨∑ i, (B j i).natAbs, ?_⟩
      rw [hB j, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Rs.prod_mem fun i _ => ?_
      have hle : (B j i).natAbs ≤ ∑ i, (B j i).natAbs :=
        Finset.single_le_sum (f := fun i => (B j i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hnn : (0 : ℤ) ≤ ((∑ i, (B j i).natAbs : ℕ) : ℤ) + B j i := by
        have h1 : ((B j i).natAbs : ℤ) ≤ ((∑ i, (B j i).natAbs : ℕ) : ℤ) := by exact_mod_cast hle
        have h2 : -((B j i).natAbs : ℤ) ≤ B j i := by
          rw [Int.natCast_natAbs]; exact neg_abs_le _
        linarith
      have e : X i ^ (∑ i, (B j i).natAbs) * X i ^ B j i =
          X i ^ (((∑ i, (B j i).natAbs : ℕ) : ℤ) + B j i).toNat := by
        rw [← zpow_natCast, ← zpow_add₀ (hX0 i), ← zpow_natCast, Int.toNat_of_nonneg hnn]
      rw [e]; exact Rs.pow_mem (hX i) _
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · rintro x y - - ⟨n1, h1⟩ ⟨n2, h2⟩
    refine ⟨n1 + n2, ?_⟩
    have e : (∏ i, X i) ^ (n1 + n2) * (x + y) =
        (∏ i, X i) ^ n2 * ((∏ i, X i) ^ n1 * x) + (∏ i, X i) ^ n1 * ((∏ i, X i) ^ n2 * y) := by ring
    rw [e]
    exact Rs.add_mem (Rs.mul_mem (Rs.pow_mem hμ _) h1) (Rs.mul_mem (Rs.pow_mem hμ _) h2)
  · rintro x - ⟨n1, h1⟩
    exact ⟨n1, by rw [mul_neg]; exact Rs.neg_mem h1⟩
  · rintro x y - - ⟨n1, h1⟩ ⟨n2, h2⟩
    refine ⟨n1 + n2, ?_⟩
    have e : (∏ i, X i) ^ (n1 + n2) * (x * y) = ((∏ i, X i) ^ n1 * x) * ((∏ i, X i) ^ n2 * y) := by ring
    rw [e]; exact Rs.mul_mem h1 h2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricPPowerSpan

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.BoundaryLocalization Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricPPowerSpan Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricMonomialChange

variable (p : ℕ) [Fact p.Prime]

def ToricChartCompletionFinitelyPSpanned : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K : IntermediateField κ₀ Ω) (N : ℕ) (τ : Fin N → Ω) (d0 : RegularLocalChartData p w κ₀ τ),
      CoordsIsPBasisOfClosure p w K d0 → HasRankAndResidueCoords p w K d0 → (∀ f : d0.R, (f : Ω) ∈ closureSubfield w (K : Set Ω)) →
      ∀ (r' : ℕ) (x' : Fin r' → Ω) (A : Fin d0.r → Fin r' → ℕ) (B : Fin r' → Fin d0.r → ℤ),
        Desingularization.MultiplicativelyIndependentValues w x' → (∀ j, w (x' j) < 1) →
        (∀ i, ((d0.x i : d0.R) : Ω) = ∏ j, x' j ^ A i j) →
        (∀ j, x' j = ∏ i, ((d0.x i : d0.R) : Ω) ^ B j i) →
        ∀ (C : CoordinateChart p w d0.κ'' (chartField d0)) (e : Desingularization.rationalRank (Desingularization.restrict w (chartField d0)) = r'),
          (∀ j, C.boundary p w j = x' (Fin.cast e j)) → (∀ f : d0.R, (f : Ω) ∈ C.ambientSubring) →
          (∀ f ∈ C.ambientSubring, ∃ g ∈ Subring.closure ((d0.R : Set Ω) ∪ Set.range x'),
            ∃ h ∈ Subring.closure ((d0.R : Set Ω) ∪ Set.range x'), h ∈ C.ambientSubring ∧ h ≠ 0 ∧ h⁻¹ ∈ C.ambientSubring ∧ f = g / h) →
          ∃ (n : ℕ) (t : Fin n → Ω), (∀ i, t i ∈ C.ambientSubring) ∧ PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w C.ambientSubring) t

variable {p}

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartData Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricMonomialChange Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricCenterSubalgebra Desingularization.LogResolution.LocalMonomialization

variable (p : ℕ) [Fact p.Prime]

def ResidueIndepCardBddAboveOfEssFiniteType : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K : IntermediateField κ₀ Ω), Algebra.EssFiniteType κ₀ K →
    ∀ (N : ℕ) (τ : Fin N → Ω) (d0 : RegularLocalChartData p w κ₀ τ),
      CoordsIsPBasisOfClosure p w K d0 → HasRankAndResidueCoords p w K d0 → (∀ f : d0.R, (f : Ω) ∈ closureSubfield w (K : Set Ω)) →
      BddAbove {m | ∃ W : Fin m → K, Desingularization.AlgebraicIndependentResidues κ₀ (Desingularization.restrict w K) W}

def ResidueTrdegFractionFieldLeOfEssFiniteType : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K : IntermediateField κ₀ Ω), Algebra.EssFiniteType κ₀ K → ∀ (N : ℕ) (τ : Fin N → Ω) (d0 : RegularLocalChartData p w κ₀ τ),
      CoordsIsPBasisOfClosure p w K d0 → HasRankAndResidueCoords p w K d0 → (∀ f : d0.R, (f : Ω) ∈ closureSubfield w (K : Set Ω)) →
      Desingularization.residueTrdeg d0.κ'' (Desingularization.restrict w (chartField d0)) ≤ Desingularization.residueTrdeg κ₀ (Desingularization.restrict w K)

variable {p}

theorem residueIndepCardBddAboveOfEssFiniteType : ResidueIndepCardBddAboveOfEssFiniteType.{u} p := by
  intro Ω _ _ _ w _ κ₀ K hE N τ d0 _ _ _
  have hle : ∀ c : κ₀, w (c : Ω) ≤ 1 := fun c => by
    obtain ⟨b, hb⟩ := d0.res.1 c
    have hb1 : w (b : Ω) ≤ 1 := by
      by_cases h0 : (b : Ω) = 0
      · rw [h0, map_zero]; exact zero_le_one
      · exact (d0.triv b h0).le
    have e : (c : Ω) = ((c : Ω) - b) + b := by ring
    rw [e]; exact le_trans (w.map_add _ _) (max_le hb.le hb1)
  have htriv : Henselization.IsTrivialOn κ₀ Ω w := fun c hc => by
    have hc0 : (c : Ω) ≠ 0 := by
      intro h; apply hc; exact Subtype.ext h
    have hm : w (c : Ω) * w ((c⁻¹ : κ₀) : Ω) = 1 := by
      rw [← map_mul, Subfield.coe_inv, mul_inv_cancel₀ hc0, map_one]
    exact Desingularization.LogResolution.LocalUniformizationCharts.CenterLocalization.eq_one_of_mul_eq_one_of_le_one (hle c) (hle c⁻¹) hm
  exact (Desingularization.LogResolution.Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues (w := w) htriv K).2

theorem residueTrdegFractionFieldLe_of_residueIndepCardBddAbove (hb : ResidueIndepCardBddAboveOfEssFiniteType.{u} p) : ResidueTrdegFractionFieldLeOfEssFiniteType.{u} p := by
  intro Ω _ _ _ w hcw κ₀ K hE N τ d0 hSp hRk hF
  obtain ⟨j, hj⟩ := exists_ringHom_valuation_sub_lt_one w κ₀ d0.κ'' d0.triv d0.res.1
  have h1 : ∀ c : d0.κ'', w (c : Ω) ≤ 1 := fun c => by
    by_cases hc : (c : Ω) = 0
    · rw [hc, map_zero]; exact zero_le_one
    · exact (d0.triv c hc).le
  have hcl : ThickLocalUniformization.InValuationClosure w (chartField d0 : Set Ω) (K : Set Ω) := fun g hg =>
    StrassmannPreparation.exists_mem_sub_lt_of_mem_closureSubfield w K (chartField_subset_of_ring_subset d0 _ hF g hg)
  have hsub := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.residueTrdeg_set_subset_of_inValuationClosure w j hj h1 hcl
  unfold Desingularization.residueTrdeg
  rcases Set.eq_empty_or_nonempty {m | ∃ W : Fin m → chartField d0, Desingularization.AlgebraicIndependentResidues d0.κ'' (Desingularization.restrict w (chartField d0)) W} with he | hne
  · rw [he, csSup_empty]; exact Nat.zero_le _
  · exact csSup_le_csSup (hb Ω w hcw κ₀ K hE N τ d0 hSp hRk hF) hne hsub

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
