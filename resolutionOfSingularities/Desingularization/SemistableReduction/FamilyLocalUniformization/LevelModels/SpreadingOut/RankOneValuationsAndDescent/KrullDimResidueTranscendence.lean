import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HeightTranscendenceDegree
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormulaAtPoint
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula
open IsLocalRing

theorem exists_lifts_transcendenceBasis_residueField {kk S : Type u} [Field kk] [CommRing S] [IsLocalRing S] [Algebra kk S] {d : ℕ}
    (hd : Algebra.trdeg kk (ResidueField S) = d) :
    ∃ W : Fin d → S, (∀ Q : MvPolynomial (Fin d) kk, Q ≠ 0 → IsUnit (MvPolynomial.aeval W Q)) ∧
      ∀ f : S, ∃ Q : MvPolynomial (Option (Fin d)) kk, Q ≠ 0 ∧
        MvPolynomial.aeval (fun o => Option.elim o f W) Q ∈ maximalIdeal S := by
  classical
  let ρ : S →ₐ[kk] ResidueField S := IsScalarTower.toAlgHom kk S (ResidueField S)
  have hρ : ∀ s : S, ρ s = 0 ↔ s ∈ maximalIdeal S := fun s => residue_eq_zero_iff s
  obtain ⟨W, hW⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.exists_algebraicIndependent_of_isIntegral (kk := kk) (C := S) (Bo := S) ρ (fun x => by
    obtain ⟨a, rfl⟩ := residue_surjective x
    exact ⟨a, 1, by rw [map_one, div_one]; rfl⟩) hd
  have hW' : AlgebraicIndependent kk (fun i => ρ (W i)) := hW
  have hc : ∀ {σ : Type} (w : σ → S) (Q : MvPolynomial σ kk),
      ρ (MvPolynomial.aeval w Q) = MvPolynomial.aeval (fun i => ρ (w i)) Q := fun w Q => by
    rw [← MvPolynomial.comp_aeval]; rfl
  refine ⟨W, fun Q hQ => ?_, fun f => ?_⟩
  · by_contra hu
    have h0 : ρ (MvPolynomial.aeval W Q) = 0 := (hρ _).2 ((mem_maximalIdeal _).2 hu)
    rw [hc] at h0
    exact hQ ((algebraicIndependent_iff.1 hW') Q h0)
  · have hb : IsTranscendenceBasis kk (fun i => ρ (W i)) :=
      hW'.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using hd.le)
    have halg := hb.isAlgebraic
    have hn : ¬ AlgebraicIndependent kk (fun o : Option (Fin d) => o.elim (ρ f) (fun i => ρ (W i))) := by
      rw [hW'.option_iff_transcendental]
      exact fun ht => ht (halg.isAlgebraic (ρ f))
    rw [algebraicIndependent_iff] at hn
    push Not at hn
    obtain ⟨Q, h0, hQ⟩ := hn
    refine ⟨Q, hQ, (hρ _).1 ?_⟩
    rw [hc]
    have e : (fun i : Option (Fin d) => ρ (i.elim f W)) = fun o => o.elim (ρ f) fun i => ρ (W i) := by
      funext o; cases o <;> rfl
    rw [e]; exact h0

theorem exists_ringKrullDim_quotient_span_singleton_add_one {S : Type u} [CommRing S] [IsDomain S] [IsLocalRing S] [IsNoetherianRing S] {t : S} (h0 : t ≠ 0)
    (ht : t ∈ maximalIdeal S) {h' : ℕ} (hS : ringKrullDim S = h') :
    ∃ h : ℕ, h' = h + 1 ∧ ringKrullDim (S ⧸ Ideal.span {t}) = h := by
  have e := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero h0) ht
  rw [hS] at e
  haveI : Nontrivial (S ⧸ Ideal.span {t}) := Ideal.Quotient.nontrivial_iff.2 (fun e' => by
    have : (1 : S) ∈ maximalIdeal S := (Ideal.span_singleton_le_iff_mem _).2 ht (e' ▸ Submodule.mem_top)
    exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal S).ne_top this)
  have hnn : (0 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Ideal.span {t}) := ringKrullDim_nonneg_of_nontrivial
  generalize ringKrullDim (S ⧸ Ideal.span {t}) = D at e hnn
  induction D using WithBot.recBotCoe with
  | bot => exact absurd hnn (by simp)
  | coe D =>
    induction D using ENat.recTopCoe with
    | top => exact absurd e (by
        intro e
        have : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := rfl
        rw [this] at e
        have e2 : ((⊤ : ℕ∞) : WithBot ℕ∞) = (((h' : ℕ∞)) : WithBot ℕ∞) := e
        exact ENat.top_ne_natCast h' (WithBot.coe_injective e2))
    | coe D =>
      refine ⟨D, ?_, rfl⟩
      have e2 : (((D + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) = (((h' : ℕ∞)) : WithBot ℕ∞) := by
        refine Eq.trans ?_ e; push_cast; rfl
      exact (ENat.natCast_inj.1 (WithBot.coe_injective e2)).symm

variable {kk F : Type u} [Field kk] [Field F] [Algebra kk F]

theorem ringKrullDim_add_trdeg_residueField_eq [Desingularization.PerfectBaseField kk] {Bo S : Subalgebra kk F} (hfg : Bo.FG) (hfr : ∀ x : F, ∃ a ∈ Bo, ∃ b ∈ Bo, b ≠ 0 ∧ x = a / b)
    {N : ℕ} (hN : Algebra.trdeg kk F = N) (q : Ideal Bo) [hq : q.IsPrime] (h : Bo ≤ S) [IsLocalRing S]
    (hl : @IsLocalization.AtPrime Bo _ S _ (Subalgebra.inclusion h).toRingHom.toAlgebra q _) :
    ∃ h' d : ℕ, ringKrullDim S = h' ∧ Algebra.trdeg kk (ResidueField S) = d ∧ h' + d = N := by
  obtain ⟨a, b, ha, hb, hs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.exists_height_add_trdeg_eq hfg hfr hN q hq
  refine ⟨a, b, ?_, ?_, hs⟩
  · letI : Algebra Bo S := (Subalgebra.inclusion h).toRingHom.toAlgebra
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q S, ha]
    rfl
  · rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TrdegResidueField.trdeg_residueField_eq_trdeg_fractionRing_quotient Bo S h q hl, hb]

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula
