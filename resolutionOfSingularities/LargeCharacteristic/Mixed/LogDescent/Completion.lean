import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.Excellent.Unmixed
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.LocalInvariant.Completion
import LargeCharacteristic.LocalInvariant.BaseChangeCore

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Unfold

variable {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O)

theorem logOMu_eq_logMu [h : IsNoetherianRing O] :
    logOMu O e = logMu (logCompletion O) (logOFamily O e) := by
  rw [logOMu, dif_pos h]

theorem logOVal_eq_logVal {Ng : ℕ} (g : Gauge Ng) [h : IsNoetherianRing O] :
    logOVal g O e = logVal (logCompletion O) (logOFamily O e) g g := by
  rw [logOVal, dif_pos h]

theorem logOIdeal_eq_comap {Ng : ℕ} (g : Gauge Ng) [h : IsNoetherianRing O] (r : ℝ) :
    logOIdeal g O e r = (logDIdeal (logCompletion O) (logOFamily O e) g g r).comap
      (algebraMap O (logCompletion O)) := by
  rw [logOIdeal, dif_pos h]

theorem logOCentre_eq_comap {Ng : ℕ} (g : Gauge Ng) [h : IsNoetherianRing O] :
    logOCentre g O e = (logPStar (logCompletion O) (logOFamily O e) g g).comap
      (algebraMap O (logCompletion O)) := by
  rw [logOCentre, dif_pos h]

theorem logOWeights_eq_logEpStar {Ng : ℕ} (g : Gauge Ng) [h : IsNoetherianRing O] (j : ι) :
    logOWeights g O e j =
      logEpStar (logCompletion O) (logOFamily O e) g g (Fintype.equivFin ι j) := by
  rw [logOWeights, dif_pos h]

theorem logOFamily_span_eq :
    (Ideal.span (Set.range e)).map (algebraMap O (logCompletion O)) =
      Ideal.span (Set.range (logOFamily O e)) := by
  rw [Ideal.map_span, ← Set.range_comp]
  show _ = Ideal.span (Set.range ((⇑(algebraMap O (logCompletion O)) ∘ e) ∘
    (Fintype.equivFin ι).symm))
  rw [(Fintype.equivFin ι).symm.surjective.range_comp]

end Unfold

section Germ

variable {O : Type u} [CommRing O] [IsLocalRing O]

private theorem logCompletion_residue_equiv [IsNoetherianRing O] :
    Nonempty (ResidueField O ≃+* ResidueField (logCompletion O)) := by
  have hL := LocalInvariant.isLocalCompletion_adicCompletion O
  have := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hL
  refine ⟨RingEquiv.ofBijective (ResidueField.map (algebraMap O (logCompletion O)))
    ⟨RingHom.injective _, fun c => ?_⟩⟩
  obtain ⟨a, ha⟩ := LocalInvariant.baseChange_residue_surjective_of_isLocalCompletion hL c
  exact ⟨residue O a, by rw [ResidueField.map_residue]; exact ha⟩

private theorem logCompletion_ringChar [IsNoetherianRing O] :
    ringChar (ResidueField (logCompletion O)) = ringChar (ResidueField O) := by
  obtain ⟨φ⟩ := logCompletion_residue_equiv (O := O)
  have : CharP (ResidueField O) (ringChar (ResidueField O)) := ringChar.charP _
  have : CharP (ResidueField (logCompletion O)) (ringChar (ResidueField O)) :=
    charP_of_injective_ringHom (f := φ.toRingHom) φ.injective _
  exact ringChar.eq _ _

private theorem logCompletion_quotient_equiv [IsNoetherianRing O] {ι : Type} [Fintype ι]
    (e : ι → O) (he : ∀ j, e j ∈ maximalIdeal O) :
    ∃ (_ : Nontrivial (O ⧸ Ideal.span (Set.range e))) (_ : IsLocalRing (O ⧸ Ideal.span (Set.range e))),
      Nonempty ((logCompletion O ⧸ Ideal.span (Set.range (logOFamily O e))) ≃+*
        logCompletion (O ⧸ Ideal.span (Set.range e))) := by
  set I := Ideal.span (Set.range e) with hI
  have hIm : I ≤ maximalIdeal O := by
    rw [hI, Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact he j
  have hItop : I ≠ ⊤ := fun h => (IsLocalRing.maximalIdeal.isMaximal O).ne_top (top_le_iff.1 (h ▸ hIm))
  have h1 : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hItop
  have h2 : IsLocalRing (O ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  refine ⟨h1, h2, ?_⟩
  have hK : (maximalIdeal O).map (Ideal.Quotient.mk I) = maximalIdeal (O ⧸ I) := by
    have hc : ((maximalIdeal (O ⧸ I)).comap (Ideal.Quotient.mk I)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    rw [← IsLocalRing.eq_maximalIdeal hc]
    exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  obtain ⟨φ, -⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (maximalIdeal O) (maximalIdeal (O ⧸ I)) hK
  rw [Ideal.mk_ker, logOFamily_span_eq] at φ
  exact ⟨φ⟩

private theorem logCompletion_dim_quotient [IsNoetherianRing O] {ι : Type} [Fintype ι]
    (e : ι → O) (he : ∀ j, e j ∈ maximalIdeal O) :
    ringKrullDim (logCompletion O ⧸ Ideal.span (Set.range (logOFamily O e))) =
      ringKrullDim (O ⧸ Ideal.span (Set.range e)) := by
  obtain ⟨_, _, ⟨φ⟩⟩ := logCompletion_quotient_equiv e he
  rw [ringKrullDim_eq_of_ringEquiv φ, Excellent.completionFacts_ringKrullDim]

theorem logCompletion_quotient_isRegularLocalRing_iff [IsNoetherianRing O] {ι : Type} [Fintype ι]
    (e : ι → O) (he : ∀ j, e j ∈ maximalIdeal O) :
    IsRegularLocalRing (logCompletion O ⧸ Ideal.span (Set.range (logOFamily O e))) ↔
      IsRegularLocalRing (O ⧸ Ideal.span (Set.range e)) := by
  obtain ⟨_, _, ⟨φ⟩⟩ := logCompletion_quotient_equiv e he
  rw [← Excellent.completionFacts_isRegularLocalRing_iff (O ⧸ Ideal.span (Set.range e))]
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv φ, fun _ => IsRegularLocalRing.of_ringEquiv φ.symm⟩

theorem logLocal_completion_isLogGerm {p₀ d : ℕ} [IsNoetherianRing O] {ι : Type} [Fintype ι]
    {e : ι → O} (hO : LogLocal p₀ d O e) :
    IsLogGerm (logCompletion O) (logOFamily O e) p₀ (d + 2) ∧
      ringChar (ResidueField (logCompletion O)) = ringChar (ResidueField O) := by
  have := hO.isDomain
  have hL := LocalInvariant.isLocalCompletion_adicCompletion O
  have hloc := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hL
  have hchar := logCompletion_ringChar (O := O)
  obtain ⟨φ⟩ := logCompletion_residue_equiv (O := O)
  refine ⟨⟨Excellent.completionFacts_isNoetherianRing O, hL.isAdicComplete,
    Excellent.unmixed_isReduced hO.excellent, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hchar⟩
  · have := hO.infinite_residueField
    exact Infinite.of_injective φ φ.injective
  · obtain ⟨k, hk⟩ := Excellent.unmixed_exists_nat_dim O
    refine ⟨k, ?_, ?_, fun P hP => ?_⟩
    · have h := hO.dim_le
      rw [hk] at h
      have : k ≤ d + 1 := by exact_mod_cast h
      omega
    · rw [Excellent.completionFacts_ringKrullDim, hk]
    · rw [Excellent.unmixed_dim hO.excellent P hP, hk]
  · rw [hchar]; exact hO.prime_residueChar
  · rw [hchar]; exact hO.le_residueChar
  · refine Or.inr ⟨Fintype.card_pos_iff.2 hO.nonempty, fun j => ?_⟩
    rw [hchar]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hO.residueChar_mem ((Fintype.equivFin ι).symm j))
    refine Ideal.mem_span_singleton'.2 ⟨algebraMap O (logCompletion O) c, ?_⟩
    rw [logOFamily, ← map_mul, hc, map_natCast]
  · intro j
    rw [logOFamily, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (IsLocalRing.mem_maximalIdeal _).1 (hO.mem_maximalIdeal _) (hu.of_map _)
  · rw [logCompletion_dim_quotient e hO.mem_maximalIdeal, Excellent.completionFacts_ringKrullDim]
    exact hO.dim_quotient

end Germ

end LargeCharacteristic.Mixed

end
