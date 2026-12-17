import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeChartRegularity
open IsLocalRing

theorem maximalIdeal_quotient_eq_map {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)] :
    maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) := by
  have h : ((maximalIdeal (R ⧸ I)).comap (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  rw [← IsLocalRing.eq_maximalIdeal h, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

theorem exists_maximalIdeal_eq_span_sup_span_singleton {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {x : R}
    (hx : x ∈ maximalIdeal R) [IsLocalRing (R ⧸ Ideal.span {x})] :
    ∃ L : Finset R, L.card ≤ (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ∧
      maximalIdeal R = Ideal.span (L : Set R) ⊔ Ideal.span {x} := by
  classical
  set q := Ideal.Quotient.mk (Ideal.span {x})
  have hfg : (maximalIdeal (R ⧸ Ideal.span {x})).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hsp⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  set g := Function.surjInv (f := q) Ideal.Quotient.mk_surjective
  have hg : ∀ z, q (g z) = z := Function.surjInv_eq _
  refine ⟨s.image g, ?_, le_antisymm ?_ ?_⟩
  · rw [← hs]; exact Finset.card_image_le
  · intro a ha
    have hqa : q a ∈ maximalIdeal (R ⧸ Ideal.span {x}) := by
      rw [maximalIdeal_quotient_eq_map]; exact Ideal.mem_map_of_mem _ ha
    have himg : maximalIdeal (R ⧸ Ideal.span {x}) =
        (Ideal.span ((s.image g : Finset R) : Set R)).map q := by
      rw [Ideal.map_span, ← hsp, Finset.coe_image, Set.image_image]
      simp [hg]
    rw [himg, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hqa
    obtain ⟨b, hb, hba⟩ := hqa
    have hab : a - b ∈ Ideal.span {x} := by
      rw [← Ideal.Quotient.eq]; exact hba.symm
    have : a = b + (a - b) := by ring
    rw [this]; exact Submodule.add_mem_sup hb hab
  · refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      intro l hl
      rw [Finset.coe_image] at hl
      obtain ⟨z, hz, rfl⟩ := hl
      have hzm : z ∈ maximalIdeal (R ⧸ Ideal.span {x}) := by
        rw [← hsp]; exact Ideal.subset_span hz
      rw [← hg z] at hzm
      by_contra hn
      rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
      exact (IsLocalRing.mem_maximalIdeal _).1 hzm (hn.map q)
    · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hx

theorem spanFinrank_maximalIdeal_le_quotient_add_one {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {x : R}
    (hx : x ∈ maximalIdeal R) [IsLocalRing (R ⧸ Ideal.span {x})] :
    (maximalIdeal R).spanFinrank ≤ (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by
  classical
  obtain ⟨L, hL, he⟩ := exists_maximalIdeal_eq_span_sup_span_singleton hx
  have : maximalIdeal R = Ideal.span ((insert x L : Finset R) : Set R) := by
    rw [he, Finset.coe_insert, Ideal.span_insert, sup_comm]
  rw [this]
  refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)) ?_
  rw [Set.ncard_coe_finset]
  exact le_trans (Finset.card_insert_le _ _) (by omega)

theorem spanFinrank_maximalIdeal_le_quotient_of_mem_sq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (hx2 : x ∈ maximalIdeal R ^ 2) [IsLocalRing (R ⧸ Ideal.span {x})] :
    (maximalIdeal R).spanFinrank ≤ (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank := by
  classical
  obtain ⟨L, hL, he⟩ := exists_maximalIdeal_eq_span_sup_span_singleton hx
  have hle : maximalIdeal R ≤ Ideal.span (L : Set R) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R)
      (IsNoetherian.noetherian _)
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]) ?_
    conv_lhs => rw [he]
    refine sup_le_sup_left ?_ _
    rw [Ideal.span_le, Set.singleton_subset_iff, smul_eq_mul, ← pow_two]; exact hx2
  have heq : maximalIdeal R = Ideal.span (L : Set R) :=
    le_antisymm hle (by rw [he]; exact le_sup_left)
  rw [heq]
  refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)) ?_
  rw [Set.ncard_coe_finset]; exact hL

theorem isRegularLocalRing_of_quotient_span_singleton {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (hnz : x ∈ nonZeroDivisors R)
    (hreg : IsRegularLocalRing (R ⧸ Ideal.span {x})) :
    IsRegularLocalRing R ∧ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters ![x] := by
  have : IsLocalRing (R ⧸ Ideal.span {x}) := hreg.toIsLocalRing
  have hdim :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hnz hx
  have hq := hreg.spanFinrank_maximalIdeal
  have hle := spanFinrank_maximalIdeal_le_quotient_add_one hx
  have hreg' : IsRegularLocalRing R := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [← hdim, ← hq]; exact_mod_cast hle
  refine ⟨hreg', ?_⟩
  have hx2 : x ∉ maximalIdeal R ^ 2 := by
    intro h2
    have h := spanFinrank_maximalIdeal_le_quotient_of_mem_sq hx h2
    have h3 := hreg'.spanFinrank_maximalIdeal
    rw [← hdim, ← hq] at h3
    have h4 : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 =
        (maximalIdeal R).spanFinrank := by
      exact_mod_cast h3.symm
    omega
  refine ⟨fun l => by fin_cases l; simpa using hx, ?_⟩
  rw [linearIndependent_unique_iff]
  simp only [Matrix.cons_val_fin_one, ne_eq]
  rw [Ideal.toCotangent_eq_zero]; exact hx2

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeChartRegularity
