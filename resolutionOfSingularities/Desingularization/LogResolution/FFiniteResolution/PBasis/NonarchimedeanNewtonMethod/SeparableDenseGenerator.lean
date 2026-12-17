import Desingularization.LogResolution.FFiniteResolution.PBasis.NonarchimedeanNewtonMethod.SeparableApproximationOfClosure
import Desingularization.LogResolution.FFiniteResolution.PBasis.NonarchimedeanNewtonMethod.SeparablePrimitiveElement
import Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentation
import Desingularization.LogResolution.FFiniteResolution.PBasis.GroundFieldChangeReductions
open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open Desingularization.LogResolution.ThickLocalUniformization

theorem existsSeparableDenseGenerator (p : ℕ) [hp : Fact p.Prime] : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsSeparableDenseGenerator.{u} p := by
  intro Ω _ _ _ w hc κ L hFF hValFFinite κ' ι ρ hρ hιρ hκ'triv hκ'L m N t₀ τ hτ ht₀ hτcl
  classical
  haveI : Algebra.EssFiniteType κ L := hValFFinite.1
  obtain ⟨s, f, M, h, σ, P, hsf, hσ, hP, hfrac⟩ := Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox.exists_generators_frobenius_presentation p κ L hFF τ hτ
  set E0 : IntermediateField κ' Ω := IntermediateField.adjoin κ' (Set.range t₀)
  set K0 : Subfield Ω := E0.toSubfield
  set Lsub : Subfield Ω := L.toSubfield
  set R0 : Subring Ω := (closureSubfield w Lsub).toSubring
  have hE0L : ∀ a ∈ K0, a ∈ closure w Lsub := by
    intro a ha
    have hle : K0 ≤ closureSubfield w Lsub := by
      show E0.toSubfield ≤ closureSubfield w Lsub
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro z (⟨c, rfl⟩ | ⟨i, rfl⟩)
      · exact (mem_closure_iff w).2 (hκ'L _ c.2)
      · exact (mem_closure_iff w).2 (ht₀ i _ rfl)
    exact hle ha
  set sfun : Empty ⊕ s → κ := Sum.elim (fun e => e.elim) (fun u => u.1)
  set eI : s → Empty ⊕ s → ℕ := fun u i => if i = Sum.inr u then 1 else 0
  set ex : κ → s → κ := fun c u => f c u.1
  have hex : ∀ c, c = ∑ u, (∏ i, sfun i ^ eI u i) * ex c u ^ p := by
    intro c
    have hmon : ∀ u : s, (∏ i, sfun i ^ eI u i) = u.1 := by
      intro u
      rw [Fintype.prod_eq_single (Sum.inr u) (fun i hi => by simp [eI, hi])]
      simp [eI, sfun]
    simp only [hmon]
    conv_lhs => rw [hsf c]
    rw [← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  set χ : κ →+* Ω := κ.subtype
  have memE0 : ∀ a ∈ κ', a ∈ K0 := fun a ha => by
    show a ∈ E0
    exact IntermediateField.algebraMap_mem E0 ⟨a, ha⟩
  set alK : κ → K0 := fun c => ⟨ι c, memE0 _ (ι c).2⟩
  have hal1 : ∀ c, w (alK c : Ω) ≤ 1 := fun c => by
    by_cases h0 : ι c = 0
    · simp [alK, h0]
    · exact (hκ'triv (ι c) h0).le
  have hcl : ∀ c, w (χ c - alK c) ≤ ρ := fun c => by
    rw [Valuation.map_sub_swap]; exact hιρ c
  set c0 : Empty → K0 := fun e => e.elim
  set P' : Fin M ⊕ s → (Fin N → Fin p) → MvPolynomial (Fin M) κ := Sum.elim P (fun u => P (σ u.1))
  set T : (Fin N → Fin p) → Ω := fun I => ((pMonomial p τ I : L) : Ω)
  set g : Fin M → Ω := fun i => (h i : Ω)
  have hxa : ∀ Q : MvPolynomial (Fin M) κ, ((aeval h Q : L) : Ω) = eval₂ χ g Q := fun Q => by
    rw [aeval_def]
    have := MvPolynomial.eval₂_comp_left (L.val : L →+* Ω) (algebraMap κ L) h Q
    exact this
  have hgi : ∀ i, g i = ∑ I, T I * (eval₂ χ g (P i I)) ^ p := fun i => by
    have e := congrArg (fun z : L => (z : Ω)) (hP i)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_pow, hxa] at e
    exact e
  have hP'' : ∀ j, Sum.elim g (fun u => χ (sfun (Sum.inr u))) j = ∑ I, T I * (eval₂ χ g (P' j I)) ^ p := by
    intro j
    cases j with
    | inl i => exact hgi i
    | inr u =>
      have e : χ (sfun (Sum.inr u)) = g (σ u.1) := by
        simp only [χ, sfun, g, Sum.elim_inr, hσ u.1 u.2]; rfl
      simp only [Sum.elim_inr]
      rw [e]; exact hgi _
  have hTcl : ∀ I, T I ∈ closure w K0 := by
    intro I
    have : ∀ j, ((τ j : L) : Ω) ∈ closureSubfield w K0 := fun j => (mem_closure_iff w).2 (hτcl j _ rfl)
    show ((pMonomial p τ I : L) : Ω) ∈ closureSubfield w K0
    unfold pMonomial
    simp only [IntermediateField.coe_prod, IntermediateField.coe_pow]
    exact (closureSubfield w K0).prod_mem fun j _ => (closureSubfield w K0).pow_mem (this j) _
  have hTapp : ∀ η : ℝ≥0, 0 < η → ∃ T' : (Fin N → Fin p) → K0, (∀ I, (T' I : Ω) ∈ R0) ∧
      ∀ I, w ((T' I : Ω) - T I) < η := by
    intro η hη
    have := fun I => (mem_closure_iff w).1 (hTcl I) η hη
    choose T' hT'K hT'η using this
    refine ⟨fun I => ⟨T' I, hT'K I⟩, fun I => hE0L _ (hT'K I), fun I => ?_⟩
    rw [Valuation.map_sub_swap]; exact hT'η I
  have hLR : ∀ a ∈ Lsub, a ∈ R0 := fun a ha => subset_closure w _ ha
  have hRal : ∀ c, (alK c : Ω) ∈ R0 := fun c => (mem_closure_iff w).2 (hκ'L _ (ι c).2)
  have hRχ : ∀ c, χ c ∈ R0 := fun c => hLR _ (IntermediateField.algebraMap_mem L c)
  have hRg : ∀ i, g i ∈ R0 := fun i => hLR _ (h i).2
  obtain ⟨h', z', -, -, hh'R, hz'R, hh'sep, hz'sep, hgK1, hχK1⟩ :=
    exists_separable_approximation_of_coeffs_mem_closure p K0 w hc R0 sfun χ eI ex hex c0 (fun e => e.elim) alK hal1 hρ hcl P' T g hP'' hTapp hRal hRχ hRg 1
      one_pos
  set H : Fin M ⊕ s → Ω := Sum.elim h' z'
  have hHsep : ∀ i, IsIntegral E0 (H i) ∧ IsSeparable E0 (H i) := fun i => by
    cases i with
    | inl i => exact hh'sep i
    | inr u => exact hz'sep u
  set H2 : Fin (Fintype.card (Fin M ⊕ s)) → Ω := fun i => H ((Fintype.equivFin (Fin M ⊕ s)).symm i)
  have hH2 : Set.range H2 = Set.range H := (Fintype.equivFin (Fin M ⊕ s)).symm.surjective.range_comp H
  obtain ⟨y, hyi, hys, hyeq⟩ := existsSeparablePrimitiveElement Ω κ' t₀ H2 (fun i => hHsep _)
  rw [hH2] at hyeq
  refine ⟨y, hyi, hys, ?_, ?_⟩
  · intro a ha
    set K1 : Subfield Ω := Subfield.closure ((K0 : Set Ω) ∪ Set.range h' ∪ Set.range z')
    have hK1 : ∀ z ∈ K1, z ∈ (IntermediateField.adjoin κ' (insert y (Set.range t₀)) : Set Ω) := by
      intro z hz
      rw [hyeq]
      have hle : K1 ≤ (IntermediateField.adjoin κ' (Set.range t₀ ∪ Set.range H)).toSubfield := by
        refine Subfield.closure_le.2 ?_
        rintro z ((hz | ⟨i, rfl⟩) | ⟨u, rfl⟩)
        · exact IntermediateField.adjoin.mono κ' _ _ Set.subset_union_left hz
        · exact IntermediateField.subset_adjoin κ' _ (Or.inr ⟨Sum.inl i, rfl⟩)
        · exact IntermediateField.subset_adjoin κ' _ (Or.inr ⟨Sum.inr u, rfl⟩)
      exact hle hz
    have hR : (Algebra.adjoin κ (Set.range h)).toSubring ≤ (closureSubfield w K1).toSubring.comap L.val.toRingHom := by
      rw [Algebra.adjoin_eq_ring_closure]
      refine Subring.closure_le.2 ?_
      rintro z (⟨c, rfl⟩ | ⟨i, rfl⟩)
      · exact hχK1 c
      · exact hgK1 i
    obtain ⟨a', ha', b', hb', hb0, hab⟩ := hfrac ⟨a, ha⟩
    have ha2 : a = ((a' : L) : Ω) / ((b' : L) : Ω) := by
      have hb0' : ((b' : L) : Ω) ≠ 0 := by
        intro h0; apply hb0; exact Subtype.ext h0
      rw [eq_div_iff hb0']
      have := congrArg (fun z : L => (z : Ω)) hab
      simpa using this
    have hmem : a ∈ closure w K1 := by
      rw [ha2]
      exact (closureSubfield w K1).div_mem (hR ha') (hR hb')
    exact (mem_closure_iff w).1 (closure_mono w hK1 hmem)
  · intro a ha
    rw [hyeq] at ha
    have hle : (IntermediateField.adjoin κ' (Set.range t₀ ∪ Set.range H)).toSubfield ≤ closureSubfield w Lsub := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro z (⟨c, rfl⟩ | (⟨i, rfl⟩ | ⟨i, rfl⟩))
      · exact (mem_closure_iff w).2 (hκ'L _ c.2)
      · exact (mem_closure_iff w).2 (ht₀ i _ rfl)
      · cases i with
        | inl i => exact mem_closure_of_mem_closure_closure w (hh'R i)
        | inr u => exact mem_closure_of_mem_closure_closure w (hz'R u)
    exact (mem_closure_iff w).1 (hle ha)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation
