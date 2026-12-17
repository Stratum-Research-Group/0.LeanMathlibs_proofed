import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.AllRanks.Local.Slicing.FirstGrading
import Foliation.Curves.Local.Uniformization.RegularParametersCotangent
import Foliation.Curves.LocalToGlobal.LocalRingTransport
import Foliation.Curves.LocalToGlobal.ChartLocalization
import Foliation.AllRanks.Local.GradedData.KummerStatements

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.CompleteModels

section Reg

variable {R : Type*} [CommRing R]

theorem toCotangent_sum [IsLocalRing R] {r : ℕ} (nb : Fin r → R) (hm : ∀ i, nb i ∈ maximalIdeal R) (c : Fin r → R)
    (hs : (∑ i, c i * nb i) ∈ maximalIdeal R) :
    (maximalIdeal R).toCotangent ⟨∑ i, c i * nb i, hs⟩ =
      ∑ i, residue R (c i) • (maximalIdeal R).toCotangent ⟨nb i, hm i⟩ := by
  have e : (⟨∑ i, c i * nb i, hs⟩ : maximalIdeal R) = ∑ i, c i • (⟨nb i, hm i⟩ : maximalIdeal R) := by
    apply Subtype.ext
    simp [smul_eq_mul]
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact (algebraMap_smul (ResidueField R) (c i) _).symm

theorem linearIndependent_toCotangent_iff [IsLocalRing R] {r : ℕ} (nb : Fin r → R) (hm : ∀ i, nb i ∈ maximalIdeal R) :
    LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨nb i, hm i⟩) ↔
      ∀ c : Fin r → R, (∑ i, c i * nb i) ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R := by
  have hsm : ∀ c : Fin r → R, (∑ i, c i * nb i) ∈ maximalIdeal R := fun c =>
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hm i)
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc i
    have h0 := h (fun i => residue R (c i)) (by
      rw [← toCotangent_sum nb hm c (hsm c)]
      exact (Ideal.toCotangent_eq_zero _ _).2 hc) i
    exact (residue_eq_zero_iff _).1 h0
  · intro h g hg i
    choose c hc using fun i => residue_surjective (R := R) (g i)
    have hg' : ∑ i, residue R (c i) • (maximalIdeal R).toCotangent ⟨nb i, hm i⟩ = 0 := by
      simpa only [hc] using hg
    rw [← toCotangent_sum nb hm c (hsm c), Ideal.toCotangent_eq_zero] at hg'
    rw [← hc i]
    exact (residue_eq_zero_iff _).2 (h c hg' i)

theorem isPartOfRegularSystem_iff [IsRegularLocalRing R] {r : ℕ} (nb : Fin r → R) :
    CodimOne.Local.Statement.IsPartOfRegularSystem nb ↔
      (∀ i, nb i ∈ maximalIdeal R) ∧
        ∀ c : Fin r → R, (∑ i, c i * nb i) ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R := by
  classical
  have hreg := (IsRegularLocalRing.iff_finrank_cotangentSpace R).1 inferInstance
  constructor
  · rintro ⟨e, nl, hspan, hdim⟩
    let y : Fin r ⊕ Fin e → R := Sum.elim nb nl
    have hspan' : Ideal.span (Set.range y) = maximalIdeal R := by
      rw [Set.Sum.elim_range]; exact hspan
    have hy : ∀ l, y l ∈ maximalIdeal R := fun l => by
      rw [← hspan']; exact Ideal.subset_span ⟨l, rfl⟩
    have hdim' : ringKrullDim R = (Fintype.card (Fin r ⊕ Fin e) : WithBot ℕ∞) := by
      rw [← hdim, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      simp
    have hli := Curves.Local.Uniformization.linearIndependent_toCotangent_of_regularParameters y hspan' hdim' hy
    have hm : ∀ i, nb i ∈ maximalIdeal R := fun i => hy (Sum.inl i)
    refine ⟨hm, (linearIndependent_toCotangent_iff nb hm).1 ?_⟩
    exact hli.comp Sum.inl Sum.inl_injective
  · rintro ⟨hm, hind⟩
    have hli := (linearIndependent_toCotangent_iff nb hm).2 hind
    let b := Module.Basis.sumExtend hli
    have : Finite (Fin r ⊕ ↑(Module.Basis.sumExtendIndex hli)) := Module.Finite.finite_basis b
    have : Finite ↑(Module.Basis.sumExtendIndex hli) :=
      Finite.of_injective (Sum.inr : _ → Fin r ⊕ _) Sum.inr_injective
    set e := Nat.card ↑(Module.Basis.sumExtendIndex hli) with he
    let eqv := Finite.equivFin ↑(Module.Basis.sumExtendIndex hli)
    choose lift hlift using fun j : Fin e => Ideal.toCotangent_surjective (maximalIdeal R) (b (Sum.inr (eqv.symm j)))
    let nl : Fin e → R := fun j => (lift j : R)
    refine ⟨e, nl, ?_, ?_⟩
    ·
      let s : Set (maximalIdeal R) := Set.range (fun i => (⟨nb i, hm i⟩ : maximalIdeal R)) ∪ Set.range lift
      have htop : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' s) = ⊤ := by
        rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
        rintro _ ⟨l, rfl⟩
        apply Submodule.subset_span
        rcases l with i | t
        · refine ⟨⟨nb i, hm i⟩, Or.inl ⟨i, rfl⟩, ?_⟩
          simp [b, Module.Basis.sumExtend, Equiv.Set.sumDiffSubset]
          rfl
        · refine ⟨lift (eqv t), Or.inr ⟨eqv t, rfl⟩, ?_⟩
          rw [hlift, Equiv.symm_apply_apply]
      have h2 := (IsLocalRing.CotangentSpace.span_image_eq_top_iff (s := s)).1 htop
      have h3 : Submodule.map (maximalIdeal R).subtype (Submodule.span R s) = maximalIdeal R := by
        rw [h2, Submodule.map_subtype_top]
      rw [Submodule.map_span] at h3
      rw [← h3]
      congr 1
      ext z
      simp only [s, Set.mem_image, Set.mem_union, Set.mem_range, Submodule.coe_subtype, nl]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩
        · exact ⟨_, Or.inr ⟨j, rfl⟩, rfl⟩
      · rintro ⟨w, (⟨i, rfl⟩ | ⟨j, rfl⟩), rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
    · rw [← hreg, Module.finrank_eq_nat_card_basis b, Nat.card_sum]
      simp [he]
      rw [← Set.Finite.cast_ncard_eq (Set.toFinite _)]
      rfl

end Reg

section Sub

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem isNonunitIn_iff_mem_maximalIdeal (T : Subalgebra k F) [IsLocalRing T] (x : T) :
    IsNonunitIn (T : Set F) (x : F) ↔ x ∈ maximalIdeal T := by
  rw [Curves.LocalToGlobal.isNonunitIn_iff_not_isUnit, mem_maximalIdeal, mem_nonunits_iff]

theorem maximalIdealOf_eq_maximalIdeal (T : Subalgebra k F) [IsLocalRing T] : maximalIdealOf k T = maximalIdeal T := by
  unfold maximalIdealOf
  have : {x : T | IsNonunitIn (T : Set F) (x : F)} = (maximalIdeal T : Set T) := by
    ext x; exact isNonunitIn_iff_mem_maximalIdeal T x
  rw [this, Ideal.span_eq]

theorem mem_maximalIdealSqSet_iff (T : Subalgebra k F) [IsLocalRing T] (x : T) :
    (x : F) ∈ Curves.GlobalStep.maximalIdealSqSet T ↔ x ∈ maximalIdeal T ^ 2 := by
  unfold Curves.GlobalStep.maximalIdealSqSet
  rw [maximalIdealOf_eq_maximalIdeal]
  constructor
  · rintro ⟨w, hw, hwx⟩
    have : w = x := Subtype.ext hwx
    rw [← this]; exact hw
  · intro hx; exact ⟨x, hx, rfl⟩

theorem nonunit_independent_iff_isPartOfRegularSystem (T : Subalgebra k F) [IsRegularLocalRing T] {r : ℕ} (n : Fin r → F) :
    ((∀ i, n i ∈ T ∧ IsNonunitIn (T : Set F) (n i)) ∧
      ∀ c : Fin r → F, (∀ i, c i ∈ T) → (∑ i, c i * n i) ∈ Curves.GlobalStep.maximalIdealSqSet T →
        ∀ i, IsNonunitIn (T : Set F) (c i)) ↔
    ∃ nb : Fin r → T, (∀ i, (nb i : F) = n i) ∧ CodimOne.Local.Statement.IsPartOfRegularSystem nb := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ⟨n i, (h1 i).1⟩, fun i => rfl, (isPartOfRegularSystem_iff _).2 ⟨fun i => ?_, fun c hc i => ?_⟩⟩
    · exact (isNonunitIn_iff_mem_maximalIdeal T _).1 (h1 i).2
    · have hs : ((∑ i, c i * (⟨n i, (h1 i).1⟩ : T) : T) : F) = ∑ i, (c i : F) * n i := by
        simp
      have := h2 (fun i => (c i : F)) (fun i => (c i).2) (by rw [← hs]; exact (mem_maximalIdealSqSet_iff T _).2 hc) i
      exact (isNonunitIn_iff_mem_maximalIdeal T _).1 this
  · rintro ⟨nb, hnb, hb⟩
    obtain ⟨hm, hind⟩ := (isPartOfRegularSystem_iff nb).1 hb
    refine ⟨fun i => ⟨hnb i ▸ (nb i).2, hnb i ▸ (isNonunitIn_iff_mem_maximalIdeal T _).2 (hm i)⟩, fun c hc hsq i => ?_⟩
    let c' : Fin r → T := fun i => ⟨c i, hc i⟩
    have hs : ((∑ i, c' i * nb i : T) : F) = ∑ i, c i * n i := by
      simp [c', hnb]
    have h2 : (∑ i, c' i * nb i) ∈ maximalIdeal T ^ 2 := (mem_maximalIdealSqSet_iff T _).1 (by rw [hs]; exact hsq)
    exact (isNonunitIn_iff_mem_maximalIdeal T (c' i)).2 (hind c' h2 i)

end Sub

section Tr

open Curves.LocalToGlobal

variable {k L E : Type u} [Field k] [Field L] [Algebra k L] [Field E] [Algebra k E]
  (j : L →+* E) (Ot : Subalgebra k L) (P : Subalgebra k E)
  (hOP : ∀ z, z ∈ Ot ↔ j z ∈ P) (hsurj : ∀ p ∈ P, ∃ z, j z = p)

include hOP hsurj in

theorem mem_localizationAt_transport_iff (M : Ideal P) [hM : M.IsPrime] (z : L) :
    z ∈ Desingularization.LogRegularModels.localizationAt Ot (M.comap (equivOfEmbedding j Ot P hOP hsurj)) ↔ j z ∈ Statement.RationalCharts.localizationAt P M := by
  set ψ := equivOfEmbedding j Ot P hOP hsurj
  rw [← SetLike.mem_coe, coe_localizationAt_eq_fractions, mem_localizationAt_iff P M hM]
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    refine ⟨ψ a, ψ b, hb, ?_⟩
    rw [map_div₀, equivOfEmbedding_apply, equivOfEmbedding_apply]
  · rintro ⟨a, b, hb, hz⟩
    refine ⟨ψ.symm a, ψ.symm b, ?_, ?_⟩
    · show ψ (ψ.symm b) ∉ M
      rwa [RingEquiv.apply_symm_apply]
    · apply j.injective
      rw [hz, map_div₀]
      congr 1
      · rw [← equivOfEmbedding_apply j Ot P hOP hsurj, RingEquiv.apply_symm_apply]
      · rw [← equivOfEmbedding_apply j Ot P hOP hsurj, RingEquiv.apply_symm_apply]

include hOP hsurj in
theorem localizationAt_transport_surjective (M : Ideal P) [hM : M.IsPrime] : ∀ p ∈ Statement.RationalCharts.localizationAt P M, ∃ z, j z = p := by
  intro p hp
  obtain ⟨a, b, -, rfl⟩ := (mem_localizationAt_iff P M hM p).1 hp
  obtain ⟨a', ha'⟩ := hsurj a a.2
  obtain ⟨b', hb'⟩ := hsurj b b.2
  exact ⟨a' / b', by rw [map_div₀, ha', hb']⟩

include hOP hsurj in

theorem partOfRegularParametersAt_iff_isPartOfRegularSystem (M : Ideal P) [hM : M.IsMaximal] {r : ℕ} (n1 : Fin r → L) :
    GradedData.PartOfRegularParametersAt n1 Ot (M.comap (equivOfEmbedding j Ot P hOP hsurj)) ↔
      ∃ _ : IsRegularLocalRing (Statement.RationalCharts.localizationAt P M), ∃ nb : Fin r → Statement.RationalCharts.localizationAt P M,
        (∀ i, (nb i : E) = j (n1 i)) ∧ CodimOne.Local.Statement.IsPartOfRegularSystem nb := by
  set ψ := equivOfEmbedding j Ot P hOP hsurj
  set T1 := Desingularization.LogRegularModels.localizationAt Ot (M.comap ψ)
  set T2 := Statement.RationalCharts.localizationAt P M
  have hl : ∀ z, z ∈ T1 ↔ j z ∈ T2 := mem_localizationAt_transport_iff j Ot P hOP hsurj M
  have hs : ∀ p ∈ T2, ∃ z, j z = p := localizationAt_transport_surjective j Ot P hOP hsurj M
  have hmax : (M.comap ψ).IsMaximal := Ideal.comap_isMaximal_of_equiv ψ

  have hv2 : ((∀ i, n1 i ∈ T1 ∧ IsNonunitIn (T1 : Set L) (n1 i)) ∧
      ∀ c : Fin r → L, (∀ i, c i ∈ T1) → (∑ i, c i * n1 i) ∈ Curves.GlobalStep.maximalIdealSqSet T1 →
        ∀ i, IsNonunitIn (T1 : Set L) (c i)) ↔
      ((∀ i, j (n1 i) ∈ T2 ∧ IsNonunitIn (T2 : Set E) (j (n1 i))) ∧
      ∀ c : Fin r → E, (∀ i, c i ∈ T2) → (∑ i, c i * j (n1 i)) ∈ Curves.GlobalStep.maximalIdealSqSet T2 →
        ∀ i, IsNonunitIn (T2 : Set E) (c i)) := by
    have hsq : ∀ z, z ∈ Curves.GlobalStep.maximalIdealSqSet T1 ↔ j z ∈ Curves.GlobalStep.maximalIdealSqSet T2 := mem_maximalIdealOf_sq_iff_of_embedding j T1 T2 hl hs
    have hnu : ∀ z, IsNonunitIn (T1 : Set L) z ↔ IsNonunitIn (T2 : Set E) (j z) := isNonunitIn_iff_of_embedding j T1 T2 hl hs
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ⟨(hl _).1 (h1 i).1, (hnu _).1 (h1 i).2⟩, fun c hc hsum i => ?_⟩
      choose c0 hc0 using fun i => hs (c i) (hc i)
      have e : j (∑ i, c0 i * n1 i) = ∑ i, c i * j (n1 i) := by
        rw [map_sum]; simp [hc0]
      have := h2 c0 (fun i => (hl _).2 (by rw [hc0]; exact hc i)) ((hsq _).2 (by rw [e]; exact hsum)) i
      rw [← hc0 i]; exact (hnu _).1 this
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ⟨(hl _).2 (h1 i).1, (hnu _).2 (h1 i).2⟩, fun c hc hsum i => ?_⟩
      have e : j (∑ i, c i * n1 i) = ∑ i, j (c i) * j (n1 i) := by rw [map_sum]; simp
      exact (hnu _).2 (h2 (fun i => j (c i)) (fun i => (hl _).1 (hc i)) (by rw [← e]; exact (hsq _).1 hsum) i)
  constructor
  · rintro ⟨-, hreg, h1, h2⟩
    haveI : IsRegularLocalRing T2 := IsRegularLocalRing.of_ringEquiv (equivOfEmbedding j T1 T2 hl hs)
    exact ⟨this, (nonunit_independent_iff_isPartOfRegularSystem T2 _).1 (hv2.1 ⟨h1, h2⟩)⟩
  · rintro ⟨hreg, hv⟩
    haveI : IsRegularLocalRing T1 := isRegularLocalRing_of_embedding j T1 T2 hl hs
    obtain ⟨h1, h2⟩ := hv2.2 ((nonunit_independent_iff_isPartOfRegularSystem T2 _).2 hv)
    exact ⟨hmax, this, h1, h2⟩

end Tr

end Foliation.AllRanks.Local.Slicing
