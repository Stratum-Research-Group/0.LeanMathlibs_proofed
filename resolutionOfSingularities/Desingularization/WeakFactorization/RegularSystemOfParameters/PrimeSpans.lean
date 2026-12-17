import Mathlib
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorization
import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
open IsLocalRing

namespace Desingularization.WeakFactorization.RegularSystemOfParameters

universe u

variable {A : Type u} [CommRing A] [IsRegularLocalRing A] {ι : Type*} [Fintype ι]

theorem mem_maximalIdeal (Y : ι → A) (hY : Ideal.span (Set.range Y) = maximalIdeal A) (i : ι) :
    Y i ∈ maximalIdeal A := by
  rw [← hY]
  exact Ideal.subset_span ⟨i, rfl⟩

theorem linearIndependent_cotangent (Y : ι → A) (hY : Ideal.span (Set.range Y) = maximalIdeal A)
    (hdim : ringKrullDim A = (Fintype.card ι : WithBot ℕ∞)) :
    LinearIndependent (ResidueField A)
      (fun i => (maximalIdeal A).toCotangent ⟨Y i, _root_.Desingularization.WeakFactorization.RegularSystemOfParameters.mem_maximalIdeal Y hY i⟩ : ι → CotangentSpace A) := by
  have hfin : Module.finrank (ResidueField A) (CotangentSpace A) = Fintype.card ι := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace A).mp inferInstance
    rw [hdim] at h
    exact_mod_cast h
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ hfin.symm
  rw [top_le_iff]
  have hrange : Set.range (fun i => (maximalIdeal A).toCotangent
      ⟨Y i, mem_maximalIdeal Y hY i⟩ : ι → CotangentSpace A) =
      (maximalIdeal A).toCotangent '' Set.range (fun i => (⟨Y i, mem_maximalIdeal Y hY i⟩ :
        maximalIdeal A)) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange, CotangentSpace.span_image_eq_top_iff]
  apply Submodule.map_injective_of_injective (maximalIdeal A).injective_subtype
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
  exact hY

omit [Fintype ι] in
private theorem span_image_le_maximalIdeal_aux (Y : ι → A)
    (hY : Ideal.span (Set.range Y) = maximalIdeal A) (S : Set ι) :
    Ideal.span (Y '' S) ≤ maximalIdeal A :=
  hY ▸ Ideal.span_mono (Set.image_subset_range Y S)

theorem notMem_span_image_sup_sq (Y : ι → A) (hY : Ideal.span (Set.range Y) = maximalIdeal A)
    (hdim : ringKrullDim A = (Fintype.card ι : WithBot ℕ∞)) (S : Set ι) (s : ι) (hs : s ∉ S) :
    Y s ∉ Ideal.span (Y '' S) ⊔ maximalIdeal A ^ 2 := by
  intro hmem
  have hli := linearIndependent_cotangent Y hY hdim
  have key : ∀ x (hx : x ∈ Ideal.span (Y '' S)),
      (maximalIdeal A).toCotangent ⟨x, span_image_le_maximalIdeal_aux Y hY S hx⟩ ∈
        Submodule.span (ResidueField A)
          ((fun i => (maximalIdeal A).toCotangent ⟨Y i, mem_maximalIdeal Y hY i⟩ :
            ι → CotangentSpace A) '' S) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    | zero =>
      have e : (⟨0, span_image_le_maximalIdeal_aux Y hY S (Submodule.zero_mem _)⟩ :
          maximalIdeal A) = 0 := rfl
      rw [e, map_zero]
      exact Submodule.zero_mem _
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, span_image_le_maximalIdeal_aux Y hY S (Submodule.add_mem _ hx hy)⟩ :
          maximalIdeal A) = ⟨x, span_image_le_maximalIdeal_aux Y hY S hx⟩ +
            ⟨y, span_image_le_maximalIdeal_aux Y hY S hy⟩ := rfl
      rw [e, map_add]
      exact Submodule.add_mem _ ihx ihy
    | smul c x hx ihx =>
      have e : (⟨c • x, span_image_le_maximalIdeal_aux Y hY S (Submodule.smul_mem _ c hx)⟩ :
          maximalIdeal A) = c • ⟨x, span_image_le_maximalIdeal_aux Y hY S hx⟩ := rfl
      rw [e, map_smul, ← algebraMap_smul (ResidueField A)]
      exact Submodule.smul_mem _ _ ihx
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
  have hcot : (maximalIdeal A).toCotangent ⟨Y s, mem_maximalIdeal Y hY s⟩ =
      (maximalIdeal A).toCotangent ⟨a, span_image_le_maximalIdeal_aux Y hY S ha⟩ := by
    rw [Ideal.toCotangent_eq]
    have : Y s - a = b := by rw [← hab]; ring
    simpa [this] using hb
  exact hli.notMem_span_image hs (hcot ▸ key a ha)

theorem notMem_span_image_of_notMem (Y : ι → A) (hY : Ideal.span (Set.range Y) = maximalIdeal A)
    (hdim : ringKrullDim A = (Fintype.card ι : WithBot ℕ∞)) (S : Set ι) (s : ι) (hs : s ∉ S) :
    Y s ∉ Ideal.span (Y '' S) := by
  intro h
  exact notMem_span_image_sup_sq Y hY hdim S s hs (Ideal.mem_sup_left h)

theorem span_image_le_maximalIdeal (Y : ι → A) (hY : Ideal.span (Set.range Y) = maximalIdeal A) (S : Set ι) :
    Ideal.span (Y '' S) ≤ maximalIdeal A := by
  rw [← hY]
  exact Ideal.span_mono (Set.image_subset_range Y S)

theorem isPrime_span_image (Y : ι → A) (hY : Ideal.span (Set.range Y) = maximalIdeal A)
    (hdim : ringKrullDim A = (Fintype.card ι : WithBot ℕ∞)) (S : Finset ι) :
    (Ideal.span (Y '' (S : Set ι))).IsPrime := by
  classical
  set I := Ideal.span (Y '' (S : Set ι)) with hIdef
  have hIm : I ≤ maximalIdeal A := span_image_le_maximalIdeal Y hY _
  have hItop : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hIm
  haveI : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
  haveI : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  
  have hmax : maximalIdeal (A ⧸ I) = Ideal.span ((Ideal.Quotient.mk I ∘ Y) ''
      ((Finset.univ \ S : Finset ι) : Set ι)) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
      ← hY, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      by_cases hi : i ∈ S
      · have h0 : Ideal.Quotient.mk I (Y i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, hi, rfl⟩)
        rw [h0]
        exact Submodule.zero_mem _
      · exact Ideal.subset_span ⟨i, by simp [hi], rfl⟩
    · apply Ideal.span_mono
      rintro _ ⟨i, _, rfl⟩
      exact ⟨Y i, ⟨i, rfl⟩, rfl⟩
  have hmaxrk : (maximalIdeal (A ⧸ I)).spanFinrank ≤ Fintype.card ι - S.card := by
    rw [hmax]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ]
  have hIrk : I.spanFinrank ≤ S.card := by
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    rw [Set.ncard_coe_finset]
  have hScard : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have hdimle : ringKrullDim A ≤ ringKrullDim (A ⧸ I) + I.spanFinrank :=
    ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank I
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact hIm)
  rw [hdim] at hdimle
  have hreg : IsRegularLocalRing (A ⧸ I) := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    generalize ringKrullDim (A ⧸ I) = d at hdimle ⊢
    generalize (maximalIdeal (A ⧸ I)).spanFinrank = a at hmaxrk ⊢
    generalize I.spanFinrank = b at hIrk hdimle
    induction d using WithBot.recBotCoe with
    | bot => simp at hdimle
    | coe e =>
      induction e using ENat.recTopCoe with
      | top => exact le_top
      | coe k =>
        have h1 : Fintype.card ι ≤ k + b := by exact_mod_cast hdimle
        exact_mod_cast (show a ≤ k by omega)
  have hdom : IsDomain (A ⧸ I) :=
    Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isDomain _
  exact (Ideal.Quotient.isDomain_iff_prime I).mp hdom

end Desingularization.WeakFactorization.RegularSystemOfParameters
