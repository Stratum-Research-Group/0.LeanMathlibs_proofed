import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentBasisExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open IsLocalRing

theorem exists_homogeneous_params_of_minimalPrimes_isHomogeneous {A Rl σ : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing Rl] [Algebra A Rl]
    [SetLike σ A] [AddSubmonoidClass σ A] {j : ℕ} (𝒜 : (Fin j → ℤ) → σ) [GradedRing 𝒜]
    (q : Ideal A) [q.IsPrime] (hq : q.IsHomogeneous 𝒜) [IsLocalization.AtPrime Rl q] [IsLocalRing Rl]
    {m : ℕ} (x : Fin m → Rl) (α : Fin m → ℕ) (hmax : Ideal.span (Set.range x) = maximalIdeal Rl)
    (hdim : ringKrullDim Rl = m) (I : Ideal A) (_hI : I.IsHomogeneous 𝒜)
    (hIx : I.map (algebraMap A Rl) = Ideal.span {∏ i, x i ^ α i})
    (hmin : ∀ P ∈ I.minimalPrimes, P.IsHomogeneous 𝒜) :
    ∃ (x' : Fin m → A) (dx : Fin m → Fin j → ℤ) (u : Rl), IsUnit u ∧ (∀ i, x' i ∈ 𝒜 (dx i)) ∧
      (∀ i, x' i ∈ q) ∧ Ideal.span (Set.range fun i => algebraMap A Rl (x' i)) = maximalIdeal Rl ∧
      algebraMap A Rl (∏ i, x' i ^ α i) = u * ∏ i, x i ^ α i := by
  classical
  have : IsNoetherianRing Rl := IsLocalization.isNoetherianRing q.primeCompl Rl ‹_›
  obtain ⟨hreg, hx, hli⟩ := isRegularLocalRing_of_span_eq_maximalIdeal x hmax hdim
  have key := fun i (hi : α i ≠ 0) => exists_homogeneous_associated_of_map_eq_span_prod_pow 𝒜 q x α hreg hx hli I hIx hmin i hi
  choose dd hh hhd hhq hass using key
  choose ua hua using fun i (hi : α i ≠ 0) => hass i hi
  have e1 : ∀ i (hi : α i ≠ 0), algebraMap A Rl (hh i hi) = ↑(ua i hi)⁻¹ * x i := by
    intro i hi
    rw [← hua i hi, mul_comm, mul_assoc, Units.mul_inv, mul_one]
  let vA : A → CotangentSpace Rl := fun a => cotangentClass (algebraMap A Rl a)
  have hqm : ∀ a ∈ q, algebraMap A Rl a ∈ maximalIdeal Rl := fun a ha => by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q Rl]; exact Ideal.mem_map_of_mem _ ha
  let f : {i // α i ≠ 0} → CotangentSpace Rl := fun i => vA (hh i.1 i.2)
  have hfeq : ∀ i : {i // α i ≠ 0}, f i =
      residue Rl ↑(ua i.1 i.2)⁻¹ • (maximalIdeal Rl).toCotangent ⟨x i, hx i⟩ := by
    intro i
    show cotangentClass _ = _
    rw [e1, cotangentClass_mul _ _ (hx i), cotangentClass_of_mem (hx i)]
  have hf : LinearIndependent (ResidueField Rl) f := by
    have h1 := (hli.comp (fun i : {i // α i ≠ 0} => i.1) Subtype.val_injective).units_smul
      (fun i => Units.map (residue Rl).toMonoidHom (ua i.1 i.2)⁻¹)
    convert h1 using 1
    funext i
    rw [hfeq]
    rfl
  set Hq : Set A := {a | a ∈ q ∧ SetLike.IsHomogeneousElem 𝒜 a} with hHq
  have hH : Submodule.span (ResidueField Rl) (vA '' Hq) = ⊤ := by
    have hT : algebraMap A Rl '' Hq ⊆ maximalIdeal Rl := by rintro _ ⟨a, ha, rfl⟩; exact hqm a ha.1
    have := (span_eq_maximalIdeal_iff_span_cotangentClass_eq_top _ hT).1 (by
      rw [← Ideal.map_span, ← eq_span_isHomogeneousElem 𝒜 hq, IsLocalization.AtPrime.map_eq_maximalIdeal])
    rwa [Set.image_image] at this
  have hfr : Module.finrank (ResidueField Rl) (CotangentSpace Rl) = m := by
    have h1 := hreg.spanFinrank_maximalIdeal
    rw [hdim] at h1
    have h2 : (maximalIdeal Rl).spanFinrank = m := by exact_mod_cast h1
    rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, h2]
  obtain ⟨g, hgH, hgspan⟩ := exists_extension_span_eq_top_of_span_eq_top hfr (fun i => α i ≠ 0) f hf (vA '' Hq) hH
  have hpre : ∀ i : {i // ¬ α i ≠ 0}, ∃ a, a ∈ q ∧ SetLike.IsHomogeneousElem 𝒜 a ∧ vA a = g i := by
    intro i
    rcases hgH i with ⟨a, ha, e⟩ | h0
    · exact ⟨a, ha.1, ha.2, e⟩
    · exact ⟨0, q.zero_mem, ⟨0, zero_mem _⟩, by rw [h0]; show cotangentClass _ = 0; rw [map_zero, cotangentClass_zero]⟩
  choose pre hpreq hpreh hprev using hpre
  let x' : Fin m → A := fun i => if h : α i ≠ 0 then hh i h else pre ⟨i, h⟩
  have hx'q : ∀ i, x' i ∈ q := by
    intro i; by_cases h : α i ≠ 0
    · simp only [x', dif_pos h]; exact hhq i h
    · simp only [x', dif_neg h]; exact hpreq _
  have hx'h : ∀ i, SetLike.IsHomogeneousElem 𝒜 (x' i) := by
    intro i; by_cases h : α i ≠ 0
    · simp only [x', dif_pos h]; exact ⟨dd i h, hhd i h⟩
    · simp only [x', dif_neg h]; exact hpreh _
  choose dx hdx using hx'h
  let UU : Fin m → Rlˣ := fun i => if h : α i ≠ 0 then (ua i h)⁻¹ else 1
  let U : Rlˣ := ∏ i, UU i ^ α i
  refine ⟨x', dx, ↑U, U.isUnit, hdx, hx'q, ?_, ?_⟩
  · have hT : Set.range (fun i => algebraMap A Rl (x' i)) ⊆ maximalIdeal Rl := by
      rintro _ ⟨i, rfl⟩; exact hqm _ (hx'q i)
    rw [span_eq_maximalIdeal_iff_span_cotangentClass_eq_top _ hT, eq_top_iff, ← hgspan, Submodule.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · apply Submodule.subset_span
      refine ⟨algebraMap A Rl (x' i.1), ⟨i.1, rfl⟩, ?_⟩
      simp only [x', dif_pos i.2]
      rfl
    · apply Submodule.subset_span
      refine ⟨algebraMap A Rl (x' i.1), ⟨i.1, rfl⟩, ?_⟩
      simp only [x', dif_neg i.2]
      exact hprev i
  · have hfac : ∀ i, algebraMap A Rl (x' i) ^ α i = (↑(UU i) * x i) ^ α i := by
      intro i; by_cases h : α i ≠ 0
      · simp only [x', UU, dif_pos h]; rw [e1 i h]
      · rw [not_not.1 h, pow_zero, pow_zero]
    rw [map_prod]
    simp only [map_pow]
    rw [Finset.prod_congr rfl (fun i _ => hfac i)]
    simp only [U, mul_pow, Finset.prod_mul_distrib, Units.coe_prod, Units.val_pow_eq_pow_val]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
