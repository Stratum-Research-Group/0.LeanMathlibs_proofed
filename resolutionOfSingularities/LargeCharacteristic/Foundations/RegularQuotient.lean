import Mathlib

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

private lemma regularQuotient_linearIndependent {R : Type*} [CommRing R] [IsLocalRing R]
    {ι : Type*} [Fintype ι] (x : ι → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (hind : ∀ a : ι → R, ∑ i, a i * x i ∈ maximalIdeal R ^ 2 → ∀ i, a i ∈ maximalIdeal R) :
    LinearIndependent (ResidueField R)
      (fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  choose a ha using fun i => residue_surjective (c i)
  have hmem : ∑ i, a i * x i ∈ maximalIdeal R :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hx i)
  have h1 : (maximalIdeal R).toCotangent ⟨∑ i, a i * x i, hmem⟩ = 0 := by
    rw [← hc]
    have : (⟨∑ i, a i * x i, hmem⟩ : maximalIdeal R) = ∑ i, a i • (⟨x i, hx i⟩ : maximalIdeal R) := by
      ext1
      simp [smul_eq_mul]
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← ha i, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
  rw [Ideal.toCotangent_eq_zero] at h1
  rw [← ha i, residue_eq_zero_iff]
  exact hind a h1 i

private lemma regularQuotient_exists_complement {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {ι : Type*} [Fintype ι] (x : ι → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (hind : ∀ a : ι → R, ∑ i, a i * x i ∈ maximalIdeal R ^ 2 → ∀ i, a i ∈ maximalIdeal R) :
    ∃ (e : ℕ) (t : Fin e → R), e + Fintype.card ι =
        Module.finrank (ResidueField R) (CotangentSpace R) ∧
      maximalIdeal R = Ideal.span (Set.range x ∪ Set.range t) := by
  classical
  set v := fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩ with hv
  have hli := regularQuotient_linearIndependent x hx hind
  set W := Submodule.span (ResidueField R) (Set.range v) with hW_def
  have hW : Module.finrank (ResidueField R) W = Fintype.card ι := finrank_span_eq_card hli
  let bq := Module.finBasis (ResidueField R) (CotangentSpace R ⧸ W)
  have hsurj : ∀ j, ∃ t : maximalIdeal R, W.mkQ ((maximalIdeal R).toCotangent t) = bq j := by
    intro j
    obtain ⟨w, hw⟩ := W.mkQ_surjective (bq j)
    obtain ⟨t, rfl⟩ := (maximalIdeal R).toCotangent_surjective w
    exact ⟨t, hw⟩
  choose t ht using hsurj
  have hspan : Submodule.span R
      (Set.range (fun i => (⟨x i, hx i⟩ : maximalIdeal R)) ∪ Set.range t) = ⊤ := by
    rw [← CotangentSpace.span_image_eq_top_iff]
    set S := Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent ''
      (Set.range (fun i => (⟨x i, hx i⟩ : maximalIdeal R)) ∪ Set.range t)) with hS
    have hWS : W ≤ S := by
      rw [hW_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩
    have hmap : S.map W.mkQ = ⊤ := by
      rw [eq_top_iff, ← bq.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨_, Submodule.subset_span ⟨t j, Or.inr ⟨j, rfl⟩, rfl⟩, ht j⟩
    have := Submodule.comap_map_mkQ W S
    rw [hmap, Submodule.comap_top, sup_eq_right.mpr hWS] at this
    exact this.symm
  refine ⟨_, fun j => (t j : R), ?_, ?_⟩
  · rw [← hW, Submodule.finrank_quotient_add_finrank]
  · have := congrArg (Submodule.map (maximalIdeal R).subtype) hspan
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at this
    refine this.symm.trans (congrArg _ ?_)
    rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl

theorem regularQuotient_of_independent {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {ι : Type*} [Fintype ι] (x : ι → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (hind : ∀ a : ι → R, ∑ i, a i * x i ∈ maximalIdeal R ^ 2 → ∀ i, a i ∈ maximalIdeal R) :
    IsRegularLocalRing (R ⧸ Ideal.span (Set.range x)) ∧
      ringKrullDim (R ⧸ Ideal.span (Set.range x)) + (Fintype.card ι : WithBot ℕ∞) =
        ringKrullDim R := by
  classical
  obtain ⟨e, t, hq, hmR⟩ := regularQuotient_exists_complement x hx hind
  set I := Ideal.span (Set.range x) with hIdef
  have hIm : I ≤ maximalIdeal R := Ideal.span_le.mpr (Set.range_subset_iff.mpr hx)
  have hIt : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hIm
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIt
  have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  set d := (maximalIdeal R).spanFinrank with hd_def
  have hd : ringKrullDim R = d := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  have hV : Module.finrank (ResidueField R) (CotangentSpace R) = d :=
    (spanFinrank_maximalIdeal_eq_finrank_cotangentSpace (R := R)).symm
  rw [hV] at hq
  have hmQ : maximalIdeal (R ⧸ I) = Ideal.span (Set.range fun j => Ideal.Quotient.mk I (t j)) := by
    have hmR' := congrArg (Ideal.map (Ideal.Quotient.mk I)) hmR
    rw [Ideal.map_span, Set.image_union] at hmR'
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, hmR']
    apply le_antisymm
    · rw [Ideal.span_le]
      intro z hz
      rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · obtain ⟨i, rfl⟩ := hw
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show x i ∈ I from hIdef ▸ Ideal.subset_span ⟨i, rfl⟩)]
        exact zero_mem _
      · obtain ⟨j, rfl⟩ := hw
        exact Ideal.subset_span ⟨j, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span (Set.mem_union_right _ ⟨t j, ⟨j, rfl⟩, rfl⟩)
  have hsf : (maximalIdeal (R ⧸ I)).spanFinrank ≤ e := by
    rw [hmQ]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
  have hup : ringKrullDim (R ⧸ I) ≤ e :=
    (ringKrullDim_le_spanFinrank_maximalIdeal _).trans (by exact_mod_cast hsf)
  have hlow : ringKrullDim R ≤ ringKrullDim (R ⧸ I) + Fintype.card ι := by
    have hs : ((Finset.univ.image x : Finset R) : Set R) ⊆ Ring.jacobson R := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      intro z hz
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hz
      obtain ⟨i, rfl⟩ := hz
      exact hx i
    have h1 := ringKrullDim_le_ringKrullDim_quotient_add_card (Finset.univ.image x) hs
    have h2 : Ideal.span ((Finset.univ.image x : Finset R) : Set R) = I := by
      simp [hIdef]
    rw [h2] at h1
    refine h1.trans ?_
    gcongr
    exact_mod_cast Finset.card_image_le.trans (by simp)
  have hetop : ((e : ℕ) : WithBot ℕ∞) ≠ ⊤ := by
    show ((e : ℕ∞) : WithBot ℕ∞) ≠ ((⊤ : ℕ∞) : WithBot ℕ∞)
    exact WithBot.coe_injective.ne (ENat.natCast_ne_top e)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim (R ⧸ I) = n := by
    have h0 : ringKrullDim (R ⧸ I) ≠ ⊥ := ringKrullDim_ne_bot
    have h1 : ringKrullDim (R ⧸ I) ≠ ⊤ := ne_top_of_le_ne_top hetop hup
    induction h : ringKrullDim (R ⧸ I) with
    | bot => exact absurd h h0
    | coe z =>
      induction z with
      | top => exact absurd h h1
      | coe n => exact ⟨n, rfl⟩
  rw [hn] at hup hlow ⊢
  rw [hd] at hlow
  have hup' : n ≤ e := by exact_mod_cast hup
  have hlow' : d ≤ n + Fintype.card ι := by exact_mod_cast hlow
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, ?_⟩
  · rw [hn]; exact_mod_cast (by omega : (maximalIdeal (R ⧸ I)).spanFinrank ≤ n)
  · rw [hd]; exact_mod_cast (by omega : n + Fintype.card ι = d)

private lemma regularQuotient_derivation_mem {H : Type*} [CommRing H] (y : Ideal H)
    (D : H →+ H) (hD : ∀ a b, D (a * b) = a * D b + b * D a) {z : H} (hz : z ∈ y ^ 2) :
    D z ∈ y := by
  rw [sq] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    rw [hD]
    exact y.add_mem (y.mul_mem_right _ ha) (y.mul_mem_right _ hb)
  · intro a b ha hb
    rw [map_add]
    exact y.add_mem ha hb

theorem regularQuotient_independent_of_derivation {H : Type*} [CommRing H] (y : Ideal H)
    [y.IsPrime] {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → H) (hg : ∀ j, g j ∈ y)
    (d : ι → H →+ H) (hd : ∀ i a b, d i (a * b) = a * d i b + b * d i a)
    (hdet : (Matrix.of fun i j => d i (g j)).det ∉ y)
    (a : ι → Localization.AtPrime y)
    (ha : ∑ j, a j * algebraMap H (Localization.AtPrime y) (g j) ∈
      maximalIdeal (Localization.AtPrime y) ^ 2) :
    ∀ j, a j ∈ maximalIdeal (Localization.AtPrime y) := by
  classical
  obtain ⟨⟨s0, hs0⟩, hint⟩ := IsLocalization.exist_integer_multiples (S := Localization.AtPrime y) y.primeCompl Finset.univ a
  choose c hc using fun j => hint j (Finset.mem_univ j)

  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.mem_map_algebraMap_iff y.primeCompl] at ha
  obtain ⟨⟨⟨w, hw⟩, ⟨t, ht⟩⟩, hwt⟩ := ha
  simp only at hwt
  have key : algebraMap H (Localization.AtPrime y) (t * ∑ j, c j * g j) = algebraMap H (Localization.AtPrime y) (s0 * w) := by
    have e1 : ∑ j, algebraMap H (Localization.AtPrime y) (c j) *
        algebraMap H (Localization.AtPrime y) (g j) = algebraMap H (Localization.AtPrime y) s0 *
          ∑ j, a j * algebraMap H (Localization.AtPrime y) (g j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc j, Algebra.smul_def]
      ring
    rw [map_mul, map_mul, map_sum]
    simp only [map_mul]
    rw [e1, ← hwt]
    ring
  obtain ⟨⟨u, hu⟩, hu'⟩ := (IsLocalization.eq_iff_exists y.primeCompl (Localization.AtPrime y)).mp key
  simp only at hu'
  set c' : ι → H := fun j => u * t * c j with hc'
  have he : ∑ j, c' j * g j ∈ y ^ 2 := by
    have : ∑ j, c' j * g j = u * (s0 * w) := by
      rw [← hu', Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hc']
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hw)
  have hrow : ∀ i, ∑ j, d i (g j) * c' j ∈ y := by
    intro i
    have h1 := regularQuotient_derivation_mem y (d i) (hd i) he
    rw [map_sum] at h1
    have h2 : ∑ j, d i (c' j * g j) = ∑ j, d i (g j) * c' j + ∑ j, g j * d i (c' j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hd]
      ring
    rw [h2] at h1
    have h3 : ∑ j, g j * d i (c' j) ∈ y := Ideal.sum_mem _ fun j _ => y.mul_mem_right _ (hg j)
    simpa using y.sub_mem h1 h3
  have hv : ∀ j, c' j ∈ y := by
    have hM : ((Matrix.of fun i j => d i (g j)).map (Ideal.Quotient.mk y)).det ≠ 0 := by
      rw [show ((Matrix.of fun i j => d i (g j)).map (Ideal.Quotient.mk y)).det =
          Ideal.Quotient.mk y (Matrix.of fun i j => d i (g j)).det from
          (RingHom.map_det _ _).symm, Ne, Ideal.Quotient.eq_zero_iff_mem]
      exact hdet
    have hmv : Matrix.mulVec ((Matrix.of fun i j => d i (g j)).map (Ideal.Quotient.mk y))
        (fun j => Ideal.Quotient.mk y (c' j)) = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply]
      have h := hrow i
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum] at h
      simpa [map_mul] using h
    have := Matrix.eq_zero_of_mulVec_eq_zero hM hmv
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact congrFun this j
  intro j
  have hcj : c j ∈ y := by
    have h := hv j
    simp only [hc'] at h
    rcases (Ideal.IsPrime.mem_or_mem inferInstance h) with h | h
    · rcases (Ideal.IsPrime.mem_or_mem inferInstance h) with h | h
      · exact absurd h hu
      · exact absurd h ht
    · exact h
  have hunit : IsUnit (algebraMap H (Localization.AtPrime y) s0) := IsLocalization.map_units (Localization.AtPrime y) (⟨s0, hs0⟩ : y.primeCompl)
  have : algebraMap H (Localization.AtPrime y) s0 * a j ∈ maximalIdeal (Localization.AtPrime y) := by
    rw [← Algebra.smul_def, ← hc j, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hcj
  obtain ⟨v, hv'⟩ := hunit
  have h' : a j = (↑v⁻¹ : Localization.AtPrime y) * (algebraMap H (Localization.AtPrime y) s0 * a j) := by
    rw [← hv', ← mul_assoc, Units.inv_mul, one_mul]
  rw [h']
  exact Ideal.mul_mem_left _ _ this

end LargeCharacteristic

end
