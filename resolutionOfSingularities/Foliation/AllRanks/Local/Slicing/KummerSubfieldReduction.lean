import Foliation.AllRanks.Local.Slicing.KummerSubfieldSetup

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.CompleteModels Statement.RationalCharts Slicing Curves.LocalToGlobal

section Aux

variable {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E]

theorem mem_of_mem_localizationAt_of_subset (K : IntermediateField k E) (A : Subalgebra k E) (q : Ideal A) (hAK : (A : Set E) ⊆ K) :
    ∀ x ∈ Statement.RationalCharts.localizationAt A q, x ∈ K := by
  intro x hx
  have : Algebra.adjoin k {z : E | ∃ a b : A, b ∉ q ∧ z = (a : E) / (b : E)} ≤ K.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨a, b, -, rfl⟩; exact K.div_mem (hAK a.2) (hAK b.2))
  exact this hx

end Aux

variable (k : Type u) [Field k] [CharZero k]

theorem existsNormalizedWeakKummerData_of_abstract (h4 : GradedData.KummerRootsRenormalise.{u}) : ExistsNormalizedWeakKummerData.{u} k := by
  intro E _ _ K A q hE _ hAK hfg hic hfrac hq r m G n hW
  set O := Statement.RationalCharts.localizationAt A q with hOdef
  have hOK : ∀ x ∈ O, x ∈ K := mem_of_mem_localizationAt_of_subset K A q hAK
  haveI : IsLocalRing O := isLocalRing_localizationAt A q hq
  haveI : IsNoetherianRing O := isNoetherianRing_localizationAt A q hq hfg
  haveI : IsIntegrallyClosed O := isIntegrallyClosed_localizationAt A q hq hic
  have hAO : ∀ a : A, (a : E) ∈ O := fun a => mem_localizationAt_of_mem A hq a
  have hfracO : ∀ x ∈ K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x hx
    exact ⟨a, hAO ⟨a, ha⟩, b, hAO ⟨b, hb⟩, hb0, rfl⟩
  obtain ⟨hm, hG, hn, hM⟩ := hW
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : NeZero (m : E) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic m E)
    (ne_of_gt (Polynomial.degree_cyclotomic_pos m E hm))
  have hζ : IsPrimitiveRoot ζ m := (Polynomial.isRoot_cyclotomic_iff).1 hζr

  have hS := setup_kummerField K O hOK hfracO hm hζ G n hG hn
  obtain ⟨M, hMmax⟩ := Ideal.exists_maximal (Statement.RationalCharts.kummerNormalization K O n m)
  have hOP : ∀ z, z ∈ kummerNormalization K O n m ↔ algebraMap (kummerField K n m) E z ∈ Statement.RationalCharts.kummerNormalization K O n m := fun _ => Iff.rfl
  have hsurj : ∀ p ∈ Statement.RationalCharts.kummerNormalization K O n m, ∃ z, algebraMap (kummerField K n m) E z = p := fun p hp => ⟨⟨p, hp.2⟩, rfl⟩
  have hWk : GradedData.PartOfRegularParametersAt (kummerGenerators K n m) (kummerNormalization K O n m)
      (M.comap (equivOfEmbedding (algebraMap (kummerField K n m) E) (kummerNormalization K O n m) (Statement.RationalCharts.kummerNormalization K O n m) hOP hsurj)) :=
    (partOfRegularParametersAt_iff_isPartOfRegularSystem _ _ _ hOP hsurj M (kummerGenerators K n m)).2 (hM M hMmax)
  obtain ⟨υ, hυ, hL'⟩ := h4 k K (kummerField K n m) (baseSubalgebra K O) r m (kummerRadicands K O hOK G hG) (kummerGenerators K n m)
    (kummerRootOfUnity K n m ζ hζ.pow_eq_one) (kummerNormalization K O n m) _ hS hWk

  have hG0 : ∀ i, (υ i : E) * G i ∈ O := fun i => O.mul_mem (hυ i).1 (hG i)
  choose n0 hn0 using fun i => IsAlgClosed.exists_pow_nat_eq ((υ i : E) * G i) hm
  have hS0 := setup_kummerField K O hOK hfracO hm hζ (fun i => (υ i : E) * G i) n0 hG0 hn0
  have hGeq : kummerRadicands K O hOK (fun i => (υ i : E) * G i) hG0 = fun i => υ i * kummerRadicands K O hOK G hG i :=
    funext fun i => Subtype.ext rfl
  rw [hGeq] at hS0
  obtain ⟨n', hS', -, -, hH5⟩ := hL' (kummerField K n0 m) (kummerGenerators K n0 m) (kummerRootOfUnity K n0 m ζ hζ.pow_eq_one) (kummerNormalization K O n0 m) hS0
  set n'E : Fin r → E := fun i => (n' i : E) with hn'E

  have hKq : ∀ x, x ∈ kummerExtension K n'E m ↔ x ∈ kummerField K n0 m := by
    have h1 := (adjoin_eq_top_iff_adjoin_coe K (kummerField K n0 m) _).1 hS'.2.2.2.2.2.2.2.2.1
    have e : Subtype.val '' insert (kummerRootOfUnity K n0 m ζ hζ.pow_eq_one) (Set.range n') = insert ζ (Set.range n'E) := by
      rw [Set.image_insert_eq, ← Set.range_comp]; rfl
    rw [e, adjoin_insert_primitiveRoot_eq K hm hζ] at h1
    intro x
    show x ∈ IntermediateField.adjoin K (Set.range n'E ∪ {z : E | z ^ m = 1}) ↔ _
    rw [h1]
  have hOP' : ∀ z, z ∈ kummerNormalization K O n0 m ↔ algebraMap (kummerField K n0 m) E z ∈ Statement.RationalCharts.kummerNormalization K O n'E m := by
    intro z
    show (z : E) ∈ (integralClosure O E).restrictScalars k ∧ (z : E) ∈ kummerExtension K n0 m ↔
      (z : E) ∈ (integralClosure O E).restrictScalars k ∧ (z : E) ∈ kummerExtension K n'E m
    rw [hKq]; rfl
  have hsurj' : ∀ p ∈ Statement.RationalCharts.kummerNormalization K O n'E m, ∃ z, algebraMap (kummerField K n0 m) E z = p :=
    fun p hp => ⟨⟨p, (hKq p).1 hp.2⟩, rfl⟩

  have hnz : ∀ i, n i ≠ 0 := by
    obtain ⟨hr, nb, hnb, hb⟩ := hM M hMmax
    intro i h
    exact isPartOfRegularSystem_apply_ne_zero nb hb i (Subtype.ext (by rw [hnb i, h]; rfl))
  have hn'm : ∀ i, n'E i ^ m = (υ i : E) * G i := fun i => by
    have := congrArg Subtype.val (hS'.2.2.2.2.2.2.1 i)
    exact this
  refine ⟨fun i => n'E i / n i, n'E, fun i => (div_mul_cancel₀ _ (hnz i)).symm, fun i => ?_, ?_, ?_⟩
  ·
    have hGz : G i ≠ 0 := by rw [← hn i]; exact pow_ne_zero _ (hnz i)
    have e : (n'E i / n i) ^ m = (υ i : E) := by
      rw [div_pow, hn'm, hn i, mul_div_assoc, div_self hGz, mul_one]
    rw [e]
    refine ⟨(hυ i).1, fun h => (hυ i).2.1 (Subtype.ext h), ?_⟩
    have := (hυ i).2.2
    have e2 : (((υ i)⁻¹ : K) : E) = (υ i : E)⁻¹ := by simp
    rw [← e2]; exact this
  ·
    refine ⟨hm, fun i => by show n'E i ^ m ∈ O; rw [hn'm]; exact hG0 i, fun i => rfl, fun M' hM' => ?_⟩
    have hmax := Ideal.comap_isMaximal_of_equiv
      (equivOfEmbedding (algebraMap (kummerField K n0 m) E) (kummerNormalization K O n0 m) (Statement.RationalCharts.kummerNormalization K O n'E m) hOP' hsurj') (p := M')
    exact (partOfRegularParametersAt_iff_isPartOfRegularSystem _ _ _ hOP' hsurj' M' n').1 (hH5 _ hmax).1.2.1
  ·
    intro Osh'
    obtain ⟨M1, hM1⟩ := Ideal.exists_maximal (kummerNormalization K O n0 m)
    obtain ⟨hloc, hres, -, -⟩ := GradedData.kummerNormalisationLocal k K (kummerField K n0 m) (baseSubalgebra K O) r m _ n'
      (kummerRootOfUnity K n0 m ζ hζ.pow_eq_one) (kummerNormalization K O n0 m) M1 (hH5 M1 hM1).1
    have hadj : ∀ z : kummerField K n0 m, z ∈ IntermediateField.adjoin K (Set.range n') ↔
        (z : E) ∈ IntermediateField.adjoin K (Set.range n'E) := by
      intro z
      have h1 : (IntermediateField.adjoin K (Set.range n')).map (kummerField K n0 m).val =
          IntermediateField.adjoin K (Set.range n'E) := by
        rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
      rw [← h1, IntermediateField.mem_map]
      constructor
      · intro hz; exact ⟨z, hz, rfl⟩
      · rintro ⟨w, hw, hwz⟩
        have : w = z := Subtype.ext hwz
        rw [← this]; exact hw
    have hOP1 : ∀ z, z ∈ GradedData.normalisationInKummerField (baseSubalgebra K O) n' ↔ algebraMap (kummerField K n0 m) E z ∈ Osh' := by
      intro z
      unfold GradedData.normalisationInKummerField
      rw [mem_kummerIntegralClosure]
      show _ ↔ (z : E) ∈ (integralClosure O E).restrictScalars k ∧
        (z : E) ∈ IntermediateField.adjoin K (Set.range n'E)
      rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff, hadj, isIntegral_iff_isIntegralOverSubalgebra_baseSubalgebra K O hOK,
        ← isIntegralOverSubalgebra_coe_iff, ← mem_normalizationInExtension_iff]
      have : IsIntegral (GradedData.baseRingInExtension (baseSubalgebra K O)) z ↔ z ∈ normalizationInExtension (L := kummerField K n0 m) (baseSubalgebra K O) :=
        ⟨GradedData.mem_otv_of_isIntegral, GradedData.isIntegral_of_mem_otv⟩
      rw [this, and_comm]
    have hsurj1 : ∀ p ∈ Osh', ∃ z, algebraMap (kummerField K n0 m) E z = p := by
      intro p hp
      have hle : IntermediateField.adjoin K (Set.range n'E) ≤ kummerField K n0 m := by
        rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact (n' i).2
      exact ⟨⟨p, hle hp.2⟩, rfl⟩
    have e1 := equivOfEmbedding (algebraMap (kummerField K n0 m) E) _ Osh' hOP1 hsurj1
    haveI : IsLocalRing Osh' := IsLocalRing.of_surjective' e1.toRingHom e1.surjective
    refine ⟨inferInstance, fun z => ?_⟩
    obtain ⟨z0, hz0⟩ := hsurj1 z z.2
    have hz0O : z0 ∈ GradedData.normalisationInKummerField (baseSubalgebra K O) n' := (hOP1 z0).2 (by rw [hz0]; exact z.2)
    obtain ⟨g, hg, hgn⟩ := hres z0 hz0O
    have hgI : IsIntegral O (g : E) := by
      have : IsIntegral O (algebraMap O E ⟨g, hg⟩) := isIntegral_algebraMap
      exact this
    refine ⟨⟨(g : E), hgI, IntermediateField.algebraMap_mem _ g⟩, hg, ?_⟩
    rw [← isNonunitIn_iff_mem_maximalIdeal]
    have e3 : ((z - ⟨(g : E), hgI, IntermediateField.algebraMap_mem _ g⟩ : Osh') : E) =
        algebraMap (kummerField K n0 m) E (z0 - algebraMap K (kummerField K n0 m) g) := by
      rw [map_sub, hz0, ← IsScalarTower.algebraMap_apply]; rfl
    rw [e3]
    exact (isNonunitIn_iff_of_embedding _ _ Osh' hOP1 hsurj1 _).1 hgn

end Foliation.AllRanks.Local.Slicing
