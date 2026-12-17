import Foliation.AllRanks.Local.Slicing.SliceGrading
import Foliation.Compat.Regularity.IntegrallyClosedOfRegular
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

theorem div_mem_of_isIntegral {k L : Type*} [Field k] [Field L] [Algebra k L] (S : Subalgebra k L)
    [IsIntegrallyClosed S] {a b : L} (ha : a ∈ S) (hb : b ∈ S) (hb0 : b ≠ 0) (hint : IsIntegral S (a / b)) :
    a / b ∈ S := by
  let g : S →ₐ[S] L := Algebra.ofId S L
  have hg : Function.Injective g := fun x y h => Subtype.ext h
  let φ : FractionRing S →ₐ[S] L := IsFractionRing.liftAlgHom (K := FractionRing S) hg
  have hφ : φ (algebraMap S (FractionRing S) ⟨a, ha⟩ / algebraMap S (FractionRing S) ⟨b, hb⟩) = a / b := by
    rw [map_div₀, φ.commutes, φ.commutes]; rfl
  have hx : IsIntegral S (algebraMap S (FractionRing S) ⟨a, ha⟩ / algebraMap S (FractionRing S) ⟨b, hb⟩) :=
    (isIntegral_algHom_iff φ φ.toRingHom.injective).1 (by rw [hφ]; exact hint)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  rw [← hφ, ← hy, φ.commutes]
  exact y.2

section Normal

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem sliceBaseRing_le_sliceScaledNormalization : P.sliceBaseRing jH ≤ P.sliceScaledNormalization jH := fun _ hx => (mem_sliceScaledNormalization_and_sliceField_of_mem_sliceBaseRing P jH hx).1

theorem isIntegrallyClosed_sliceBaseRing {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) : IsIntegrallyClosed (P.sliceBaseRing jH) := by
  haveI : IsRegularLocalRing (P.sliceScaledNormalization jH) := isRegularLocalRing_sliceScaledNormalization P jH hP hj
  haveI : IsIntegrallyClosed (P.sliceScaledNormalization jH) := Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  rw [isIntegrallyClosed_iff (FractionRing (P.sliceBaseRing jH))]
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (P.sliceBaseRing jH) x
  let g : P.sliceBaseRing jH →ₐ[P.sliceBaseRing jH] EH := Algebra.ofId _ _
  have hg : Function.Injective g := fun x y h => Subtype.ext h
  let φ : FractionRing (P.sliceBaseRing jH) →ₐ[P.sliceBaseRing jH] EH := IsFractionRing.liftAlgHom (K := FractionRing (P.sliceBaseRing jH)) hg
  have hb0 : (b : EH) ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
  have hφ : φ (algebraMap _ (FractionRing (P.sliceBaseRing jH)) a / algebraMap _ (FractionRing (P.sliceBaseRing jH)) b) =
      (a : EH) / b := by
    rw [map_div₀, φ.commutes, φ.commutes]; rfl
  have hint : IsIntegral (P.sliceBaseRing jH) ((a : EH) / b) := by rw [← hφ]; exact hx.map φ
  have hle := sliceBaseRing_le_sliceScaledNormalization P jH
  letI : Algebra (P.sliceBaseRing jH) (P.sliceScaledNormalization jH) := (Subalgebra.inclusion hle).toAlgebra
  haveI : IsScalarTower (P.sliceBaseRing jH) (P.sliceScaledNormalization jH) EH := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint' : IsIntegral (P.sliceScaledNormalization jH) ((a : EH) / b) := hint.tower_top
  have hmem := div_mem_of_isIntegral (P.sliceScaledNormalization jH) (hle a.2) (hle b.2) hb0 hint'
  have hK : (a : EH) / b ∈ P.sliceField jH :=
    div_mem (IntermediateField.subset_adjoin k _ a.2) (IntermediateField.subset_adjoin k _ b.2)
  have hO := mem_sliceBaseRing_of_mem_sliceScaledNormalization_of_mem_sliceField P jH hP hj hmem hK
  refine ⟨⟨_, hO⟩, ?_⟩
  apply φ.toRingHom.injective
  show φ _ = φ _
  rw [hφ, φ.commutes]; rfl

end Normal

section AHsec

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem mem_chartIntersectBase_of_mem_affineRing {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {a : E} (ha : a ∈ P.affineRing) : a ∈ chartIntersectBase P.chart := hP.2.1.2.2.2.1 ha

theorem mem_sliceAffineImage_iff {x : EH} : x ∈ P.sliceAffineImage jH ↔ ∃ a : P.chart.R, (a : E) ∈ P.affineRing ∧ jH a = x := by
  unfold SliceChoices.sliceAffineImage
  rw [Subalgebra.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩

theorem sliceAffineImage_le_sliceBaseRing {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : P.sliceAffineImage jH ≤ P.sliceBaseRing jH := fun x hx => by
  obtain ⟨a, ha, rfl⟩ := (mem_sliceAffineImage_iff P jH).1 hx
  exact (mem_sliceBaseRing_iff P jH).2 ⟨a, mem_chartIntersectBase_of_mem_affineRing P hP ha, rfl⟩

theorem sliceAffineImage_le_sliceAffineRing {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : P.sliceAffineImage jH ≤ P.sliceAffineRing jH := fun x hx =>
  ⟨isIntegral_algebraMap (x := (⟨x, hx⟩ : P.sliceAffineImage jH)), IntermediateField.subset_adjoin k _ (sliceAffineImage_le_sliceBaseRing P jH hP hx)⟩

theorem sliceAffineRing_le_sliceBaseRing {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) : P.sliceAffineRing jH ≤ P.sliceBaseRing jH := by
  intro x hx
  haveI := isIntegrallyClosed_sliceBaseRing P jH hP hj
  have hI : IsIntegral (P.sliceAffineImage jH) x := hx.1
  have hxK : x ∈ P.sliceField jH := hx.2
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := mem_fractions_sliceBaseRing_of_mem_sliceField P jH hxK
  have hle := sliceAffineImage_le_sliceBaseRing P jH hP
  letI : Algebra (P.sliceAffineImage jH) (P.sliceBaseRing jH) := (Subalgebra.inclusion hle).toAlgebra
  haveI : IsScalarTower (P.sliceAffineImage jH) (P.sliceBaseRing jH) EH := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact div_mem_of_isIntegral (P.sliceBaseRing jH) ha hb hb0 (IsIntegral.tower_top hI)

theorem exists_prime_sliceBaseRing_eq_localizationAt_sliceAffineRing {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) :
    ∃ M : Ideal (P.sliceAffineRing jH), M.IsPrime ∧ (∀ a : P.sliceAffineRing jH, a ∈ M ↔ IsInMaximalIdeal (P.sliceBaseRing jH) a) ∧
      P.sliceBaseRing jH = localizationAt (P.sliceAffineRing jH) M := by
  haveI := isLocalRing_sliceBaseRing P jH hP hj
  have hle := sliceAffineRing_le_sliceBaseRing P jH hP hj
  let ι : P.sliceAffineRing jH →+* P.sliceBaseRing jH := (Subalgebra.inclusion hle).toRingHom
  have hιv : ∀ a : P.sliceAffineRing jH, ((ι a : P.sliceBaseRing jH) : EH) = a := fun _ => rfl
  refine ⟨Ideal.comap ι (maximalIdeal (P.sliceBaseRing jH)), Ideal.IsPrime.comap ι, ?_, ?_⟩
  · intro a
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    have h := isUnitIn_iff_isUnit (S := P.sliceBaseRing jH) (hle a.2)
    constructor
    · intro hnu; exact ⟨hle a.2, fun hu => hnu (h.1 hu)⟩
    · rintro ⟨-, hnu⟩ hu; exact hnu (h.2 hu)
  · apply le_antisymm
    · intro x hx
      obtain ⟨o, ho, rfl⟩ := (mem_sliceBaseRing_iff P jH).1 hx
      obtain ⟨M1, hM1, hM1iff, hO1⟩ := hP.2.1.2.2.2.2.2.2.1
      have ho' : (o : E) ∈ localizationAt P.affineRing M1 := by rw [← hO1]; exact ho
      obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff P.affineRing M1 hM1 _).1 ho'
      have haO := mem_chartIntersectBase_of_mem_affineRing P hP a.2
      have hbO := mem_chartIntersectBase_of_mem_affineRing P hP b.2
      have hbU : IsUnitIn P.chart.R b := by
        by_contra h
        exact hb ((hM1iff b).2 ⟨hbO.1, h⟩)
      have hbiO : (b : E)⁻¹ ∈ chartIntersectBase P.chart := ⟨hbU.2.2, D.K.inv_mem hbO.2⟩
      have hjb1 : P.sliceMapExtendByZero jH (b : E) * P.sliceMapExtendByZero jH (b : E)⁻¹ = 1 := by
        rw [← sliceMapExtendByZero_mul P jH hbO.1 hbiO.1, mul_inv_cancel₀ hbU.2.1, sliceMapExtendByZero_apply_of_mem_R P jH P.chart.R.one_mem]
        exact map_one jH
      have hjb0 : P.sliceMapExtendByZero jH (b : E) ≠ 0 := left_ne_zero_of_mul_eq_one hjb1
      have hjo : jH o = P.sliceMapExtendByZero jH a / P.sliceMapExtendByZero jH b := by
        rw [eq_div_iff hjb0, ← sliceMapExtendByZero_coe, ← sliceMapExtendByZero_mul P jH o.2 hbO.1, hab, div_mul_cancel₀ _ hbU.2.1]
      have haA : P.sliceMapExtendByZero jH (a : E) ∈ P.sliceAffineRing jH :=
        sliceAffineImage_le_sliceAffineRing P jH hP ((mem_sliceAffineImage_iff P jH).2 ⟨⟨a, haO.1⟩, a.2, (sliceMapExtendByZero_apply_of_mem_R P jH haO.1).symm⟩)
      have hbA : P.sliceMapExtendByZero jH (b : E) ∈ P.sliceAffineRing jH :=
        sliceAffineImage_le_sliceAffineRing P jH hP ((mem_sliceAffineImage_iff P jH).2 ⟨⟨b, hbO.1⟩, b.2, (sliceMapExtendByZero_apply_of_mem_R P jH hbO.1).symm⟩)
      have hbiOH : P.sliceMapExtendByZero jH (b : E)⁻¹ ∈ P.sliceBaseRing jH :=
        (mem_sliceBaseRing_iff P jH).2 ⟨⟨_, hbiO.1⟩, hbiO, (sliceMapExtendByZero_apply_of_mem_R P jH hbiO.1).symm⟩
      have hbM : (⟨_, hbA⟩ : P.sliceAffineRing jH) ∉ Ideal.comap ι (maximalIdeal (P.sliceBaseRing jH)) := by
        rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, not_not]
        exact isUnit_iff_exists_inv.2 ⟨⟨_, hbiOH⟩, Subtype.ext hjb1⟩
      rw [hjo]
      exact Algebra.subset_adjoin ⟨⟨_, haA⟩, ⟨_, hbA⟩, hbM, rfl⟩
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨a, b, hb, rfl⟩
      rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, not_not] at hb
      obtain ⟨v, hv⟩ := hb.exists_right_inv
      have hv' : (b : EH) * (v : EH) = 1 := congrArg Subtype.val hv
      have e : (a : EH) / b = a * v := by
        rw [div_eq_mul_inv, eq_inv_of_mul_eq_one_right hv']
      rw [e]
      exact mul_mem (hle a.2) v.2

theorem isIntegrallyClosed_sliceAffineRing {n ρ : ℕ} (hP : P.IsAdmissible n ρ) : IsIntegrallyClosed (P.sliceAffineRing jH) := by
  rw [isIntegrallyClosed_iff (FractionRing (P.sliceAffineRing jH))]
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (P.sliceAffineRing jH) x
  let g : P.sliceAffineRing jH →ₐ[P.sliceAffineRing jH] EH := Algebra.ofId _ _
  have hg : Function.Injective g := fun x y h => Subtype.ext h
  let φ : FractionRing (P.sliceAffineRing jH) →ₐ[P.sliceAffineRing jH] EH := IsFractionRing.liftAlgHom (K := FractionRing (P.sliceAffineRing jH)) hg
  have hφ : φ (algebraMap _ (FractionRing (P.sliceAffineRing jH)) a / algebraMap _ (FractionRing (P.sliceAffineRing jH)) b) =
      (a : EH) / b := by
    rw [map_div₀, φ.commutes, φ.commutes]; rfl
  have hint : IsIntegral (P.sliceAffineRing jH) ((a : EH) / b) := by rw [← hφ]; exact hx.map φ
  have hle := sliceAffineImage_le_sliceAffineRing P jH hP
  letI : Algebra (P.sliceAffineImage jH) (P.sliceAffineRing jH) := (Subalgebra.inclusion hle).toAlgebra
  haveI : IsScalarTower (P.sliceAffineImage jH) (P.sliceAffineRing jH) EH := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral (P.sliceAffineImage jH) (P.sliceAffineRing jH) := ⟨fun y =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom (P.sliceAffineImage jH) (P.sliceAffineRing jH) EH) (fun u v h => Subtype.ext h)).1 y.2.1⟩
  have h1 : IsIntegral (P.sliceAffineImage jH) ((a : EH) / b) := isIntegral_trans _ hint
  have hK : (a : EH) / b ∈ P.sliceField jH := div_mem a.2.2 b.2.2
  refine ⟨⟨_, ⟨h1, hK⟩⟩, ?_⟩
  apply φ.toRingHom.injective
  show φ _ = φ _
  rw [hφ, φ.commutes]; rfl

end AHsec

end Foliation.AllRanks.Local.Slicing
