import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CenteredPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueDvrSeminorm

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnit_iff_isUnitIn (O : Subalgebra k K) (y : O.toSubring) : IsUnit y ↔ IsUnitIn O (y : K) := by
  constructor
  · intro hu
    obtain ⟨z, hz⟩ := hu.exists_right_inv
    have e : (y : K) * (z : K) = 1 := congrArg Subtype.val hz
    have y0 : (y : K) ≠ 0 := fun h => by rw [h, zero_mul] at e; exact zero_ne_one e
    refine ⟨y.2, y0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right e]; exact z.2
  · rintro ⟨-, h2, h3⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, h3⟩, Subtype.ext (mul_inv_cancel₀ h2)⟩

noncomputable def toResidueField {O R : Subalgebra k K} [IsLocalRing O.toSubring] (hRO : R ≤ O) :
    R.toSubring →+* ResidueField O.toSubring :=
  (residue O.toSubring).comp (Subring.inclusion (show R.toSubring ≤ O.toSubring from hRO))

theorem toResidueField_apply {O R : Subalgebra k K} [IsLocalRing O.toSubring] (hRO : R ≤ O) (x : R.toSubring) :
    toResidueField hRO x = residue O.toSubring ⟨x, hRO x.2⟩ := rfl

theorem toResidueField_eq_zero_iff {O R : Subalgebra k K} [IsLocalRing O.toSubring] (hRO : R ≤ O) (x : R.toSubring) :
    toResidueField hRO x = 0 ↔ ¬ IsUnitIn O (x : K) := by
  rw [toResidueField_apply, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnitIn]

theorem isFractionFieldOf_range_toResidueField {O R : Subalgebra k K} [IsLocalRing O.toSubring] (hRO : R ≤ O)
    (hfrac : ∀ x ∈ O, ∃ a ∈ R, ∃ b ∈ R, IsUnitIn O b ∧ x = a / b) : ValuativeCriterion.IsFractionFieldOf (toResidueField hRO).range := by
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, ha, b, hb, hbu, e⟩ := hfrac x x.2
  refine ⟨toResidueField hRO ⟨a, ha⟩, ⟨_, rfl⟩, toResidueField hRO ⟨b, hb⟩, ⟨_, rfl⟩, ?_, ?_⟩
  · rw [Ne, toResidueField_eq_zero_iff, not_not]; exact hbu
  · have ex : (⟨b, hRO hb⟩ : O.toSubring) * x = ⟨a, hRO ha⟩ := by
      apply Subtype.ext
      show b * (x : K) = a
      rw [e]; field_simp [hbu.2.1]
    rw [toResidueField_apply, toResidueField_apply]
    show residue O.toSubring _ * residue O.toSubring x = _
    rw [← map_mul, ex]

theorem exists_discreteValuationRing_valuation_lt_one {O R : Subalgebra k K} [IsLocalRing O.toSubring] (hRO : R ≤ O)
    [IsLocalRing R.toSubring] [IsNoetherianRing R.toSubring] (hfr : ValuativeCriterion.IsFractionFieldOf (toResidueField hRO).range)
    (x₀ : R.toSubring) (hx₀ : x₀ ∈ maximalIdeal R.toSubring) (h0 : toResidueField hRO x₀ ≠ 0) :
    ∃ V : ValuationSubring (ResidueField O.toSubring), IsDiscreteValuationRing V ∧
      (toResidueField hRO).range ≤ V.toSubring ∧ ∀ x ∈ maximalIdeal R.toSubring, V.valuation (toResidueField hRO x) < 1 := by
  classical
  set φ := toResidueField hRO with hφ
  have : IsNoetherianRing φ.range :=
    isNoetherianRing_of_surjective _ _ φ.rangeRestrict φ.rangeRestrict_surjective
  have : IsLocalRing φ.range := IsLocalRing.of_surjective' φ.rangeRestrict φ.rangeRestrict_surjective
  have hloc : IsLocalHom φ.rangeRestrict := IsLocalHom.of_surjective _ φ.rangeRestrict_surjective
  obtain ⟨V₀, h1, hl⟩ := (LocalSubring.mk φ.range).exists_le_valuationSubring
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (maximalIdeal R.toSubring)
  have hmapV : ∀ x ∈ maximalIdeal R.toSubring, V₀.valuation (φ x) < 1 := by
    intro x hx
    have hx' : φ.rangeRestrict x ∈ maximalIdeal φ.range := fun hu => hx (hloc.map_nonunit _ hu)
    exact (V₀.valuation_lt_one_iff (Subring.inclusion h1 (φ.rangeRestrict x))).1 fun hu => hx' (hl.1 _ hu)
  have ht₀ : ∃ t ∈ T, φ t ≠ 0 := by
    by_contra hn
    push Not at hn
    have : maximalIdeal R.toSubring ≤ RingHom.ker φ := by
      rw [← hT, Submodule.span_le]
      intro t ht
      exact hn t ht
    exact h0 (this hx₀)
  obtain ⟨t₀, ht₀T, ht₀0⟩ := ht₀
  obtain ⟨V, hV, hRV, hTV⟩ := ValuativeCriterion.exists_dvr_valuation_lt_one_of_finset φ.range hfr V₀ h1 (T.image fun t => φ t)
    (fun t ht => by
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 ht
      exact hmapV t' (hT ▸ Submodule.subset_span ht'))
    (φ t₀) (Finset.mem_image_of_mem _ ht₀T) ht₀0
  refine ⟨V, hV, hRV, fun x hx => ?_⟩
  let ψ : R.toSubring →+* V := (Subring.inclusion hRV).comp φ.rangeRestrict
  have hle : maximalIdeal R.toSubring ≤ (maximalIdeal V).comap ψ := by
    rw [← hT, Submodule.span_le]
    intro t ht
    exact (V.valuation_lt_one_iff (ψ t)).2 (hTV _ (Finset.mem_image_of_mem _ ht))
  exact (V.valuation_lt_one_iff (ψ x)).1 (hle hx)

noncomputable def localSeminormOfResidueDvr (O : Subalgebra k K) [IsLocalRing O.toSubring] (V : ValuationSubring (ResidueField O.toSubring))
    [IsDiscreteValuationRing V] (hk : ∀ c : k, residue O.toSubring ⟨algebraMap k K c, O.algebraMap_mem c⟩ ∈ V) :
    LocalSeminorm k K := by
  classical
  exact {
  R := O
  v := fun x => if hx : x ∈ O then ValuativeCriterion.realValuation V (residue O.toSubring ⟨x, hx⟩) else 0
  junk := fun x hx => dif_neg hx
  nonneg := fun x => by
    split_ifs
    · exact ValuativeCriterion.realValuation_nonneg _
    · exact le_rfl
  one := by
    rw [dif_pos O.one_mem]
    have : (⟨1, O.one_mem⟩ : O.toSubring) = 1 := rfl
    rw [this, map_one, ValuativeCriterion.realValuation_one]
  mul := fun x hx y hy => by
    rw [dif_pos (mul_mem hx hy), dif_pos hx, dif_pos hy]
    have : (⟨x * y, mul_mem hx hy⟩ : O.toSubring) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, map_mul, ValuativeCriterion.realValuation_mul]
  add := fun x hx y hy => by
    rw [dif_pos (add_mem hx hy), dif_pos hx, dif_pos hy]
    have : (⟨x + y, add_mem hx hy⟩ : O.toSubring) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, map_add]
    exact ValuativeCriterion.realValuation_add_le_max _ _
  triv := fun c => by
    rw [dif_pos (O.algebraMap_mem c)]
    exact (ValuativeCriterion.realValuation_le_one_iff _).2 ⟨⟨_, hk c⟩, rfl⟩
  supp := fun x hx => by
    rw [dif_pos hx, ValuativeCriterion.realValuation_eq_zero_iff, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnitIn] }

theorem localSeminormOfResidueDvr_point (O : Subalgebra k K) [IsLocalRing O.toSubring] (V : ValuationSubring (ResidueField O.toSubring))
    [IsDiscreteValuationRing V] (hk) : (localSeminormOfResidueDvr O V hk).R = O := rfl

theorem localSeminormOfResidueDvr_apply (O : Subalgebra k K) [IsLocalRing O.toSubring] (V : ValuationSubring (ResidueField O.toSubring))
    [IsDiscreteValuationRing V] (hk) {x : K} (hx : x ∈ O) :
    (localSeminormOfResidueDvr O V hk).v x = ValuativeCriterion.realValuation V (residue O.toSubring ⟨x, hx⟩) := by
  classical
  show (if hx : x ∈ O then _ else _) = _
  rw [dif_pos hx]

theorem exists_localSeminorm_isCentredAt_pos [IsNoetherianRing k] [FaithfulSMul k K] {O R : Subalgebra k K} [IsLocalRing O.toSubring]
    (hRO : R ≤ O) (hR : IsChartPoint R) (hfrac : ∀ x ∈ O, ∃ a ∈ R, ∃ b ∈ R, IsUnitIn O b ∧ x = a / b)
    {s : K} (hsR : s ∈ R) (hsn : ¬ IsUnitIn R s) (hsO : IsUnitIn O s) :
    ∃ w : LocalSeminorm k K, w.R = O ∧ w.IsCentredAt R ∧ 0 < w.v s := by
  obtain ⟨hRl, hRn, -, -⟩ := ValuativeCriterion.isLocalRing_isNoetherianRing_of_isChartPoint hR
  have hx₀ : (⟨s, hsR⟩ : R.toSubring) ∈ maximalIdeal R.toSubring := ValuativeCriterion.mem_maximalIdeal_of_not_isUnitIn hRl hsR hsn
  have h0 : toResidueField hRO ⟨s, hsR⟩ ≠ 0 := by rw [Ne, toResidueField_eq_zero_iff, not_not]; exact hsO
  obtain ⟨V, hV, hRV, hlt⟩ := exists_discreteValuationRing_valuation_lt_one hRO (isFractionFieldOf_range_toResidueField hRO hfrac) _ hx₀ h0
  have hk : ∀ c : k, residue O.toSubring ⟨algebraMap k K c, O.algebraMap_mem c⟩ ∈ V := fun c =>
    hRV ⟨⟨algebraMap k K c, R.algebraMap_mem c⟩, rfl⟩
  have hle : ∀ f (hf : f ∈ R), ValuativeCriterion.realValuation V (toResidueField hRO ⟨f, hf⟩) ≤ 1 := fun f hf =>
    (ValuativeCriterion.realValuation_le_one_iff _).2 ⟨⟨_, hRV ⟨_, rfl⟩⟩, rfl⟩
  refine ⟨localSeminormOfResidueDvr O V hk, rfl, ⟨hRO, fun f hf => ?_⟩, ?_⟩
  · have hvf : (localSeminormOfResidueDvr O V hk).v f = ValuativeCriterion.realValuation V (toResidueField hRO ⟨f, hf⟩) := localSeminormOfResidueDvr_apply O V hk (hRO hf)
    refine ⟨hvf ▸ hle f hf, fun hlt1 hu => ?_, fun hu => ?_⟩
    · have hinv : f⁻¹ ∈ R := hu.2.2
      have e := (localSeminormOfResidueDvr O V hk).mul f (hRO hf) f⁻¹ (hRO hinv)
      rw [mul_inv_cancel₀ hu.2.1, (localSeminormOfResidueDvr O V hk).one] at e
      have h2 : (localSeminormOfResidueDvr O V hk).v f⁻¹ ≤ 1 := by
        have hvi : (localSeminormOfResidueDvr O V hk).v f⁻¹ = ValuativeCriterion.realValuation V (toResidueField hRO ⟨f⁻¹, hinv⟩) := localSeminormOfResidueDvr_apply O V hk (hRO hinv)
        exact hvi ▸ hle _ hinv
      nlinarith [(localSeminormOfResidueDvr O V hk).nonneg f, (localSeminormOfResidueDvr O V hk).nonneg f⁻¹]
    · rw [hvf]
      by_cases hz : toResidueField hRO ⟨f, hf⟩ = 0
      · rw [hz, (ValuativeCriterion.realValuation_eq_zero_iff _).2 rfl]; norm_num
      · have hv1 := hlt ⟨f, hf⟩ (ValuativeCriterion.mem_maximalIdeal_of_not_isUnitIn hRl hf hu)
        have hni := ValuativeCriterion.inv_not_mem_of_valuation_lt_one hz hv1
        have e : ValuativeCriterion.realValuation V (toResidueField hRO ⟨f, hf⟩) * ValuativeCriterion.realValuation V (toResidueField hRO ⟨f, hf⟩)⁻¹ = 1 := by
          rw [← ValuativeCriterion.realValuation_mul, mul_inv_cancel₀ hz, ValuativeCriterion.realValuation_one]
        have hgt : 1 < ValuativeCriterion.realValuation V (toResidueField hRO ⟨f, hf⟩)⁻¹ := lt_of_not_ge fun h => hni (by
          obtain ⟨a, ha⟩ := (ValuativeCriterion.realValuation_le_one_iff _).1 h
          exact ha ▸ a.2)
        nlinarith [ValuativeCriterion.realValuation_nonneg (A := V) (toResidueField hRO ⟨f, hf⟩)]
  · have hvs : (localSeminormOfResidueDvr O V hk).v s = ValuativeCriterion.realValuation V (toResidueField hRO ⟨s, hsR⟩) := localSeminormOfResidueDvr_apply O V hk (hRO hsR)
    rw [hvs]
    have : ValuativeCriterion.realValuation V (toResidueField hRO ⟨s, hsR⟩) ≠ 0 := fun e => h0 ((ValuativeCriterion.realValuation_eq_zero_iff _).1 e)
    exact lt_of_le_of_ne (ValuativeCriterion.realValuation_nonneg _) (Ne.symm this)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueDvrSeminorm
