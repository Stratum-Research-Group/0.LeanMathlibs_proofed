import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DimensionFormulaOverDVR
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace DiscreteValuationIntegers

section
open IsLocalRing
variable {O A R : Type u} [CommRing O] [CommRing A] [CommRing R] [IsLocalRing R] [Algebra O A] [Algebra A R] [Algebra O R] [IsScalarTower O A R]

theorem exists_primitive_aeval_mem_maximalIdeal_localization (ϖ : O) (_hmax : (Ideal.span {ϖ}).IsMaximal) (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime R p] (hϖ : algebraMap O A ϖ ∈ p)
    {d : ℕ} (W : Fin d → A)
    (h1 : ∀ P : MvPolynomial (Fin d) O, MvPolynomial.aeval W P ∈ p → ∀ m, P.coeff m ∈ Ideal.span {ϖ})
    (h2 : ∀ f : A, ∃ P : MvPolynomial (Option (Fin d)) O, (∃ m, P.coeff m ∉ Ideal.span {ϖ}) ∧
        MvPolynomial.aeval (fun o => Option.elim o f W) P ∈ p) (f : R) :
    ∃ P : MvPolynomial (Option (Fin d)) O, (∃ m, P.coeff m ∉ Ideal.span {ϖ}) ∧
        MvPolynomial.aeval (fun o => Option.elim o f (fun i => algebraMap A R (W i))) P ∈ maximalIdeal R := by
  classical
  let _ : Field (O ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field _
  let ρ : R →ₐ[O] ResidueField R := IsScalarTower.toAlgHom O R (ResidueField R)
  have hρ : ∀ x : R, ρ x = 0 ↔ x ∈ maximalIdeal R := fun x => residue_eq_zero_iff x
  have hA : ∀ a : A, ρ (algebraMap A R a) = 0 ↔ a ∈ p := fun a => by
    rw [hρ, IsLocalization.AtPrime.to_map_mem_maximal_iff R p]
  have hk : ∀ a ∈ Ideal.span {ϖ}, algebraMap O (ResidueField R) a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have : algebraMap O (ResidueField R) ϖ = 0 := by
      have := (hA _).2 hϖ
      rwa [← IsScalarTower.algebraMap_apply O A R, AlgHom.commutes] at this
    rw [map_mul, this, mul_zero]
  let _ : Algebra (O ⧸ Ideal.span {ϖ}) (ResidueField R) := (Ideal.Quotient.lift _ (algebraMap O (ResidueField R)) hk).toAlgebra
  have : IsScalarTower O (O ⧸ Ideal.span {ϖ}) (ResidueField R) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have key : ∀ {σ : Type} (v : σ → R) (P : MvPolynomial σ O),
      ρ (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun s => ρ (v s)) (MvPolynomial.map (algebraMap O (O ⧸ Ideal.span {ϖ})) P) := by
    intro σ v P
    rw [MvPolynomial.aeval_map_algebraMap, ← MvPolynomial.comp_aeval_apply]
  have hz : ∀ {σ : Type} (P : MvPolynomial σ O),
      MvPolynomial.map (algebraMap O (O ⧸ Ideal.span {ϖ})) P = 0 ↔ ∀ m, P.coeff m ∈ Ideal.span {ϖ} := by
    intro σ P
    rw [MvPolynomial.ext_iff]
    refine forall_congr' fun m => ?_
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hs : ∀ {σ : Type} (q : MvPolynomial σ (O ⧸ Ideal.span {ϖ})), ∃ P : MvPolynomial σ O,
      MvPolynomial.map (algebraMap O (O ⧸ Ideal.span {ϖ})) P = q := fun q =>
    MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective q
  have hup : ∀ {σ : Type} (v : σ → A) (P : MvPolynomial σ O),
      MvPolynomial.aeval (fun s => algebraMap A R (v s)) P = algebraMap A R (MvPolynomial.aeval v P) := by
    intro σ v P
    exact (MvPolynomial.comp_aeval_apply (φ := IsScalarTower.toAlgHom O A R) (f := v) P).symm ▸ rfl
  let w : Fin d → ResidueField R := fun i => ρ (algebraMap A R (W i))
  have hw : AlgebraicIndependent (O ⧸ Ideal.span {ϖ}) w := by
    rw [algebraicIndependent_iff]
    intro q hq
    obtain ⟨P, rfl⟩ := hs q
    rw [hz]
    refine h1 P ?_
    rw [← hA, ← hup, key]
    exact hq
  have hal : ∀ a : A, IsAlgebraic (Algebra.adjoin (O ⧸ Ideal.span {ϖ}) (Set.range w)) (ρ (algebraMap A R a)) := by
    intro a
    by_contra hn
    have hi := (hw.option_iff_transcendental _).2 hn
    obtain ⟨P, ⟨m, hm⟩, hP⟩ := h2 a
    rw [← hA, ← hup, key] at hP
    have e : (fun s : Option (Fin d) => ρ (algebraMap A R (Option.elim s a W))) = fun o => o.elim (ρ (algebraMap A R a)) w := by
      funext o; cases o <;> rfl
    rw [e] at hP
    exact hm ((hz P).1 ((algebraicIndependent_iff.1 hi) _ hP) m)
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl f
  have hb : ρ (algebraMap A R b) ≠ 0 := fun h => b.2 ((hA _).1 h)
  have hf : ρ (IsLocalization.mk' R a b) = ρ (algebraMap A R a) * (ρ (algebraMap A R b))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hb, ← map_mul, IsLocalization.mk'_spec]
  have hfa : IsAlgebraic (Algebra.adjoin (O ⧸ Ideal.span {ϖ}) (Set.range w)) (ρ (IsLocalization.mk' R a b)) := by
    rw [hf]; exact (hal a).mul (hal b).inv
  have hni : ¬ AlgebraicIndependent (O ⧸ Ideal.span {ϖ}) (fun o : Option (Fin d) => o.elim (ρ (IsLocalization.mk' R a b)) w) :=
    fun hi => ((hw.option_iff_transcendental _).1 hi) hfa
  rw [algebraicIndependent_iff] at hni
  obtain ⟨q, hq⟩ := not_forall.1 hni
  obtain ⟨hq1, hq0⟩ := Classical.not_imp.1 hq
  obtain ⟨P, rfl⟩ := hs q
  refine ⟨P, ?_, ?_⟩
  · by_contra hn
    exact hq0 ((hz P).2 fun m => by by_contra h'; exact hn ⟨m, h'⟩)
  · rw [← hρ, key]
    have e : (fun s : Option (Fin d) => ρ (Option.elim s (IsLocalization.mk' R a b) fun i => algebraMap A R (W i))) =
        fun o => o.elim (ρ (IsLocalization.mk' R a b)) w := by
      funext o; cases o <;> rfl
    rw [e]; exact hq1

end


section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

omit [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] in
theorem isUnit_iff_valuation_eq_one (x : vk.integer) : IsUnit x ↔ vk (x : k) = 1 :=
  (Valuation.integer.integers vk).isUnit_iff_valuation_eq_one

theorem mem_span_uniformizer_iff_valuation_lt_one (hD : IsDiscreteBase vk) (x : vk.integer) : x ∈ Ideal.span {IsDiscreteBase.uniformizer vk} ↔ vk (x : k) < 1 := by
  constructor
  · intro hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    show vk ((c : k) * Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' c.2) (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk))
  · intro hx
    obtain ⟨y, hy, e⟩ := hD.exists_eq_uniformizer_mul_of_lt_one x hx
    exact Ideal.mem_span_singleton'.2 ⟨⟨y, hy⟩, Subtype.ext (by rw [e, mul_comm]; rfl)⟩

theorem isLocalRing_integer (vk : Valuation k ℝ≥0) : IsLocalRing vk.integer := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  rw [mem_nonunits_iff, isUnit_iff_valuation_eq_one] at ha hb ⊢
  have ha' := lt_of_le_of_ne a.2 ha
  have hb' := lt_of_le_of_ne b.2 hb
  exact ne_of_lt (lt_of_le_of_lt (vk.map_add _ _) (max_lt ha' hb'))

theorem maximalIdeal_eq_span_uniformizer (hD : IsDiscreteBase vk) : @IsLocalRing.maximalIdeal vk.integer _ (isLocalRing_integer vk) = Ideal.span {IsDiscreteBase.uniformizer vk} := by
  have := isLocalRing_integer vk
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_valuation_eq_one, mem_span_uniformizer_iff_valuation_lt_one hD]
  exact ⟨fun h => lt_of_le_of_ne x.2 h, ne_of_lt⟩

theorem isDiscreteValuationRing_integer_of_isDiscreteBase (hD : IsDiscreteBase vk) : IsDiscreteValuationRing vk.integer :=
  @IsDiscreteValuationRing.mk _ _ _ hD.isPrincipalIdealRing_integer (isLocalRing_integer vk) (by
    rw [maximalIdeal_eq_span_uniformizer hD]
    intro h
    have h0 : IsDiscreteBase.uniformizer vk = 0 := Ideal.span_singleton_eq_bot.1 h
    exact Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk) (congrArg Subtype.val h0))

theorem irreducible_uniformizer (hD : IsDiscreteBase vk) : Irreducible (IsDiscreteBase.uniformizer vk) := by
  have := isDiscreteValuationRing_integer_of_isDiscreteBase hD
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  exact maximalIdeal_eq_span_uniformizer hD

theorem isMaximal_span_uniformizer (hD : IsDiscreteBase vk) : (Ideal.span {IsDiscreteBase.uniformizer vk}).IsMaximal := by
  rw [← maximalIdeal_eq_span_uniformizer hD]
  exact @IsLocalRing.maximalIdeal.isMaximal _ _ (isLocalRing_integer vk)

theorem isFractionRing_integer (vk : Valuation k ℝ≥0) : IsFractionRing vk.integer k :=
  IsFractionRing.of_field vk.integer k fun z => by
    rcases le_total (vk z) 1 with h1 | h1
    · exact ⟨⟨z, h1⟩, 1, by rw [map_one, div_one]; rfl⟩
    · have h0 : z ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact absurd h1 (by simp)
      have h2 : vk z⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
      refine ⟨1, ⟨z⁻¹, h2⟩, ?_⟩
      rw [map_one]
      show z = 1 / z⁻¹
      rw [one_div, inv_inv]

theorem isPrimitive_map_of_exists_coeff_not_mem (hD : IsDiscreteBase vk) {σ : Type} (P : MvPolynomial σ vk.integer) (h : ∃ m, P.coeff m ∉ Ideal.span {IsDiscreteBase.uniformizer vk}) :
    Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive vk (MvPolynomial.map (algebraMap vk.integer k) P) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨fun m => ?_, m, ?_⟩
  · rw [MvPolynomial.coeff_map]; exact (P.coeff m).2
  · rw [MvPolynomial.coeff_map]
    rw [mem_span_uniformizer_iff_valuation_lt_one hD] at hm
    exact le_antisymm (P.coeff m).2 (not_lt.1 hm)

theorem exists_lift_coeff_not_mem_of_isPrimitive (hD : IsDiscreteBase vk) {σ : Type} (q : MvPolynomial σ k) (h : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive vk q) :
    ∃ P : MvPolynomial σ vk.integer, MvPolynomial.map (algebraMap vk.integer k) P = q ∧ ∃ m, P.coeff m ∉ Ideal.span {IsDiscreteBase.uniformizer vk} := by
  have hr : q ∈ Set.range (MvPolynomial.map (σ := σ) (algebraMap vk.integer k)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, h.1 m⟩, rfl⟩
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨m, hm⟩ := h.2
  refine ⟨P, rfl, m, fun hmem => ?_⟩
  rw [mem_span_uniformizer_iff_valuation_lt_one hD] at hmem
  rw [MvPolynomial.coeff_map] at hm
  exact ne_of_lt hmem hm

variable {K : Type u} [Field K] [Algebra k K]

theorem aeval_map_algebraMap_eq_coe_aeval (S : Subalgebra vk.integer K) {σ : Type} (v : σ → S) (P : MvPolynomial σ vk.integer) :
    MvPolynomial.aeval (fun s => (v s : K)) (MvPolynomial.map (algebraMap vk.integer k) P) = ((MvPolynomial.aeval v P : S) : K) := by
  rw [MvPolynomial.aeval_map_algebraMap]
  exact (MvPolynomial.comp_aeval_apply (φ := S.val) (f := v) P).symm

theorem dimensionFormulaVerticalPoint_of_specialFiberDimensionFormula (h : SpecialFiberDimensionFormula.{u}) (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.DimensionFormulaVerticalPoint vk := by
  intro K _ _ R _ n hR hn hv
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  obtain ⟨c, hc0, hc⟩ := hv
  have hAR : A ≤ localizationAt A p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hϖp : algebraMap vk.integer A (IsDiscreteBase.uniformizer vk) ∈ p := by
    rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hp]
    intro hu
    refine hc.2 ⟨hc.1, fun e => hc0 ((algebraMap k K).injective (by rw [e, map_zero])), ?_⟩
    rcases le_total (vk c) 1 with h1 | h1
    · obtain ⟨m, w, hw, rfl⟩ := hD.eq_uniformizer_pow_mul c hc0 h1
      have hwi : vk w⁻¹ ≤ 1 := by rw [map_inv₀, hw, inv_one]
      rw [map_mul, map_pow, mul_inv, ← inv_pow, ← map_inv₀ (algebraMap k K) w]
      exact mul_mem (pow_mem hu.2.2 m) ((localizationAt A p).algebraMap_mem (⟨w⁻¹, hwi⟩ : vk.integer))
    · have h2 : vk c⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
      rw [← map_inv₀]
      exact (localizationAt A p).algebraMap_mem (⟨c⁻¹, h2⟩ : vk.integer)
  have := isDiscreteValuationRing_integer_of_isDiscreteBase hD
  have : Algebra.FiniteType vk.integer A := A.fg_iff_finiteType.1 hA.1
  have := isFractionRing_integer vk
  have : IsFractionRing A K := IsFractionRing.of_field A K fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hA.2.1 z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  obtain ⟨h', d, W, h1, h2, hs, hdim⟩ := h vk.integer A k K (IsDiscreteBase.uniformizer vk) (irreducible_uniformizer hD) p hϖp n hn
  let _ : Algebra A (localizationAt A p) := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  have : IsScalarTower vk.integer A (localizationAt A p) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization.AtPrime (localizationAt A p) p := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalizationAtPrime_localizationAt hp hAR
  refine ⟨h', d, fun i => (W i : K), ⟨?_, ?_⟩, hs, ?_⟩
  · intro q hq
    obtain ⟨P, rfl, m, hm⟩ := exists_lift_coeff_not_mem_of_isPrimitive hD q hq
    rw [aeval_map_algebraMap_eq_coe_aeval A W P]
    exact not_not.1 (mt (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hp _).2 fun hmem => hm (h1 P hmem m))
  · intro f hf
    obtain ⟨P, hm, hP⟩ := exists_primitive_aeval_mem_maximalIdeal_localization (IsDiscreteBase.uniformizer vk) (isMaximal_span_uniformizer hD) p hϖp W h1 h2 (⟨f, hf⟩ : localizationAt A p)
    refine ⟨MvPolynomial.map (algebraMap vk.integer k) P, isPrimitive_map_of_exists_coeff_not_mem hD P hm, ?_⟩
    have e : (fun o : Option (Fin d) => Option.elim o f fun i => (W i : K)) =
        fun o => ((Option.elim o (⟨f, hf⟩ : localizationAt A p) fun i => algebraMap A (localizationAt A p) (W i) : localizationAt A p) : K) := by
      funext o; cases o <;> rfl
    rw [e, aeval_map_algebraMap_eq_coe_aeval]
    exact ⟨Subtype.property _, fun hu => (IsLocalRing.mem_maximalIdeal _).1 hP ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isUnitIn_coe_iff_isUnit _).1 hu)⟩
  · let e : Localization.AtPrime p ≃ₐ[A] localizationAt A p := IsLocalization.algEquiv p.primeCompl _ _
    have hI : Ideal.span {x : localizationAt A p | ∃ c : k, vk c < 1 ∧ (x : K) = algebraMap k K c} =
        Ideal.map (e.toRingEquiv : Localization.AtPrime p →+* localizationAt A p)
          (Ideal.span {algebraMap A (Localization.AtPrime p) (algebraMap vk.integer A (IsDiscreteBase.uniformizer vk))}) := by
      rw [Ideal.map_span, Set.image_singleton]
      have e1 : (e.toRingEquiv : Localization.AtPrime p →+* localizationAt A p) (algebraMap A (Localization.AtPrime p) (algebraMap vk.integer A (IsDiscreteBase.uniformizer vk))) =
          algebraMap A (localizationAt A p) (algebraMap vk.integer A (IsDiscreteBase.uniformizer vk)) := e.commutes _
      rw [e1]
      refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
      · rintro x ⟨c, hc, hx⟩
        obtain ⟨y, hy, rfl⟩ := hD.exists_eq_uniformizer_mul_of_lt_one c hc
        refine Ideal.mem_span_singleton'.2 ⟨algebraMap vk.integer (localizationAt A p) ⟨y, hy⟩, Subtype.ext ?_⟩
        rw [hx, map_mul, mul_comm]
        rfl
      · rintro _ rfl
        exact Ideal.subset_span ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk), rfl⟩
    rw [← hdim]
    exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ e.toRingEquiv hI)).symm

end

end DiscreteValuationIntegers

theorem dimensionFormulaVerticalPoint_of_specialFiberDimensionFormula (h : SpecialFiberDimensionFormula.{u}) : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.DimensionFormulaVerticalPoint vk :=
  fun _ _ _ _ L => Desingularization.SemistableReduction.LevelIdeals.DiscreteValuationIntegers.dimensionFormulaVerticalPoint_of_specialFiberDimensionFormula h (isDiscreteBase_discreteSubfieldOver L)

end Desingularization.SemistableReduction.LevelIdeals
