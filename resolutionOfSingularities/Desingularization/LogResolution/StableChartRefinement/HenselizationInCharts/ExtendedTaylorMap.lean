import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ExpansionCoefficients
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {m : ℕ} (b : Fin m → Ω)

theorem le_adjoinFamily : L ≤ adjoinFamily L b := le_sup_left

theorem apply_mem_adjoinFamily (i : Fin m) : b i ∈ adjoinFamily L b :=
  (le_sup_right : adjoin k (Set.range b) ≤ L ⊔ adjoin k (Set.range b)) (subset_adjoin k _ ⟨i, rfl⟩)

def familyElem (i : Fin m) : adjoinFamily L b := ⟨b i, apply_mem_adjoinFamily b i⟩

noncomputable def inclusion : L →+* adjoinFamily L b := (IntermediateField.inclusion (le_adjoinFamily (L := L) b)).toRingHom

@[simp] theorem coe_inclusion (f : L) : ((inclusion b f : adjoinFamily L b) : Ω) = f := rfl
@[simp] theorem coe_familyElem (i : Fin m) : ((familyElem (L := L) b i : adjoinFamily L b) : Ω) = b i := rfl

noncomputable def evalFamily : MvPolynomial (Fin m) L →+* adjoinFamily L b := MvPolynomial.eval₂Hom (inclusion b) (familyElem b)

theorem coe_evalFamily (p : MvPolynomial (Fin m) L) :
    ((evalFamily b p : adjoinFamily L b) : Ω) = MvPolynomial.eval₂ (L.val : L →+* Ω) b p := by
  change (adjoinFamily L b).val.toRingHom (MvPolynomial.eval₂ (inclusion b) (familyElem b) p) = _
  rw [MvPolynomial.hom_eval₂]; rfl

variable {b} {r : Fin m → ℝ≥0}

theorem evalFamily_injective (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) :
    Function.Injective (evalFamily (L := L) b) := by
  rw [RingHom.injective_iff_map_eq_zero (evalFamily (L := L) b)]
  intro p hp
  have h0 : MvPolynomial.eval₂ (L.val : L →+* Ω) b p = 0 := by rw [← coe_evalFamily, hp]; rfl
  ext d
  have h := hG.2 p d
  rw [h0, map_zero] at h
  have hpos : 0 < ∏ i, r i ^ d i := Finset.prod_pos fun i _ => pow_pos (hr i) _
  have : normValuation Ω (L.val (p.coeff d)) = 0 := by
    by_contra hne
    exact absurd h (not_le.2 (mul_pos (pos_iff_ne_zero.2 hne) hpos))
  simpa using this

theorem exists_eq_evalFamily_div (x : adjoinFamily L b) : ∃ p q : MvPolynomial (Fin m) L, evalFamily b q ≠ 0 ∧ x = evalFamily b p / evalFamily b q := by
  let F : IntermediateField k Ω :=
    { carrier := {x | ∃ p q : MvPolynomial (Fin m) L, (evalFamily b q : Ω) ≠ 0 ∧ x = (evalFamily b p : Ω) / evalFamily b q}
      mul_mem' := by
        rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
        exact ⟨p * p', q * q', by simpa using mul_ne_zero hq hq', by simp [div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
        exact ⟨p * q' + q * p', q * q', by simpa using mul_ne_zero hq hq', by
          simp only [RingHom.map_add, map_mul, IntermediateField.coe_add, IntermediateField.coe_mul]
          rw [div_add_div _ _ hq hq']⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C (algebraMap k L c), 1, by simp, by
          simp [evalFamily]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : (evalFamily b p : Ω) = 0
        · exact ⟨0, 1, by simp, by simp [hp]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hL : L ≤ F := fun f hf => ⟨MvPolynomial.C ⟨f, hf⟩, 1, by simp, by simp [evalFamily]⟩
  have hb : Set.range b ⊆ (F : Set Ω) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, by simp, by simp [evalFamily]⟩
  have hE : adjoinFamily L b ≤ F := sup_le hL (adjoin_le_iff.2 hb)
  obtain ⟨p, q, hq, hx⟩ := hE x.2
  refine ⟨p, q, fun h => hq (by rw [h]; rfl), Subtype.ext ?_⟩
  rw [hx]; rfl

section
variable (b) (τ : L →ₐ[k] PowerSeries L)

noncomputable def taylorOnPolynomials : MvPolynomial (Fin m) L →+* PowerSeries (adjoinFamily L b) :=
  MvPolynomial.eval₂Hom ((PowerSeries.map (inclusion b)).comp τ.toRingHom) (fun i => PowerSeries.C (familyElem b i))

theorem taylorOnPolynomials_C (f : L) : taylorOnPolynomials b τ (MvPolynomial.C f) = PowerSeries.map (inclusion b) (τ f) := by
  simp [taylorOnPolynomials]

theorem taylorOnPolynomials_X (i : Fin m) : taylorOnPolynomials b τ (MvPolynomial.X i) = PowerSeries.C (familyElem b i) := by
  simp [taylorOnPolynomials]

theorem constantCoeff_taylorOnPolynomials (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (p : MvPolynomial (Fin m) L) :
    PowerSeries.constantCoeff (taylorOnPolynomials b τ p) = evalFamily b p := by
  have : (PowerSeries.constantCoeff).comp (taylorOnPolynomials b τ) = evalFamily b := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, taylorOnPolynomials_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]
      simp [evalFamily]
    · intro i; rw [RingHom.comp_apply, taylorOnPolynomials_X]; simp [evalFamily]
  exact RingHom.congr_fun this p

noncomputable abbrev mvPolynomialAlgebra : Algebra (MvPolynomial (Fin m) L) (adjoinFamily L b) := (evalFamily b).toAlgebra

variable {b}

theorem isFractionRing_adjoinFamily (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) :
    @IsFractionRing (MvPolynomial (Fin m) L) _ (adjoinFamily L b) _ (mvPolynomialAlgebra b) := by
  letI := mvPolynomialAlgebra (L := L) b
  haveI : FaithfulSMul (MvPolynomial (Fin m) L) (adjoinFamily L b) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (evalFamily_injective hr hG)
  exact IsFractionRing.of_field (R := MvPolynomial (Fin m) L) (K := adjoinFamily L b) fun z => let ⟨p, q, _, h⟩ := exists_eq_evalFamily_div z; ⟨p, q, h⟩

theorem ringHom_ext_adjoinFamily {P : Type*} [CommRing P] {j j' : adjoinFamily L b →+* P}
    (hf : ∀ f : L, j (inclusion b f) = j' (inclusion b f)) (hb : ∀ i, j (familyElem b i) = j' (familyElem b i)) : j = j' := by
  have hev : ∀ p, j (evalFamily b p) = j' (evalFamily b p) := by
    have : j.comp (evalFamily b) = j'.comp (evalFamily b) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simpa [evalFamily] using hf a
      · intro i; simpa [evalFamily] using hb i
    exact fun p => RingHom.congr_fun this p
  ext x
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_evalFamily_div x
  have hu' : IsUnit (j' (evalFamily b q)) := (isUnit_iff_ne_zero.2 hq).map j'
  rw [div_eq_mul_inv, map_mul, map_mul, hev p]
  congr 1
  have h1 : j (evalFamily b q) * j (evalFamily b q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  have h2 : j' (evalFamily b q) * j' (evalFamily b q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  rw [hev q] at h1
  exact (hu'.mul_left_cancel (h1.trans h2.symm))

theorem isUnit_taylorOnPolynomials (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (y : nonZeroDivisors (MvPolynomial (Fin m) L)) : IsUnit (taylorOnPolynomials b τ y) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_taylorOnPolynomials b τ hτ0]
  refine isUnit_iff_ne_zero.2 fun h => nonZeroDivisors.coe_ne_zero y ?_
  exact evalFamily_injective hr hG (by rw [h, map_zero])

noncomputable def extendedTaylorRingHom (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) : adjoinFamily L b →+* PowerSeries (adjoinFamily L b) :=
  letI := mvPolynomialAlgebra (L := L) b
  haveI := isFractionRing_adjoinFamily hr hG
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin m) L)) (g := taylorOnPolynomials b τ) (isUnit_taylorOnPolynomials τ hr hG hτ0)

theorem extendedTaylorRingHom_evalFamily (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (p : MvPolynomial (Fin m) L) : extendedTaylorRingHom τ hr hG hτ0 (evalFamily b p) = taylorOnPolynomials b τ p := by
  letI := mvPolynomialAlgebra (L := L) b
  haveI := isFractionRing_adjoinFamily hr hG
  exact IsLocalization.lift_eq (M := nonZeroDivisors (MvPolynomial (Fin m) L)) (isUnit_taylorOnPolynomials τ hr hG hτ0) p

theorem extendedTaylorRingHom_inclusion (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (f : L) : extendedTaylorRingHom τ hr hG hτ0 (inclusion b f) = PowerSeries.map (inclusion b) (τ f) := by
  have : inclusion b f = evalFamily b (MvPolynomial.C f) := by simp [evalFamily]
  rw [this, extendedTaylorRingHom_evalFamily, taylorOnPolynomials_C]

theorem extendedTaylorRingHom_familyElem (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (i : Fin m) : extendedTaylorRingHom τ hr hG hτ0 (familyElem b i) = PowerSeries.C (familyElem b i) := by
  have : familyElem (L := L) b i = evalFamily b (MvPolynomial.X i) := by simp [evalFamily]
  rw [this, extendedTaylorRingHom_evalFamily, taylorOnPolynomials_X, ← this]

noncomputable def extendedTaylorAlgHom (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) : adjoinFamily L b →ₐ[k] PowerSeries (adjoinFamily L b) :=
  { extendedTaylorRingHom τ hr hG hτ0 with
    commutes' := fun c => by
      have : algebraMap k (adjoinFamily L b) c = inclusion b (algebraMap k L c) := by ext; simp
      change extendedTaylorRingHom τ hr hG hτ0 (algebraMap k (adjoinFamily L b) c) = _
      rw [this, extendedTaylorRingHom_inclusion, AlgHom.commutes]
      ext n; simp only [PowerSeries.coeff_map, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
      split_ifs <;> simp }

theorem extendedTaylorAlgHom_apply (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (x : adjoinFamily L b) : extendedTaylorAlgHom τ hr hG hτ0 x = extendedTaylorRingHom τ hr hG hτ0 x := rfl

theorem constantCoeff_extendedTaylorAlgHom (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (x : adjoinFamily L b) : PowerSeries.constantCoeff (extendedTaylorAlgHom τ hr hG hτ0 x) = x := by
  have : (PowerSeries.constantCoeff).comp (extendedTaylorRingHom τ hr hG hτ0) = RingHom.id _ := by
    apply ringHom_ext_adjoinFamily
    · intro f
      rw [RingHom.comp_apply, extendedTaylorRingHom_inclusion, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]; rfl
    · intro i; simp [extendedTaylorRingHom_familyElem]
  exact RingHom.congr_fun this x

end

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
