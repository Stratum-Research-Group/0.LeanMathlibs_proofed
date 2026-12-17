import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SeriesCoefficients
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace LawPowerSeriesCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {m : ℕ} (b : Fin m → Ω)

theorem le_adjoinParams : L ≤ adjoinParams L b := le_sup_left

theorem mem_adjoinParams (i : Fin m) : b i ∈ adjoinParams L b :=
  (le_sup_right : adjoin k (Set.range b) ≤ L ⊔ adjoin k (Set.range b)) (subset_adjoin k _ ⟨i, rfl⟩)

def adjoinedElem (i : Fin m) : adjoinParams L b := ⟨b i, mem_adjoinParams b i⟩

noncomputable def baseInclusion : L →+* adjoinParams L b := (IntermediateField.inclusion (le_adjoinParams (L := L) b)).toRingHom

@[simp] theorem coe_baseInclusion (f : L) : ((baseInclusion b f : adjoinParams L b) : Ω) = f := rfl
@[simp] theorem coe_adjoinedElem (i : Fin m) : ((adjoinedElem (L := L) b i : adjoinParams L b) : Ω) = b i := rfl

noncomputable def evalAtAdjoined : MvPolynomial (Fin m) L →+* adjoinParams L b := MvPolynomial.eval₂Hom (baseInclusion b) (adjoinedElem b)

theorem coe_evalAtAdjoined (p : MvPolynomial (Fin m) L) :
    ((evalAtAdjoined b p : adjoinParams L b) : Ω) = MvPolynomial.eval₂ (L.val : L →+* Ω) b p := by
  change (adjoinParams L b).val.toRingHom (MvPolynomial.eval₂ (baseInclusion b) (adjoinedElem b) p) = _
  rw [MvPolynomial.hom_eval₂]; rfl

variable {b} {r : Fin m → ℝ≥0}

theorem evalAtAdjoined_injective (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) :
    Function.Injective (evalAtAdjoined (L := L) b) := by
  rw [RingHom.injective_iff_map_eq_zero]
  intro p hp
  have h0 : MvPolynomial.eval₂ (L.val : L →+* Ω) b p = 0 := by rw [← coe_evalAtAdjoined, hp]; rfl
  ext d
  have h := hG.2 p d
  rw [h0, map_zero] at h
  have hpos : 0 < ∏ i, r i ^ d i := Finset.prod_pos fun i _ => pow_pos (hr i) _
  have : normValuation Ω (L.val (p.coeff d)) = 0 := by
    by_contra hne
    exact absurd h (not_le.2 (mul_pos (pos_iff_ne_zero.2 hne) hpos))
  simpa using this

theorem exists_eq_evalAtAdjoined_div (x : adjoinParams L b) : ∃ p q : MvPolynomial (Fin m) L, evalAtAdjoined b q ≠ 0 ∧ x = evalAtAdjoined b p / evalAtAdjoined b q := by
  let F : IntermediateField k Ω :=
    { carrier := {x | ∃ p q : MvPolynomial (Fin m) L, (evalAtAdjoined b q : Ω) ≠ 0 ∧ x = (evalAtAdjoined b p : Ω) / evalAtAdjoined b q}
      mul_mem' := by
        rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
        exact ⟨p * p', q * q', by simpa using mul_ne_zero hq hq', by simp [div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
        exact ⟨p * q' + q * p', q * q', by simpa using mul_ne_zero hq hq', by
          simp only [RingHom.map_add, map_mul, IntermediateField.coe_add, IntermediateField.coe_mul]
          rw [div_add_div _ _ hq hq']⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C (algebraMap k L c), 1, by simp, by
          simp [evalAtAdjoined]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : (evalAtAdjoined b p : Ω) = 0
        · exact ⟨0, 1, by simp, by simp [hp]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hL : L ≤ F := fun f hf => ⟨MvPolynomial.C ⟨f, hf⟩, 1, by simp, by simp [evalAtAdjoined]⟩
  have hb : Set.range b ⊆ (F : Set Ω) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, by simp, by simp [evalAtAdjoined]⟩
  have hE : adjoinParams L b ≤ F := sup_le hL (adjoin_le_iff.2 hb)
  obtain ⟨p, q, hq, hx⟩ := hE x.2
  refine ⟨p, q, fun h => hq (by rw [h]; rfl), Subtype.ext ?_⟩
  rw [hx]; rfl

section
variable (b) (τ : L →ₐ[k] PowerSeries L)

noncomputable def mvPolynomialToPowerSeries : MvPolynomial (Fin m) L →+* PowerSeries (adjoinParams L b) :=
  MvPolynomial.eval₂Hom ((PowerSeries.map (baseInclusion b)).comp τ.toRingHom) (fun i => PowerSeries.C (adjoinedElem b i))

theorem mvPolynomialToPowerSeries_C (f : L) : mvPolynomialToPowerSeries b τ (MvPolynomial.C f) = PowerSeries.map (baseInclusion b) (τ f) := by
  simp [mvPolynomialToPowerSeries]

theorem mvPolynomialToPowerSeries_X (i : Fin m) : mvPolynomialToPowerSeries b τ (MvPolynomial.X i) = PowerSeries.C (adjoinedElem b i) := by
  simp [mvPolynomialToPowerSeries]

theorem constantCoeff_mvPolynomialToPowerSeries (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (p : MvPolynomial (Fin m) L) :
    PowerSeries.constantCoeff (mvPolynomialToPowerSeries b τ p) = evalAtAdjoined b p := by
  have : (PowerSeries.constantCoeff).comp (mvPolynomialToPowerSeries b τ) = evalAtAdjoined b := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, mvPolynomialToPowerSeries_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]
      simp [evalAtAdjoined]
    · intro i; rw [RingHom.comp_apply, mvPolynomialToPowerSeries_X]; simp [evalAtAdjoined]
  exact RingHom.congr_fun this p

noncomputable abbrev mvPolynomialAlgebra : Algebra (MvPolynomial (Fin m) L) (adjoinParams L b) := (evalAtAdjoined b).toAlgebra

variable {b}

theorem isFractionRing_adjoinParams (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) :
    @IsFractionRing (MvPolynomial (Fin m) L) _ (adjoinParams L b) _ (mvPolynomialAlgebra b) := by
  letI := mvPolynomialAlgebra (L := L) b
  haveI : FaithfulSMul (MvPolynomial (Fin m) L) (adjoinParams L b) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (evalAtAdjoined_injective hr hG)
  exact IsFractionRing.of_field (R := MvPolynomial (Fin m) L) (K := adjoinParams L b) fun z => let ⟨p, q, _, h⟩ := exists_eq_evalAtAdjoined_div z; ⟨p, q, h⟩

theorem ringHom_ext_adjoinParams {P : Type*} [CommRing P] {j j' : adjoinParams L b →+* P}
    (hf : ∀ f : L, j (baseInclusion b f) = j' (baseInclusion b f)) (hb : ∀ i, j (adjoinedElem b i) = j' (adjoinedElem b i)) : j = j' := by
  have hev : ∀ p, j (evalAtAdjoined b p) = j' (evalAtAdjoined b p) := by
    have : j.comp (evalAtAdjoined b) = j'.comp (evalAtAdjoined b) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simpa [evalAtAdjoined] using hf a
      · intro i; simpa [evalAtAdjoined] using hb i
    exact fun p => RingHom.congr_fun this p
  ext x
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_evalAtAdjoined_div x
  have hu' : IsUnit (j' (evalAtAdjoined b q)) := (isUnit_iff_ne_zero.2 hq).map j'
  rw [div_eq_mul_inv, map_mul, map_mul, hev p]
  congr 1
  have h1 : j (evalAtAdjoined b q) * j (evalAtAdjoined b q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  have h2 : j' (evalAtAdjoined b q) * j' (evalAtAdjoined b q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  rw [hev q] at h1
  exact (hu'.mul_left_cancel (h1.trans h2.symm))

theorem isUnit_mvPolynomialToPowerSeries (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (y : nonZeroDivisors (MvPolynomial (Fin m) L)) : IsUnit (mvPolynomialToPowerSeries b τ y) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_mvPolynomialToPowerSeries b τ hτ0]
  refine isUnit_iff_ne_zero.2 fun h => nonZeroDivisors.coe_ne_zero y ?_
  exact evalAtAdjoined_injective hr hG (by rw [h, map_zero])

noncomputable def extendedSeriesRingHom (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) : adjoinParams L b →+* PowerSeries (adjoinParams L b) :=
  letI := mvPolynomialAlgebra (L := L) b
  haveI := isFractionRing_adjoinParams hr hG
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin m) L)) (g := mvPolynomialToPowerSeries b τ) (isUnit_mvPolynomialToPowerSeries τ hr hG hτ0)

theorem extendedSeriesRingHom_evalAtAdjoined (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (p : MvPolynomial (Fin m) L) : extendedSeriesRingHom τ hr hG hτ0 (evalAtAdjoined b p) = mvPolynomialToPowerSeries b τ p := by
  letI := mvPolynomialAlgebra (L := L) b
  haveI := isFractionRing_adjoinParams hr hG
  exact IsLocalization.lift_eq (M := nonZeroDivisors (MvPolynomial (Fin m) L)) (isUnit_mvPolynomialToPowerSeries τ hr hG hτ0) p

theorem extendedSeriesRingHom_baseInclusion (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (f : L) : extendedSeriesRingHom τ hr hG hτ0 (baseInclusion b f) = PowerSeries.map (baseInclusion b) (τ f) := by
  have : baseInclusion b f = evalAtAdjoined b (MvPolynomial.C f) := by simp [evalAtAdjoined]
  rw [this, extendedSeriesRingHom_evalAtAdjoined, mvPolynomialToPowerSeries_C]

theorem extendedSeriesRingHom_adjoinedElem (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (i : Fin m) : extendedSeriesRingHom τ hr hG hτ0 (adjoinedElem b i) = PowerSeries.C (adjoinedElem b i) := by
  have : adjoinedElem (L := L) b i = evalAtAdjoined b (MvPolynomial.X i) := by simp [evalAtAdjoined]
  rw [this, extendedSeriesRingHom_evalAtAdjoined, mvPolynomialToPowerSeries_X, ← this]

noncomputable def extendedSeriesAlgHom (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) : adjoinParams L b →ₐ[k] PowerSeries (adjoinParams L b) :=
  { extendedSeriesRingHom τ hr hG hτ0 with
    commutes' := fun c => by
      have : algebraMap k (adjoinParams L b) c = baseInclusion b (algebraMap k L c) := by ext; simp
      change extendedSeriesRingHom τ hr hG hτ0 (algebraMap k (adjoinParams L b) c) = _
      rw [this, extendedSeriesRingHom_baseInclusion, AlgHom.commutes]
      ext n; simp only [PowerSeries.coeff_map, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
      split_ifs <;> simp }

theorem extendedSeriesAlgHom_apply (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (x : adjoinParams L b) : extendedSeriesAlgHom τ hr hG hτ0 x = extendedSeriesRingHom τ hr hG hτ0 x := rfl

theorem constantCoeff_extendedSeriesAlgHom (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (x : adjoinParams L b) : PowerSeries.constantCoeff (extendedSeriesAlgHom τ hr hG hτ0 x) = x := by
  have : (PowerSeries.constantCoeff).comp (extendedSeriesRingHom τ hr hG hτ0) = RingHom.id _ := by
    apply ringHom_ext_adjoinParams
    · intro f
      rw [RingHom.comp_apply, extendedSeriesRingHom_baseInclusion, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]; rfl
    · intro i; simp [extendedSeriesRingHom_adjoinedElem]
  exact RingHom.congr_fun this x

end

end LawPowerSeriesCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
