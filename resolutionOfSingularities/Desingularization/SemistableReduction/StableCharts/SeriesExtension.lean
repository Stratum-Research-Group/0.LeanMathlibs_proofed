import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.StableCharts.PowerSeriesCoeffNorms
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace LawPowerSeries
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {m : ℕ} (b : Fin m → Ω)

theorem le_adjoinTuple : L ≤ adjoinTuple L b := le_sup_left

theorem mem_adjoinTuple (i : Fin m) : b i ∈ adjoinTuple L b :=
  (le_sup_right : adjoin k (Set.range b) ≤ L ⊔ adjoin k (Set.range b)) (subset_adjoin k _ ⟨i, rfl⟩)

def adjoinedElement (i : Fin m) : adjoinTuple L b := ⟨b i, mem_adjoinTuple b i⟩

noncomputable def baseInclusion : L →+* adjoinTuple L b := (IntermediateField.inclusion (le_adjoinTuple (L := L) b)).toRingHom

@[simp] theorem coe_baseInclusion (f : L) : ((baseInclusion b f : adjoinTuple L b) : Ω) = f := rfl
@[simp] theorem coe_adjoinedElement (i : Fin m) : ((adjoinedElement (L := L) b i : adjoinTuple L b) : Ω) = b i := rfl

noncomputable def evalAdjoined : MvPolynomial (Fin m) L →+* adjoinTuple L b := MvPolynomial.eval₂Hom (baseInclusion b) (adjoinedElement b)

theorem coe_evalAdjoined (p : MvPolynomial (Fin m) L) :
    ((evalAdjoined b p : adjoinTuple L b) : Ω) = MvPolynomial.eval₂ (L.val : L →+* Ω) b p := by
  change (adjoinTuple L b).val.toRingHom (MvPolynomial.eval₂ (baseInclusion b) (adjoinedElement b) p) = _
  rw [MvPolynomial.hom_eval₂]; rfl

variable {b} {r : Fin m → ℝ≥0}

theorem evalAdjoined_injective (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) :
    Function.Injective (evalAdjoined (L := L) b) := by
  rw [RingHom.injective_iff_map_eq_zero]
  intro p hp
  have h0 : MvPolynomial.eval₂ (L.val : L →+* Ω) b p = 0 := by rw [← coe_evalAdjoined, hp]; rfl
  ext d
  have h := hG.2 p d
  rw [h0, map_zero] at h
  have hpos : 0 < ∏ i, r i ^ d i := Finset.prod_pos fun i _ => pow_pos (hr i) _
  have : normValuation Ω (L.val (p.coeff d)) = 0 := by
    by_contra hne
    exact absurd h (not_le.2 (mul_pos (pos_iff_ne_zero.2 hne) hpos))
  simpa using this

theorem exists_eq_evalAdjoined_div (x : adjoinTuple L b) : ∃ p q : MvPolynomial (Fin m) L, evalAdjoined b q ≠ 0 ∧ x = evalAdjoined b p / evalAdjoined b q := by
  let F : IntermediateField k Ω :=
    { carrier := {x | ∃ p q : MvPolynomial (Fin m) L, (evalAdjoined b q : Ω) ≠ 0 ∧ x = (evalAdjoined b p : Ω) / evalAdjoined b q}
      mul_mem' := by
        rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
        exact ⟨p * p', q * q', by simpa using mul_ne_zero hq hq', by simp [div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
        exact ⟨p * q' + q * p', q * q', by simpa using mul_ne_zero hq hq', by
          simp only [RingHom.map_add, map_mul, IntermediateField.coe_add, IntermediateField.coe_mul]
          rw [div_add_div _ _ hq hq']⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C (algebraMap k L c), 1, by simp, by
          simp [evalAdjoined]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : (evalAdjoined b p : Ω) = 0
        · exact ⟨0, 1, by simp, by simp [hp]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hL : L ≤ F := fun f hf => ⟨MvPolynomial.C ⟨f, hf⟩, 1, by simp, by simp [evalAdjoined]⟩
  have hb : Set.range b ⊆ (F : Set Ω) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, by simp, by simp [evalAdjoined]⟩
  have hE : adjoinTuple L b ≤ F := sup_le hL (adjoin_le_iff.2 hb)
  obtain ⟨p, q, hq, hx⟩ := hE x.2
  refine ⟨p, q, fun h => hq (by rw [h]; rfl), Subtype.ext ?_⟩
  rw [hx]; rfl

section
variable (b) (τ : L →ₐ[k] PowerSeries L)

noncomputable def mvPolynomialToPowerSeries : MvPolynomial (Fin m) L →+* PowerSeries (adjoinTuple L b) :=
  MvPolynomial.eval₂Hom ((PowerSeries.map (baseInclusion b)).comp τ.toRingHom) (fun i => PowerSeries.C (adjoinedElement b i))

theorem mvPolynomialToPowerSeries_C (f : L) : mvPolynomialToPowerSeries b τ (MvPolynomial.C f) = PowerSeries.map (baseInclusion b) (τ f) := by
  simp [mvPolynomialToPowerSeries]

theorem mvPolynomialToPowerSeries_X (i : Fin m) : mvPolynomialToPowerSeries b τ (MvPolynomial.X i) = PowerSeries.C (adjoinedElement b i) := by
  simp [mvPolynomialToPowerSeries]

theorem constantCoeff_mvPolynomialToPowerSeries (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (p : MvPolynomial (Fin m) L) :
    PowerSeries.constantCoeff (mvPolynomialToPowerSeries b τ p) = evalAdjoined b p := by
  have : (PowerSeries.constantCoeff).comp (mvPolynomialToPowerSeries b τ) = evalAdjoined b := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, mvPolynomialToPowerSeries_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]
      simp [evalAdjoined]
    · intro i; rw [RingHom.comp_apply, mvPolynomialToPowerSeries_X]; simp [evalAdjoined]
  exact RingHom.congr_fun this p

noncomputable abbrev mvPolynomialAlgebra : Algebra (MvPolynomial (Fin m) L) (adjoinTuple L b) := (evalAdjoined b).toAlgebra

variable {b}

theorem isFractionRing_adjoinTuple (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) :
    @IsFractionRing (MvPolynomial (Fin m) L) _ (adjoinTuple L b) _ (mvPolynomialAlgebra b) := by
  letI := mvPolynomialAlgebra (L := L) b
  haveI : FaithfulSMul (MvPolynomial (Fin m) L) (adjoinTuple L b) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (evalAdjoined_injective hr hG)
  exact IsFractionRing.of_field (R := MvPolynomial (Fin m) L) (K := adjoinTuple L b) fun z => let ⟨p, q, _, h⟩ := exists_eq_evalAdjoined_div z; ⟨p, q, h⟩

theorem adjoinTuple_ringHom_ext {P : Type*} [CommRing P] {j j' : adjoinTuple L b →+* P}
    (hf : ∀ f : L, j (baseInclusion b f) = j' (baseInclusion b f)) (hb : ∀ i, j (adjoinedElement b i) = j' (adjoinedElement b i)) : j = j' := by
  have hev : ∀ p, j (evalAdjoined b p) = j' (evalAdjoined b p) := by
    have : j.comp (evalAdjoined b) = j'.comp (evalAdjoined b) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simpa [evalAdjoined] using hf a
      · intro i; simpa [evalAdjoined] using hb i
    exact fun p => RingHom.congr_fun this p
  ext x
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_evalAdjoined_div x
  have hu' : IsUnit (j' (evalAdjoined b q)) := (isUnit_iff_ne_zero.2 hq).map j'
  rw [div_eq_mul_inv, map_mul, map_mul, hev p]
  congr 1
  have h1 : j (evalAdjoined b q) * j (evalAdjoined b q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  have h2 : j' (evalAdjoined b q) * j' (evalAdjoined b q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  rw [hev q] at h1
  exact (hu'.mul_left_cancel (h1.trans h2.symm))

theorem isUnit_mvPolynomialToPowerSeries (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (y : nonZeroDivisors (MvPolynomial (Fin m) L)) : IsUnit (mvPolynomialToPowerSeries b τ y) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_mvPolynomialToPowerSeries b τ hτ0]
  refine isUnit_iff_ne_zero.2 fun h => nonZeroDivisors.coe_ne_zero y ?_
  exact evalAdjoined_injective hr hG (by rw [h, map_zero])

noncomputable def seriesExtensionRingHom (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) : adjoinTuple L b →+* PowerSeries (adjoinTuple L b) :=
  letI := mvPolynomialAlgebra (L := L) b
  haveI := isFractionRing_adjoinTuple hr hG
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin m) L)) (g := mvPolynomialToPowerSeries b τ) (isUnit_mvPolynomialToPowerSeries τ hr hG hτ0)

theorem seriesExtensionRingHom_evalAdjoined (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (p : MvPolynomial (Fin m) L) : seriesExtensionRingHom τ hr hG hτ0 (evalAdjoined b p) = mvPolynomialToPowerSeries b τ p := by
  letI := mvPolynomialAlgebra (L := L) b
  haveI := isFractionRing_adjoinTuple hr hG
  exact IsLocalization.lift_eq (M := nonZeroDivisors (MvPolynomial (Fin m) L)) (isUnit_mvPolynomialToPowerSeries τ hr hG hτ0) p

theorem seriesExtensionRingHom_baseInclusion (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (f : L) : seriesExtensionRingHom τ hr hG hτ0 (baseInclusion b f) = PowerSeries.map (baseInclusion b) (τ f) := by
  have : baseInclusion b f = evalAdjoined b (MvPolynomial.C f) := by simp [evalAdjoined]
  rw [this, seriesExtensionRingHom_evalAdjoined, mvPolynomialToPowerSeries_C]

theorem seriesExtensionRingHom_adjoinedElement (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (i : Fin m) : seriesExtensionRingHom τ hr hG hτ0 (adjoinedElement b i) = PowerSeries.C (adjoinedElement b i) := by
  have : adjoinedElement (L := L) b i = evalAdjoined b (MvPolynomial.X i) := by simp [evalAdjoined]
  rw [this, seriesExtensionRingHom_evalAdjoined, mvPolynomialToPowerSeries_X, ← this]

noncomputable def seriesExtensionAlgHom (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) : adjoinTuple L b →ₐ[k] PowerSeries (adjoinTuple L b) :=
  { seriesExtensionRingHom τ hr hG hτ0 with
    commutes' := fun c => by
      have : algebraMap k (adjoinTuple L b) c = baseInclusion b (algebraMap k L c) := by ext; simp
      change seriesExtensionRingHom τ hr hG hτ0 (algebraMap k (adjoinTuple L b) c) = _
      rw [this, seriesExtensionRingHom_baseInclusion, AlgHom.commutes]
      ext n; simp only [PowerSeries.coeff_map, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
      split_ifs <;> simp }

theorem seriesExtensionAlgHom_apply (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (x : adjoinTuple L b) : seriesExtensionAlgHom τ hr hG hτ0 x = seriesExtensionRingHom τ hr hG hτ0 x := rfl

theorem constantCoeff_seriesExtensionAlgHom (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (x : adjoinTuple L b) : PowerSeries.constantCoeff (seriesExtensionAlgHom τ hr hG hτ0 x) = x := by
  have : (PowerSeries.constantCoeff).comp (seriesExtensionRingHom τ hr hG hτ0) = RingHom.id _ := by
    apply adjoinTuple_ringHom_ext
    · intro f
      rw [RingHom.comp_apply, seriesExtensionRingHom_baseInclusion, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]; rfl
    · intro i; simp [seriesExtensionRingHom_adjoinedElement]
  exact RingHom.congr_fun this x

end

end LawPowerSeries
end Desingularization.SemistableReduction.FormalFlows
