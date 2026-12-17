import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.StableChartRefinement.FlowExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
namespace CenterSubalgebra
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {m : ℕ} (b : Fin m → Ω)

theorem le_adjoinTuple : L ≤ adjoinTuple L b := le_sup_left

theorem mem_adjoinTuple (i : Fin m) : b i ∈ adjoinTuple L b :=
  (le_sup_right : adjoin k (Set.range b) ≤ L ⊔ adjoin k (Set.range b)) (subset_adjoin k _ ⟨i, rfl⟩)

def adjoinedGenerator (i : Fin m) : adjoinTuple L b := ⟨b i, mem_adjoinTuple b i⟩

noncomputable def inclusionAdjoin : L →+* adjoinTuple L b := (IntermediateField.inclusion (le_adjoinTuple (L := L) b)).toRingHom

@[simp] theorem coe_inclusionAdjoin (f : L) : ((inclusionAdjoin b f : adjoinTuple L b) : Ω) = f := rfl
@[simp] theorem coe_adjoinedGenerator (i : Fin m) : ((adjoinedGenerator (L := L) b i : adjoinTuple L b) : Ω) = b i := rfl

noncomputable def evalAtGenerators : MvPolynomial (Fin m) L →+* adjoinTuple L b := MvPolynomial.eval₂Hom (inclusionAdjoin b) (adjoinedGenerator b)

theorem coe_evalAtGenerators (p : MvPolynomial (Fin m) L) :
    ((evalAtGenerators b p : adjoinTuple L b) : Ω) = MvPolynomial.eval₂ (L.val : L →+* Ω) b p := by
  change (adjoinTuple L b).val.toRingHom (MvPolynomial.eval₂ (inclusionAdjoin b) (adjoinedGenerator b) p) = _
  rw [MvPolynomial.hom_eval₂]; rfl

variable {b} {r : Fin m → ℝ≥0}

theorem evalAtGenerators_injective (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) :
    Function.Injective (evalAtGenerators (L := L) b) := by
  rw [RingHom.injective_iff_map_eq_zero (evalAtGenerators (L := L) b)]
  intro p hp
  have h0 : MvPolynomial.eval₂ (L.val : L →+* Ω) b p = 0 := by rw [← coe_evalAtGenerators, hp]; rfl
  ext d
  have h := hG.2 p d
  rw [h0, map_zero] at h
  have hpos : 0 < ∏ i, r i ^ d i := Finset.prod_pos fun i _ => pow_pos (hr i) _
  have : normValuation Ω (L.val (p.coeff d)) = 0 := by
    by_contra hne
    exact absurd h (not_le.2 (mul_pos (pos_iff_ne_zero.2 hne) hpos))
  simpa using this

theorem exists_eq_evalAtGenerators_div (x : adjoinTuple L b) : ∃ p q : MvPolynomial (Fin m) L, evalAtGenerators b q ≠ 0 ∧ x = evalAtGenerators b p / evalAtGenerators b q := by
  let F : IntermediateField k Ω :=
    { carrier := {x | ∃ p q : MvPolynomial (Fin m) L, (evalAtGenerators b q : Ω) ≠ 0 ∧ x = (evalAtGenerators b p : Ω) / evalAtGenerators b q}
      mul_mem' := by
        rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
        exact ⟨p * p', q * q', by simpa using mul_ne_zero hq hq', by simp [div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
        exact ⟨p * q' + q * p', q * q', by simpa using mul_ne_zero hq hq', by
          simp only [RingHom.map_add, map_mul, IntermediateField.coe_add, IntermediateField.coe_mul]
          rw [div_add_div _ _ hq hq']⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C (algebraMap k L c), 1, by simp, by
          simp [evalAtGenerators]⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : (evalAtGenerators b p : Ω) = 0
        · exact ⟨0, 1, by simp, by simp [hp]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩ }
  have hL : L ≤ F := fun f hf => ⟨MvPolynomial.C ⟨f, hf⟩, 1, by simp, by simp [evalAtGenerators]⟩
  have hb : Set.range b ⊆ (F : Set Ω) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, by simp, by simp [evalAtGenerators]⟩
  have hE : adjoinTuple L b ≤ F := sup_le hL (adjoin_le_iff.2 hb)
  obtain ⟨p, q, hq, hx⟩ := hE x.2
  refine ⟨p, q, fun h => hq (by rw [h]; rfl), Subtype.ext ?_⟩
  rw [hx]; rfl

section
variable (b) (τ : L →ₐ[k] PowerSeries L)

noncomputable def seriesMapMvPolynomial : MvPolynomial (Fin m) L →+* PowerSeries (adjoinTuple L b) :=
  MvPolynomial.eval₂Hom ((PowerSeries.map (inclusionAdjoin b)).comp τ.toRingHom) (fun i => PowerSeries.C (adjoinedGenerator b i))

theorem seriesMapMvPolynomial_C (f : L) : seriesMapMvPolynomial b τ (MvPolynomial.C f) = PowerSeries.map (inclusionAdjoin b) (τ f) := by
  simp [seriesMapMvPolynomial]

theorem seriesMapMvPolynomial_X (i : Fin m) : seriesMapMvPolynomial b τ (MvPolynomial.X i) = PowerSeries.C (adjoinedGenerator b i) := by
  simp [seriesMapMvPolynomial]

theorem constantCoeff_seriesMapMvPolynomial (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (p : MvPolynomial (Fin m) L) :
    PowerSeries.constantCoeff (seriesMapMvPolynomial b τ p) = evalAtGenerators b p := by
  have : (PowerSeries.constantCoeff).comp (seriesMapMvPolynomial b τ) = evalAtGenerators b := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, seriesMapMvPolynomial_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]
      simp [evalAtGenerators]
    · intro i; rw [RingHom.comp_apply, seriesMapMvPolynomial_X]; simp [evalAtGenerators]
  exact RingHom.congr_fun this p

noncomputable abbrev mvPolynomialAlgebra : Algebra (MvPolynomial (Fin m) L) (adjoinTuple L b) := (evalAtGenerators b).toAlgebra

variable {b}

theorem isFractionRing_adjoinTuple (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) :
    @IsFractionRing (MvPolynomial (Fin m) L) _ (adjoinTuple L b) _ (mvPolynomialAlgebra b) := by
  letI := mvPolynomialAlgebra (L := L) b
  haveI : FaithfulSMul (MvPolynomial (Fin m) L) (adjoinTuple L b) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (evalAtGenerators_injective hr hG)
  exact IsFractionRing.of_field (R := MvPolynomial (Fin m) L) (K := adjoinTuple L b) fun z => let ⟨p, q, _, h⟩ := exists_eq_evalAtGenerators_div z; ⟨p, q, h⟩

theorem ringHom_ext_adjoinTuple {P : Type*} [CommRing P] {j j' : adjoinTuple L b →+* P}
    (hf : ∀ f : L, j (inclusionAdjoin b f) = j' (inclusionAdjoin b f)) (hb : ∀ i, j (adjoinedGenerator b i) = j' (adjoinedGenerator b i)) : j = j' := by
  have hev : ∀ p, j (evalAtGenerators b p) = j' (evalAtGenerators b p) := by
    have : j.comp (evalAtGenerators b) = j'.comp (evalAtGenerators b) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simpa [evalAtGenerators] using hf a
      · intro i; simpa [evalAtGenerators] using hb i
    exact fun p => RingHom.congr_fun this p
  ext x
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_evalAtGenerators_div x
  have hu' : IsUnit (j' (evalAtGenerators b q)) := (isUnit_iff_ne_zero.2 hq).map j'
  rw [div_eq_mul_inv, map_mul, map_mul, hev p]
  congr 1
  have h1 : j (evalAtGenerators b q) * j (evalAtGenerators b q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  have h2 : j' (evalAtGenerators b q) * j' (evalAtGenerators b q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  rw [hev q] at h1
  exact (hu'.mul_left_cancel (h1.trans h2.symm))

theorem isUnit_seriesMapMvPolynomial (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (y : nonZeroDivisors (MvPolynomial (Fin m) L)) : IsUnit (seriesMapMvPolynomial b τ y) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_seriesMapMvPolynomial b τ hτ0]
  refine isUnit_iff_ne_zero.2 fun h => nonZeroDivisors.coe_ne_zero y ?_
  exact evalAtGenerators_injective hr hG (by rw [h, map_zero])

noncomputable def extendedSeriesRingHom (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) : adjoinTuple L b →+* PowerSeries (adjoinTuple L b) :=
  letI := mvPolynomialAlgebra (L := L) b
  haveI := isFractionRing_adjoinTuple hr hG
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin m) L)) (g := seriesMapMvPolynomial b τ) (isUnit_seriesMapMvPolynomial τ hr hG hτ0)

theorem extendedSeriesRingHom_evalAtGenerators (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (p : MvPolynomial (Fin m) L) : extendedSeriesRingHom τ hr hG hτ0 (evalAtGenerators b p) = seriesMapMvPolynomial b τ p := by
  letI := mvPolynomialAlgebra (L := L) b
  haveI := isFractionRing_adjoinTuple hr hG
  exact IsLocalization.lift_eq (M := nonZeroDivisors (MvPolynomial (Fin m) L)) (isUnit_seriesMapMvPolynomial τ hr hG hτ0) p

theorem extendedSeriesRingHom_inclusionAdjoin (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (f : L) : extendedSeriesRingHom τ hr hG hτ0 (inclusionAdjoin b f) = PowerSeries.map (inclusionAdjoin b) (τ f) := by
  have : inclusionAdjoin b f = evalAtGenerators b (MvPolynomial.C f) := by simp [evalAtGenerators]
  rw [this, extendedSeriesRingHom_evalAtGenerators, seriesMapMvPolynomial_C]

theorem extendedSeriesRingHom_adjoinedGenerator (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (i : Fin m) : extendedSeriesRingHom τ hr hG hτ0 (adjoinedGenerator b i) = PowerSeries.C (adjoinedGenerator b i) := by
  have : adjoinedGenerator (L := L) b i = evalAtGenerators b (MvPolynomial.X i) := by simp [evalAtGenerators]
  rw [this, extendedSeriesRingHom_evalAtGenerators, seriesMapMvPolynomial_X, ← this]

noncomputable def extendedSeriesAlgHom (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) : adjoinTuple L b →ₐ[k] PowerSeries (adjoinTuple L b) :=
  { extendedSeriesRingHom τ hr hG hτ0 with
    commutes' := fun c => by
      have : algebraMap k (adjoinTuple L b) c = inclusionAdjoin b (algebraMap k L c) := by ext; simp
      change extendedSeriesRingHom τ hr hG hτ0 (algebraMap k (adjoinTuple L b) c) = _
      rw [this, extendedSeriesRingHom_inclusionAdjoin, AlgHom.commutes]
      ext n; simp only [PowerSeries.coeff_map, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
      split_ifs <;> simp }

theorem extendedSeriesAlgHom_apply (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (x : adjoinTuple L b) : extendedSeriesAlgHom τ hr hG hτ0 x = extendedSeriesRingHom τ hr hG hτ0 x := rfl

theorem constantCoeff_extendedSeriesAlgHom (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f) (x : adjoinTuple L b) : PowerSeries.constantCoeff (extendedSeriesAlgHom τ hr hG hτ0 x) = x := by
  have : (PowerSeries.constantCoeff).comp (extendedSeriesRingHom τ hr hG hτ0) = RingHom.id _ := by
    apply ringHom_ext_adjoinTuple
    · intro f
      rw [RingHom.comp_apply, extendedSeriesRingHom_inclusionAdjoin, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ0]; rfl
    · intro i; simp [extendedSeriesRingHom_adjoinedGenerator]
  exact RingHom.congr_fun this x

end

end CenterSubalgebra
end Desingularization.LogResolution.PushedBall
