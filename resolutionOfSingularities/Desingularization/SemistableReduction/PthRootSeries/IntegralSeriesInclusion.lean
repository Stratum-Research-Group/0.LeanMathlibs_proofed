import Desingularization.SemistableReduction.PthRootSeries.KilledByHasseDerivs
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

theorem exists_derivation_of_injective_of_leibniz {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (Φ : A →ₐ[R] B) (hΦ : Function.Injective Φ) (v : B →ₗ[R] B)
    (hv : ∀ a, v (Φ a) ∈ Set.range Φ) (hleib : ∀ a b, v (Φ a * Φ b) = Φ a * v (Φ b) + Φ b * v (Φ a)) :
    ∃ d : Derivation R A A, ∀ a, Φ (d a) = v (Φ a) := by
  choose g hg using hv
  let D : A →ₗ[R] A :=
    { toFun := g
      map_add' := fun a b => hΦ (by rw [map_add, hg, hg, hg, map_add, map_add])
      map_smul' := fun r a => hΦ (by rw [hg, map_smul, map_smul, map_smul, hg]; rfl) }
  refine ⟨Derivation.mk' D (fun a b => hΦ ?_), fun a => hg a⟩
  show Φ (g (a * b)) = Φ (a • g b + b • g a)
  rw [hg, map_mul, hleib, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hg, hg]

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

variable (P) in
noncomputable abbrev integers : ValuationSubring P := (NormedField.valuation (K := P)).valuationSubring

lemma mem_integers_iff_norm_le_one (x : P) : x ∈ integers P ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

lemma norm_coe_integers_le_one (x : integers P) : ‖(x : P)‖ ≤ 1 := (mem_integers_iff_norm_le_one _).1 x.2

lemma isUnit_integers_iff_norm_eq_one (x : integers P) : IsUnit x ↔ ‖(x : P)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := norm_coe_integers_le_one (u : integers P)
    have h2 := norm_coe_integers_le_one (↑u⁻¹ : integers P)
    have h3 : ((u : integers P) : P) * ((↑u⁻¹ : integers P) : P) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    by_contra hne
    have : ‖((u : integers P) : P)‖ < 1 := lt_of_le_of_ne h1 hne
    have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) this h2
    linarith
  · intro h
    have hx0 : (x : P) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    have hmem : (x : P)⁻¹ ∈ integers P := by rw [mem_integers_iff_norm_le_one, norm_inv, h, inv_one]
    have hxy : x * ⟨_, hmem⟩ = 1 := Subtype.ext (by
      show (x : P) * (x : P)⁻¹ = 1
      exact mul_inv_cancel₀ hx0)
    exact ⟨⟨x, ⟨_, hmem⟩, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩

variable {σ : Type}

noncomputable def integralSeriesInclusion : MvPowerSeries σ (integers P) →+* MvPowerSeries σ P := MvPowerSeries.map (integers P).subtype

lemma coeff_integralSeriesInclusion (G : MvPowerSeries σ (integers P)) (I : σ →₀ ℕ) :
    coeff I (integralSeriesInclusion G) = ((coeff I G : integers P) : P) := by
  simp [integralSeriesInclusion]

lemma constantCoeff_integralSeriesInclusion (G : MvPowerSeries σ (integers P)) :
    constantCoeff (integralSeriesInclusion G) = ((constantCoeff G : integers P) : P) := by
  simp [integralSeriesInclusion]

lemma integralSeriesInclusion_injective : Function.Injective (integralSeriesInclusion : MvPowerSeries σ (integers P) →+* MvPowerSeries σ P) := by
  intro G H h
  ext I
  have := congrArg (coeff I) h
  rw [coeff_integralSeriesInclusion, coeff_integralSeriesInclusion] at this
  exact this

lemma coeffsNormLeOne_integralSeriesInclusion (G : MvPowerSeries σ (integers P)) : CoeffsNormLeOne (integralSeriesInclusion G) := fun I => by
  rw [coeff_integralSeriesInclusion]; exact norm_coe_integers_le_one _

noncomputable def liftToIntegers (f : MvPowerSeries σ P) (hf : CoeffsNormLeOne f) : MvPowerSeries σ (integers P) :=
  fun I => ⟨coeff I f, (mem_integers_iff_norm_le_one _).2 (hf I)⟩

lemma integralSeriesInclusion_liftToIntegers (f : MvPowerSeries σ P) (hf : CoeffsNormLeOne f) : integralSeriesInclusion (liftToIntegers f hf) = f := by
  ext I; rw [coeff_integralSeriesInclusion]; rfl

lemma exists_integralSeriesInclusion_eq_of_coeffsNormLeOne {f : MvPowerSeries σ P} (hf : CoeffsNormLeOne f) : ∃ G, integralSeriesInclusion G = f := ⟨_, integralSeriesInclusion_liftToIntegers f hf⟩

lemma integralSeriesInclusion_X (m : σ) : integralSeriesInclusion (X m : MvPowerSeries σ (integers P)) = X m := by simp [integralSeriesInclusion]

lemma isUnit_iff_norm_constantCoeff_eq_one (G : MvPowerSeries σ (integers P)) : IsUnit G ↔ ‖constantCoeff (integralSeriesInclusion G)‖ = 1 := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_integers_iff_norm_eq_one, constantCoeff_integralSeriesInclusion]

lemma integralSeriesInclusion_subst [Finite σ] (w : σ → MvPowerSeries σ (integers P)) (hw : ∀ m, constantCoeff (w m) = 0)
    (G : MvPowerSeries σ (integers P)) : integralSeriesInclusion (subst w G) = subst (fun m => integralSeriesInclusion (w m)) (integralSeriesInclusion G) := by
  unfold integralSeriesInclusion
  rw [map_subst (hasSubst_of_constantCoeff_zero hw)]

instance instCharPIntegers (p : ℕ) [CharP P p] : CharP (integers P) p :=
  (integers P).subtype.charP Subtype.val_injective p
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
