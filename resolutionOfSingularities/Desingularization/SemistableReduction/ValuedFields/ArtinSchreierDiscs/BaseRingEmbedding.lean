import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PartialDerivativeKernel
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

theorem exists_pullback_derivation {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B]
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
noncomputable abbrev baseRing : ValuationSubring P := (NormedField.valuation (K := P)).valuationSubring

lemma mem_valuationRing (x : P) : x ∈ baseRing P ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

lemma norm_le_one_of_mem_valuationRing (x : baseRing P) : ‖(x : P)‖ ≤ 1 := (mem_valuationRing _).1 x.2

lemma isUnit_mem_valuationRing_iff (x : baseRing P) : IsUnit x ↔ ‖(x : P)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := norm_le_one_of_mem_valuationRing (u : baseRing P)
    have h2 := norm_le_one_of_mem_valuationRing (↑u⁻¹ : baseRing P)
    have h3 : ((u : baseRing P) : P) * ((↑u⁻¹ : baseRing P) : P) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    by_contra hne
    have : ‖((u : baseRing P) : P)‖ < 1 := lt_of_le_of_ne h1 hne
    have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) this h2
    linarith
  · intro h
    have hx0 : (x : P) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    have hmem : (x : P)⁻¹ ∈ baseRing P := by rw [mem_valuationRing, norm_inv, h, inv_one]
    have hxy : x * ⟨_, hmem⟩ = 1 := Subtype.ext (by
      show (x : P) * (x : P)⁻¹ = 1
      exact mul_inv_cancel₀ hx0)
    exact ⟨⟨x, ⟨_, hmem⟩, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩

variable {σ : Type}

noncomputable def inclusionMap : MvPowerSeries σ (baseRing P) →+* MvPowerSeries σ P := MvPowerSeries.map (baseRing P).subtype

lemma coeff_inclusion (G : MvPowerSeries σ (baseRing P)) (I : σ →₀ ℕ) :
    coeff I (inclusionMap G) = ((coeff I G : baseRing P) : P) := by
  simp [inclusionMap]

lemma constantCoeff_inclusion (G : MvPowerSeries σ (baseRing P)) :
    constantCoeff (inclusionMap G) = ((constantCoeff G : baseRing P) : P) := by
  simp [inclusionMap]

lemma embedding_injective : Function.Injective (inclusionMap : MvPowerSeries σ (baseRing P) →+* MvPowerSeries σ P) := by
  intro G H h
  ext I
  have := congrArg (coeff I) h
  rw [coeff_inclusion, coeff_inclusion] at this
  exact this

lemma isIntegral_embedding (G : MvPowerSeries σ (baseRing P)) : IntegralityCondition (inclusionMap G) := fun I => by
  rw [coeff_inclusion]; exact norm_le_one_of_mem_valuationRing _

noncomputable def liftToBaseRing (f : MvPowerSeries σ P) (hf : IntegralityCondition f) : MvPowerSeries σ (baseRing P) :=
  fun I => ⟨coeff I f, (mem_valuationRing _).2 (hf I)⟩

lemma embedding_lift (f : MvPowerSeries σ P) (hf : IntegralityCondition f) : inclusionMap (liftToBaseRing f hf) = f := by
  ext I; rw [coeff_inclusion]; rfl

lemma exists_embedding {f : MvPowerSeries σ P} (hf : IntegralityCondition f) : ∃ G, inclusionMap G = f := ⟨_, embedding_lift f hf⟩

lemma embedding_X (m : σ) : inclusionMap (X m : MvPowerSeries σ (baseRing P)) = X m := by simp [inclusionMap]

lemma isUnit_iff_norm_eq_one (G : MvPowerSeries σ (baseRing P)) : IsUnit G ↔ ‖constantCoeff (inclusionMap G)‖ = 1 := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_mem_valuationRing_iff, constantCoeff_inclusion]

lemma embedding_subst [Finite σ] (w : σ → MvPowerSeries σ (baseRing P)) (hw : ∀ m, constantCoeff (w m) = 0)
    (G : MvPowerSeries σ (baseRing P)) : inclusionMap (subst w G) = subst (fun m => inclusionMap (w m)) (inclusionMap G) := by
  unfold inclusionMap
  rw [map_subst (hasSubst_of_constantCoeff_zero hw)]

instance instCharPBaseRing (p : ℕ) [CharP P p] : CharP (baseRing P) p :=
  (baseRing P).subtype.charP Subtype.val_injective p
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives
