import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoeffDerivation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldHenselization
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DerivationMatrix
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

theorem apply_mem_of_isImageField {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} (hL : IsImageField P L) (f : K) : P f ∈ L :=
  (hL _).2 ⟨f, rfl⟩

noncomputable def equivImage (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (hL : IsImageField P L) : K ≃ₐ[k] L :=
  AlgEquiv.ofBijective (P.codRestrict L.toSubalgebra (apply_mem_of_isImageField hL)) ⟨fun a b h => by
    have h' := congrArg Subtype.val h
    exact P.toRingHom.injective h', fun z => by
    obtain ⟨f, hf⟩ := (hL z).1 z.2
    exact ⟨f, Subtype.ext hf⟩⟩

theorem coe_equivImage_apply (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (hL : IsImageField P L) (f : K) :
    ((equivImage P L hL f : L) : Ω) = P f := rfl

noncomputable def transportDerivation {L : IntermediateField k Ω} (e : K ≃ₐ[k] L) (D : Derivation k K K) : Derivation k L Ω :=
  Derivation.mk' (L.val.toLinearMap ∘ₗ e.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.symm.toLinearMap) fun a b => by
    simp [Algebra.smul_def]

theorem transportDerivation_apply {L : IntermediateField k Ω} (e : K ≃ₐ[k] L) (D : Derivation k K K) (z : L) :
    transportDerivation e D z = ((e (D (e.symm z)) : L) : Ω) := rfl

theorem card_coordinateIndex_eq_of_trdeg_eq {L : IntermediateField k Ω} (e : K ≃ₐ[k] L) {n : ℕ}
    (ht : Algebra.trdeg k K = ((Fintype.card (Fin n) : ℕ) : Cardinal)) (C : ValuationChart (normValuation Ω) L) :
    Fintype.card C.CoordinateIndex = n := by
  have h := C.dim_eq
  rw [← e.trdeg_eq, ht, Fintype.card_fin] at h
  have h2 : C.r + C.c + C.s = n := by exact_mod_cast h
  simp [ValuationChart.CoordinateIndex, Fintype.card_sum]
  omega

theorem norm_det_le_card_perm_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι Ω) {c : ℝ}
    (h : ∀ i j, ‖M i j‖ ≤ c) : ‖M.det‖ ≤ (Fintype.card (Equiv.Perm ι) : ℝ) * c ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ σ : Equiv.Perm ι, ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ c ^ Fintype.card ι := by
    intro σ
    have : ‖∏ i, M (σ i) i‖ ≤ c ^ Fintype.card ι := by
      rw [norm_prod]
      calc ∏ i, ‖M (σ i) i‖ ≤ ∏ _i : ι, c :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)
        _ = c ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs, Units.smul_def] using this
  calc ∑ σ, ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ ∑ _σ : Equiv.Perm ι, c ^ Fintype.card ι :=
        Finset.sum_le_sum fun σ _ => hb σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DerivationMatrix
