import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom

theorem apply_eq_tsum_taylorMap_of_isTwist {κ : Type u} [Field κ] {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e)
    {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (π : κ →+* F) (σ : Fin e → F) (hπ : ∀ c, ‖π c‖ ≤ 1) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr : ∀ b, ‖σ b‖ ≤ r) (χ : κ →+* F) (hχ : IsTwist t π σ χ) (c : κ) :
    χ c = ∑' n, π (t.T c n) * monomialValue σ n := by
  have hσ : ∀ b, ‖σ b‖ < 1 := fun b => (hr b).trans_lt hr1
  obtain ⟨χ0, -, hu⟩ := twistExistsUnique t F π σ hπ hσ
  have hc : IsTwist t π σ (taylorHom t π σ hπ r hr0 hr1 hr) :=
    ⟨fun b => taylorHom_pBasis t π σ hπ r hr0 hr1 hr b, r, hr1, norm_taylorHom_sub_le t π σ hπ r hr0 hr1 hr⟩
  have e1 := hu χ hχ
  have e2 := hu _ hc
  rw [e1, ← e2, taylorHom_apply]
  rfl

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {F : Type u} [NormedField F]

theorem isAdmissible_pullback_of_residue_bound (I : Ideal A) {B : Type u} [CommRing B] (J : Ideal B)
    (T : (A →+* F) → (B →+* F)) (τ : B →+* A ⧸ I)
    (hres : ∀ (f : (A →+* F) → F) a, IsPresentedFunctionWithResidue κ I f a → ∀ π, IsAdmissible I π → ‖f π - π a‖ < 1 ∧ ‖f π‖ ≤ 1)
    [IsUltrametricDist F]
    (h1 : ∀ b a, Ideal.Quotient.mk I a = τ b → IsPresentedFunctionWithResidue κ I (fun π => T π b) a) (hJ : ∀ b ∈ J, τ b = 0) :
    ∀ π, IsAdmissible I π → IsAdmissible J (T π) := by
  intro π hπ
  refine ⟨fun b => ?_, fun b hb => ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (τ b)
    exact (hres _ a (h1 b a ha) π hπ).2
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (τ b)
    have haI : a ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ha, hJ b hb]
    have h := (hres _ a (h1 b a ha) π hπ).1
    have hpa : ‖π a‖ < 1 := hπ.2 a haI
    have hsplit : T π b = (T π b - π a) + π a := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h hpa)

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions
