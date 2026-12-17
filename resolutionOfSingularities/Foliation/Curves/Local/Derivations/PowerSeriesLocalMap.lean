import Foliation.Curves.Local.Derivations.ValueGroupLatticeMultiples

namespace Foliation.Curves.Local.Derivations

open Polynomial

universe u

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_aeval_le_one_and_norm_sub_constantCoeff_lt_one (κ : IntermediateField k Ω) (hκ : ∀ c ∈ κ, ‖c‖ ≤ 1)
    {σ : Type*} (z : σ → Ω) (hz : ∀ i, ‖z i‖ < 1) (P : MvPolynomial σ κ) :
    ‖MvPolynomial.aeval z P‖ ≤ 1 ∧
      ‖MvPolynomial.aeval z P - ((MvPolynomial.constantCoeff P : κ) : Ω)‖ < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.constantCoeff_C]
    refine ⟨hκ _ a.2, ?_⟩
    simp [IntermediateField.algebraMap_apply]
  | add p q hp hq =>
    refine ⟨by rw [_root_.map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.1 hq.1), ?_⟩
    have e : MvPolynomial.aeval z (p + q) - ((MvPolynomial.constantCoeff (p + q) : κ) : Ω) =
        (MvPolynomial.aeval z p - ((MvPolynomial.constantCoeff p : κ) : Ω)) +
          (MvPolynomial.aeval z q - ((MvPolynomial.constantCoeff q : κ) : Ω)) := by
      simp only [_root_.map_add, IntermediateField.coe_add]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hp.2 hq.2)
  | mul_X p n hp =>
    have h1 : ‖MvPolynomial.aeval z (p * MvPolynomial.X n)‖ < 1 := by
      rw [_root_.map_mul, MvPolynomial.aeval_X, norm_mul]
      calc ‖MvPolynomial.aeval z p‖ * ‖z n‖ ≤ 1 * ‖z n‖ :=
            mul_le_mul_of_nonneg_right hp.1 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hz n
    refine ⟨h1.le, ?_⟩
    simpa using h1

theorem powerSeries_constantCoeff_aeval_eq_constantCoeff {κ : Type*} [Field κ] {σ : Type*} (g : σ → PowerSeries κ)
    (hg : ∀ i, PowerSeries.constantCoeff (g i) = 0) (P : MvPolynomial σ κ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval g P) = MvPolynomial.constantCoeff P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hg]

theorem exists_localAlgHom_powerSeries_of_norm_lt_one (κ : IntermediateField k Ω) (hκ1 : ∀ c ∈ κ, c ≠ 0 → ‖c‖ = 1)
    {σ : Type*} (z : σ → Ω) (hz : ∀ i, ‖z i‖ < 1) (hind : AlgebraicIndependent κ z)
    (g : σ → PowerSeries κ) (hg : ∀ i, PowerSeries.constantCoeff (g i) = 0)
    (S : Subalgebra k Ω) (hS : ∀ s ∈ S, ∃ P : MvPolynomial σ κ, MvPolynomial.aeval z P = s) :
    ∃ φ : S →ₐ[k] PowerSeries κ,
      (∀ s : S, (‖(s : Ω)‖ < 1 → φ s ∈ IsLocalRing.maximalIdeal (PowerSeries κ)) ∧
        (‖(s : Ω)‖ = 1 → IsUnit (φ s))) ∧
      ∀ (s : S) (P : MvPolynomial σ κ), MvPolynomial.aeval z P = (s : Ω) →
        φ s = MvPolynomial.aeval g P := by
  have hκ : ∀ c ∈ κ, ‖c‖ ≤ 1 := fun c hc => by
    by_cases h0 : c = 0
    · simp [h0]
    · exact (hκ1 c hc h0).le
  let Φ : MvPolynomial σ κ →ₐ[k] Ω := (MvPolynomial.aeval z).restrictScalars k
  have hΦ : Function.Injective Φ := hind
  let e := AlgEquiv.ofInjective Φ hΦ
  have hSR : S ≤ Φ.range := by
    intro s hs
    obtain ⟨P, hP⟩ := hS s hs
    exact ⟨P, hP⟩
  let φ : S →ₐ[k] PowerSeries κ :=
    ((MvPolynomial.aeval g).restrictScalars k).comp
      (e.symm.toAlgHom.comp (Subalgebra.inclusion hSR))
  have hφ : ∀ (s : S) (P : MvPolynomial σ κ), MvPolynomial.aeval z P = (s : Ω) →
      φ s = MvPolynomial.aeval g P := by
    intro s P hP
    have : e.symm (Subalgebra.inclusion hSR s) = P := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      simp only [Subalgebra.coe_inclusion, e, AlgEquiv.ofInjective_apply]
      exact hP.symm
    simp only [φ, AlgHom.comp_apply, AlgHom.restrictScalars_apply]
    rw [show (e.symm.toAlgHom (Subalgebra.inclusion hSR s)) = P from this]
  refine ⟨φ, fun s => ?_, hφ⟩
  obtain ⟨P, hP⟩ := hS s s.2
  have hcc : PowerSeries.constantCoeff (φ s) = MvPolynomial.constantCoeff P := by
    rw [hφ s P hP, powerSeries_constantCoeff_aeval_eq_constantCoeff g hg]
  have hn := (norm_aeval_le_one_and_norm_sub_constantCoeff_lt_one κ hκ z hz P).2
  rw [hP] at hn
  constructor
  · intro hs
    have h0 : MvPolynomial.constantCoeff P = 0 := by
      by_contra hne
      have hc1 : ‖((MvPolynomial.constantCoeff P : κ) : Ω)‖ = 1 :=
        hκ1 _ (MvPolynomial.constantCoeff P).2 (by exact_mod_cast hne)
      have : ‖(s : Ω)‖ = 1 := by
        have e2 : (s : Ω) = ((s : Ω) - ((MvPolynomial.constantCoeff P : κ) : Ω)) +
            ((MvPolynomial.constantCoeff P : κ) : Ω) := by ring
        rw [e2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hc1]; exact hn.ne), hc1]
        exact max_eq_right hn.le
      linarith
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, hcc, h0]
    exact not_isUnit_zero
  · intro hs
    have h0 : MvPolynomial.constantCoeff P ≠ 0 := by
      intro h0
      rw [h0] at hn
      simp at hn
      linarith
    rw [PowerSeries.isUnit_iff_constantCoeff, hcc]
    exact isUnit_iff_ne_zero.2 h0

end

end Foliation.Curves.Local.Derivations
