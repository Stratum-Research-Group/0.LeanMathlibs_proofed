import Foliation.Compat.Algebra.NormalizedTaylorMonomial
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.Algebra.LogOrder
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
private theorem laurentMonomial_ne_zero' {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a ≠ 0 := by
  unfold LogCharts.laurentMonomial
  exact Units.ne_zero _

private theorem hasCoeffsIn_sub_C_constantCoeff {S : Subalgebra k K} {σ : Type} {F : MvPowerSeries σ K}
    (hF : ∀ d, d ≠ 0 → coeff d F ∈ (S : Set K)) :
    HasCoeffsIn (S : Set K) (F - MvPowerSeries.C (constantCoeff F)) := by
  classical
  intro d
  by_cases hd : d = 0
  · subst hd
    simp only [map_sub, coeff_zero_eq_constantCoeff_apply, constantCoeff_C, sub_self]
    exact S.zero_mem
  · rw [map_sub, coeff_C, if_neg hd, sub_zero]
    exact hF d hd

private theorem constantCoeff_sub_C_constantCoeff {σ : Type} (F : MvPowerSeries σ K) :
    constantCoeff (F - MvPowerSeries.C (constantCoeff F)) = 0 := by
  simp

private theorem substAlgHom_C' {ι σ : Type} {h : ι → MvPowerSeries σ K} (hh : HasSubst h) (x : K) :
    substAlgHom (R := K) hh (MvPowerSeries.C x) = MvPowerSeries.C x := by
  rw [substAlgHom_apply]
  exact subst_C x

theorem hasCoeffsIn_normalizedTaylorMonomial_of_spanIn {R : Subalgebra k K} {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) {r : ℕ} (e : Fin r → Kˣ)
    (a : Fin r → ℤ) (h : HasCoeffsIn (spanIn R {LogCharts.laurentMonomial e a}) (τ (LogCharts.laurentMonomial e a))) : HasCoeffsIn (R : Set K) (normalizedTaylorMonomial τ e a) := by
  intro d
  have hm := laurentMonomial_ne_zero' e a
  have hd := h d
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton] at hd
  obtain ⟨s, hs⟩ := hd
  simp only [normalizedTaylorMonomial, coeff_C_mul]
  rw [← hs, Subalgebra.smul_def, smul_eq_mul, mul_comm (s : K), inv_mul_cancel_left₀ hm]
  exact s.2

theorem hasCoeffsIn_spanIn_of_normalizedTaylorMonomial {R : Subalgebra k K} {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) {r : ℕ} (e : Fin r → Kˣ)
    (a : Fin r → ℤ) (h : HasCoeffsIn (R : Set K) (normalizedTaylorMonomial τ e a)) : HasCoeffsIn (spanIn R {LogCharts.laurentMonomial e a}) (τ (LogCharts.laurentMonomial e a)) := by
  intro d
  have hm := laurentMonomial_ne_zero' e a
  have hd := h d
  simp only [normalizedTaylorMonomial, coeff_C_mul] at hd
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  refine ⟨⟨_, hd⟩, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul]
  show (LogCharts.laurentMonomial e a)⁻¹ * coeff d (τ (LogCharts.laurentMonomial e a)) * LogCharts.laurentMonomial e a = coeff d (τ (LogCharts.laurentMonomial e a))
  rw [mul_comm, ← _root_.mul_assoc, mul_inv_cancel₀ hm, _root_.one_mul]

theorem integralTaylorExponents_logCoord_eq_top (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {π : IdealSheaf k K} {R S : Subalgebra k K} (C : LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation C 1 τ) : integralTaylorExponents hSA τ h0 S C.e = ⊤ := by
  apply integralTaylorExponents_eq_top
  intro i
  show HasCoeffsIn (S : Set K) (normalizedTaylorMonomial τ C.e (Pi.single i 1))
  simp only [normalizedTaylorMonomial]
  rw [laurentMonomial_single, hT.1 i, ← _root_.mul_assoc, ← map_mul, inv_mul_cancel₀ (Units.ne_zero _)]
  simp only [map_one, _root_.one_mul]
  exact hasCoeffsIn_add hasCoeffsIn_one (hasCoeffsIn_X _)

theorem exists_subst_eq_of_integralTaylorExponents_eq_top (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {π : IdealSheaf k K} {R S : Subalgebra k K} (hpt : IsPoint R)
    (C : LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hT : IsLogTranslation C 1 τ) {σ : Type} [Finite σ]
    (τ' : K →ₐ[k] MvPowerSeries σ K) (h0' : ∀ f, constantCoeff (τ' f) = f)
    (hsc : integralTaylorExponents hSA τ' h0' S C.e = ⊤) (hy : ∀ j, HasCoeffsIn (S : Set K) (τ' (C.y j)))
    (hW : ∀ l, HasCoeffsIn (S : Set K) (τ' (C.W l))) :
    ∃ h : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) → MvPowerSeries σ K,
      (∀ i, HasCoeffsIn (S : Set K) (h i) ∧ constantCoeff (h i) = 0) ∧ ∀ f, τ' f = subst h (τ f) := by
  classical
  obtain ⟨h, hl, hc, hw⟩ : ∃ h : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) → MvPowerSeries σ K,
      (∀ i, h (Sum.inl i) = normalizedTaylorMonomial τ' C.e (Pi.single i 1) -
        MvPowerSeries.C (constantCoeff (normalizedTaylorMonomial τ' C.e (Pi.single i 1)))) ∧
      (∀ j, h (Sum.inr (Sum.inl j)) = τ' (C.y j) - MvPowerSeries.C (constantCoeff (τ' (C.y j)))) ∧
      (∀ l, h (Sum.inr (Sum.inr l)) = τ' (C.W l) - MvPowerSeries.C (constantCoeff (τ' (C.W l)))) :=
    ⟨Sum.elim (fun i => normalizedTaylorMonomial τ' C.e (Pi.single i 1) -
        MvPowerSeries.C (constantCoeff (normalizedTaylorMonomial τ' C.e (Pi.single i 1))))
      (Sum.elim (fun j => τ' (C.y j) - MvPowerSeries.C (constantCoeff (τ' (C.y j))))
        (fun l => τ' (C.W l) - MvPowerSeries.C (constantCoeff (τ' (C.W l))))),
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hN : ∀ i, HasCoeffsIn (S : Set K) (normalizedTaylorMonomial τ' C.e (Pi.single i 1)) := by
    intro i
    have hi : Pi.single i 1 ∈ integralTaylorExponents hSA τ' h0' S C.e := by
      rw [hsc]; exact AddSubgroup.mem_top _
    exact hi
  have hh0 : ∀ i, constantCoeff (h i) = 0 := by
    intro i
    rcases i with i | j | l
    · rw [hl]; exact constantCoeff_sub_C_constantCoeff _
    · rw [hc]; exact constantCoeff_sub_C_constantCoeff _
    · rw [hw]; exact constantCoeff_sub_C_constantCoeff _
  have hhS : ∀ i, HasCoeffsIn (S : Set K) (h i) := by
    intro i
    rcases i with i | j | l
    · rw [hl]; exact hasCoeffsIn_sub_C_constantCoeff (fun d _ => hN i d)
    · rw [hc]; exact hasCoeffsIn_sub_C_constantCoeff (fun d _ => hy j d)
    · rw [hw]; exact hasCoeffsIn_sub_C_constantCoeff (fun d _ => hW l d)
  have hh : HasSubst h := hasSubst_of_constantCoeff_zero hh0
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K →ₐ[k] MvPowerSeries σ K, ∀ f, ψ f = subst h (τ f) :=
    ⟨((substAlgHom (R := K) hh).restrictScalars k).comp τ, fun f => by simp⟩
  have h0ψ : ∀ f, constantCoeff (ψ f) = f := by
    intro f
    have hsplit : τ f = MvPowerSeries.C f + (τ f - MvPowerSeries.C f) := by ring
    have hz : constantCoeff (τ f - MvPowerSeries.C f) = 0 := by
      rw [map_sub, h0, constantCoeff_C, sub_self]
    rw [hψ, hsplit, ← substAlgHom_apply hh, map_add, substAlgHom_C', map_add, constantCoeff_C,
      substAlgHom_apply, constantCoeff_subst_eq_zero hh hh0 hz, add_zero]
  have he : ∀ i, ψ (C.e i) = τ' (C.e i) := by
    intro i
    have hc1 : constantCoeff (normalizedTaylorMonomial τ' C.e (Pi.single i 1)) = 1 := constantCoeff_normalizedTaylorMonomial τ' h0' C.e _
    have hu : (C.e i : K) ≠ 0 := Units.ne_zero _
    rw [hψ, hT.1 i, ← substAlgHom_apply hh]
    simp only [map_mul, map_add, map_one, substAlgHom_C', substAlgHom_X, hl, hc1, _root_.one_mul]
    have h1 : (1 : MvPowerSeries σ K) + (normalizedTaylorMonomial τ' C.e (Pi.single i 1) - 1) = normalizedTaylorMonomial τ' C.e (Pi.single i 1) := by
      ring
    rw [h1]
    simp only [normalizedTaylorMonomial]
    rw [laurentMonomial_single, ← _root_.mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, _root_.one_mul]
  have hyy : ∀ j, ψ (C.y j) = τ' (C.y j) := by
    intro j
    rw [hψ, hT.2.1 j, ← substAlgHom_apply hh]
    simp only [map_add, map_one, substAlgHom_C', substAlgHom_X, hc, h0', _root_.one_mul]
    ring
  have hWW : ∀ l, ψ (C.W l) = τ' (C.W l) := by
    intro l
    rw [hψ, hT.2.2 l, ← substAlgHom_apply hh]
    simp only [map_add, map_one, substAlgHom_C', substAlgHom_X, hw, h0', _root_.one_mul]
    ring
  have hEq : ψ = τ' := (hTP K π R hpt C).2 ψ τ' h0ψ h0' he hyy hWW
  refine ⟨h, fun i => ⟨hhS i, hh0 i⟩, fun f => ?_⟩
  rw [← hψ f, hEq]
end Foliation.Compat.Algebra.LogOrder
