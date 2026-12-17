import Mathlib
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.OpennessOfLogRegularLocus
universe u

theorem exists_addEquiv_map_orthant_eq_orthant {r r' : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i)
    (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (hφ : Function.Surjective φ) (T : Set (Fin r))
    (hker : ∀ a, φ a = 0 ↔ ∀ i ∉ T, a i = 0) :
    ∃ f : (Fin r' → ℤ) ≃+ (Fin r' → ℤ), ∀ b, b ∈ Q.map φ ↔ ∀ i, 0 ≤ f b i := by
  classical
  let ρ : (Fin r → ℤ) →+ ({i // i ∉ T} → ℤ) :=
    { toFun := fun a i => a i.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hρ : Function.Surjective ρ := fun g =>
    ⟨fun i => if h : i ∈ T then 0 else g ⟨i, h⟩, funext fun i => by simp [ρ, i.2]⟩
  have hk : φ.ker = ρ.ker := by
    ext a
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hker]
    constructor
    · intro h; funext i; exact h i.1 i.2
    · intro h i hi; exact congrFun h ⟨i, hi⟩
  let e1 : (Fin r' → ℤ) ≃+ ({i // i ∉ T} → ℤ) :=
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq hk).trans (QuotientAddGroup.quotientKerEquivOfSurjective ρ hρ))
  have he1 : ∀ a, e1 (φ a) = ρ a := by
    intro a
    have h0 : QuotientAddGroup.quotientKerEquivOfSurjective φ hφ (QuotientAddGroup.mk a) = φ a := rfl
    simp only [e1, AddEquiv.trans_apply]
    rw [← h0, AddEquiv.symm_apply_apply]
    rfl
  have hcard : Fintype.card {i // i ∉ T} = r' := by
    have h := (e1.toIntLinearEquiv).finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h.symm
  let eT : {i // i ∉ T} ≃ Fin r' := Fintype.equivFinOfCardEq hcard
  let e2 : ({i // i ∉ T} → ℤ) ≃+ (Fin r' → ℤ) :=
    { toFun := fun x j => x (eT.symm j), invFun := fun y i => y (eT i),
      left_inv := fun x => funext fun i => by simp, right_inv := fun y => funext fun j => by simp,
      map_add' := fun _ _ => rfl }
  refine ⟨e1.trans e2, fun b => ?_⟩
  constructor
  · rintro ⟨a, ha, rfl⟩ i
    simp only [AddEquiv.trans_apply]
    show 0 ≤ e1 (φ a) (eT.symm i)
    rw [he1]; exact (hQ a).1 ha _
  · intro h
    have hg : ∀ i : {i // i ∉ T}, 0 ≤ e1 b i := by
      intro i
      have := h (eT i)
      simpa [e2] using this
    refine ⟨fun i => if hi : i ∈ T then 0 else e1 b ⟨i, hi⟩, ?_, ?_⟩
    · rw [SetLike.mem_coe, hQ]; intro i
      by_cases hi : i ∈ T
      · simp [hi]
      · simp only [hi, dite_false]; exact hg _
    · apply e1.injective
      rw [he1]; funext i; simp [ρ, i.2]

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.OpennessOfLogRegularLocus
