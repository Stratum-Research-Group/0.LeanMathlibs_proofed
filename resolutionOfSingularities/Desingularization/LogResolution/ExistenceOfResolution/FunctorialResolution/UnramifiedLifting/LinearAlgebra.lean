import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.LinearAlgebra
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.exists_surjective_linearMap_of_finrank_le {K : Type*} [Field K] {N W : Type*} [AddCommGroup N] [Module K N]
    [AddCommGroup W] [Module K W] [FiniteDimensional K N] [FiniteDimensional K W]
    (h : Module.finrank K W ≤ Module.finrank K N) : ∃ κ : N →ₗ[K] W, Function.Surjective κ := by
  let bW := Module.finBasis K W
  let bN := Module.finBasis K N
  refine ⟨bN.constr K (fun j => if hj : (j : ℕ) < Module.finrank K W then bW ⟨j, hj⟩ else 0), ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← bW.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine ⟨bN (Fin.castLE h i), ?_⟩
  rw [Module.Basis.constr_basis]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.exists_correction_span_eq_top {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {σ : Type*} [Fintype σ] (hdim : Module.finrank K V ≤ Fintype.card σ)
    (u : σ → V) (D : Submodule K V) (hUD : Submodule.span K (Set.range u) ⊔ D = ⊤) :
    ∃ w : σ → V, (∀ i, w i ∈ D) ∧ Submodule.span K (Set.range (u + w)) = ⊤ := by
  classical
  let T : (σ → K) →ₗ[K] V := Fintype.linearCombination K u
  have hTr : LinearMap.range T = Submodule.span K (Set.range u) :=
    Fintype.range_linearCombination K u
  obtain ⟨N', hNN'⟩ := Submodule.exists_isCompl (LinearMap.ker T)
  let qN := Submodule.linearProjOfIsCompl (LinearMap.ker T) N' hNN'
  have hqN : ∀ x : LinearMap.ker T, qN x = x := Submodule.linearProjOfIsCompl_apply_left hNN'
  let ρ : D →ₗ[K] V ⧸ LinearMap.range T := (LinearMap.range T).mkQ.comp D.subtype
  have hρ : Function.Surjective ρ := by
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype, eq_top_iff]
    intro x _
    obtain ⟨v, rfl⟩ := (LinearMap.range T).mkQ_surjective x
    obtain ⟨a, ha, d, hd, rfl⟩ := Submodule.mem_sup.mp
      (show v ∈ Submodule.span K (Set.range u) ⊔ D by rw [hUD]; trivial)
    rw [← hTr] at ha
    refine ⟨d, hd, ?_⟩
    simp [(Submodule.Quotient.mk_eq_zero _).mpr ha]
  obtain ⟨s, hs⟩ := ρ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hρ)
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range T)
  simp only [Module.finrank_fintype_fun_eq_card] at hrk
  obtain ⟨κ, hκ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.exists_surjective_linearMap_of_finrank_le (K := K) (N := LinearMap.ker T)
    (W := V ⧸ LinearMap.range T) (by omega)
  let θ : (σ → K) →ₗ[K] V := D.subtype ∘ₗ s ∘ₗ κ ∘ₗ qN
  refine ⟨fun i => θ (Pi.single i 1), fun i => by simp [θ], ?_⟩
  have hsum : ∀ c : σ → K, T c + θ c = ∑ i, c i • (u + fun i => θ (Pi.single i 1)) i := by
    intro c
    have hc : c = ∑ i, c i • Pi.single i 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hc]
    simp [T, Fintype.linearCombination_apply, map_sum, map_smul, smul_add, Finset.sum_add_distrib,
      Pi.single_apply]
  rw [eq_top_iff]
  intro v _
  obtain ⟨n, hn⟩ := hκ ((LinearMap.range T).mkQ v)
  have hmem : v - θ n ∈ LinearMap.range T := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have : (LinearMap.range T).mkQ (θ n) = κ n := by
      have := congrArg (fun f => f (κ n)) hs
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      simpa [θ, hqN, ρ] using this
    simp only [Submodule.mkQ_apply] at this hn
    rw [this, hn, sub_self]
  obtain ⟨c0, hc0⟩ := hmem
  let c1 : σ → K := c0 - (qN c0 : σ → K)
  have hTc1 : T c1 = T c0 := by
    have : T (qN c0 : σ → K) = 0 := (qN c0).2
    simp [c1, this]
  have hqc1 : qN c1 = 0 := by
    simp [c1, hqN]
  have hc : T (c1 + n) + θ (c1 + n) = v := by
    have : θ (c1 + (n : σ → K)) = θ n := by
      simp only [θ, LinearMap.comp_apply, map_add, hqc1, hqN, map_zero, zero_add]
    rw [this, map_add, hTc1, (show T (n : σ → K) = 0 from n.2), add_zero, hc0, sub_add_cancel]
  rw [← hc, hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.LinearAlgebra
