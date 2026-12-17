import Desingularization.LogResolution.IsometricExtensions.OrthonormalFamily
open scoped NNReal TensorProduct
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

namespace Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm

section
variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

noncomputable def contract (φ : V →ₗ[K] K) : V ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap ∘ₗ TensorProduct.map φ LinearMap.id

theorem contract_tmul (φ : V →ₗ[K] K) (x : V) (w : W) : contract φ (x ⊗ₜ[K] w) = φ x • w := by
  simp [contract]

theorem exists_eq_sum_tmul (z : V ⊗[K] W) :
    ∃ (m : ℕ) (y : Fin m → V) (n : Fin m → W), z = ∑ t, y t ⊗ₜ[K] n t := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul a b => exact ⟨1, fun _ => a, fun _ => b, by simp⟩
  | add x y hx hy =>
    obtain ⟨m, y1, n1, rfl⟩ := hx
    obtain ⟨m', y2, n2, rfl⟩ := hy
    exact ⟨m + m', Fin.append y1 y2, Fin.append n1 n2, by
      rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩

theorem sum_sum_smul_tmul_eq_sum_tmul_sum_smul {ι : Type*} [Fintype ι] {m : ℕ} (U : ι → V) (A : Fin m → ι → K) (n : Fin m → W) :
    ∑ t, (∑ j, A t j • U j) ⊗ₜ[K] n t = ∑ j, U j ⊗ₜ[K] (∑ t, A t j • n t) := by
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul]
  exact Finset.sum_comm

end

theorem exists_linearMap_apply_eq_ite {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {v : ι → V} (hv : LinearIndependent K v) (r : ι) :
    ∃ φ : V →ₗ[K] K, ∀ q, φ (v q) = if q = r then 1 else 0 := by
  let bas := Module.Basis.span hv
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (bas.coord r)
  refine ⟨g, fun q => ?_⟩
  have h1 : v q = ((bas q : Submodule.span K (Set.range v)) : V) := by rw [Module.Basis.span_apply]
  have h2 : g ((bas q : Submodule.span K (Set.range v)) : V) = bas.coord r (bas q) := by
    rw [← hg]; rfl
  rw [h1, h2, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

section
variable {P E N : Type*} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [NormedField N] [IsUltrametricDist N] [Algebra P E] [Algebra P N]

theorem isOrthonormal_right_of_sumElim {a b : ℕ} {u : Fin a → E} {w : Fin b → E} (h : IsOrthonormal (P := P) (Sum.elim u w)) :
    IsOrthonormal (P := P) w := by
  refine ⟨fun i => h.1 (Sum.inr i), fun c i => ?_⟩
  have := h.2 (Sum.elim 0 c) (Sum.inr i)
  simpa [Fintype.sum_sum_type] using this

theorem norm_coord_le_of_mem_span {ι : Type*} [Fintype ι] {U : ι → E}
    (hU : ∀ (c : ι → P) i, ‖c i‖ ≤ ‖∑ j, c j • U j‖) {φ : E →ₗ[P] P} {r : ι}
    [DecidableEq ι] (hφ : ∀ q, φ (U q) = if q = r then 1 else 0) {y : E}
    (hy : y ∈ Submodule.span P (Set.range U)) : ‖φ y‖ ≤ ‖y‖ := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun P).1 hy
  have : φ (∑ j, c j • U j) = c r := by simp [map_sum, map_smul, hφ]
  rw [this]; exact hU c r

variable (P) in
noncomputable def projectiveTensorNorm (z : E ⊗[P] N) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∃ (m : ℕ) (y : Fin m → E) (n : Fin m → N),
    z = ∑ t, y t ⊗ₜ[P] n t ∧ ∀ t, ‖y t‖ * ‖n t‖ ≤ C}

theorem projectiveTensorNorm_bound_set_nonempty (z : E ⊗[P] N) : {C : ℝ | 0 ≤ C ∧ ∃ (m : ℕ) (y : Fin m → E)
    (n : Fin m → N), z = ∑ t, y t ⊗ₜ[P] n t ∧ ∀ t, ‖y t‖ * ‖n t‖ ≤ C}.Nonempty := by
  obtain ⟨m, y, n, h⟩ := exists_eq_sum_tmul z
  refine ⟨∑ t, ‖y t‖ * ‖n t‖, Finset.sum_nonneg fun t _ => by positivity, m, y, n, h,
    fun t => ?_⟩
  exact Finset.single_le_sum (f := fun t => ‖y t‖ * ‖n t‖) (fun t _ => by positivity)
    (Finset.mem_univ t)

theorem projectiveTensorNorm_le_of_eq_sum_tmul {z : E ⊗[P] N} {m : ℕ} {y : Fin m → E} {n : Fin m → N}
    (h : z = ∑ t, y t ⊗ₜ[P] n t) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t, ‖y t‖ * ‖n t‖ ≤ C) :
    projectiveTensorNorm P z ≤ C :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hC, m, y, n, h, hb⟩

theorem projectiveTensorNorm_nonneg (z : E ⊗[P] N) : 0 ≤ projectiveTensorNorm P z :=
  le_csInf (projectiveTensorNorm_bound_set_nonempty z) fun _ hx => hx.1

variable (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖) (hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖)
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
include hE hN hsph hon

theorem norm_coeff_le_of_sum_tmul_eq {a : ℕ} (v : Fin a → E) (hv : IsOrthonormal (P := P) v) (mm : Fin a → N) {m : ℕ}
    (y : Fin m → E) (n : Fin m → N) (h : ∑ r, v r ⊗ₜ[P] mm r = ∑ t, y t ⊗ₜ[P] n t) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ t, ‖y t‖ * ‖n t‖ ≤ C) (r : Fin a) : ‖mm r‖ ≤ C := by
  classical
  obtain ⟨b, w, hw, hy, -⟩ := exists_isOrthonormal_extension_span hE hsph hon v hv m y
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_eq_ite hw.linearIndependent (Sum.inl r)
  have h1 := congrArg (contract (W := N) φ) h
  simp only [map_sum, contract_tmul] at h1
  have hv' : ∀ r', φ (v r') = if r' = r then 1 else 0 := fun r' => by
    have := hφ (Sum.inl r'); simpa using this
  have hl : ∑ r', φ (v r') • mm r' = mm r := by simp [hv']
  rw [hl] at h1
  rw [h1]
  refine norm_sum_le_of_forall_norm_le _ _ hC fun t _ => ?_
  rw [norm_smul_eq_mul_norm hN]
  have hφt : ‖φ (y t)‖ ≤ ‖y t‖ := norm_coord_le_of_mem_span hw.2 hφ (hy t)
  calc ‖φ (y t)‖ * ‖n t‖ ≤ ‖y t‖ * ‖n t‖ := mul_le_mul_of_nonneg_right hφt (norm_nonneg _)
    _ ≤ C := hb t

theorem norm_coeff_le_projectiveTensorNorm {a : ℕ} (v : Fin a → E) (hv : IsOrthonormal (P := P) v) (mm : Fin a → N) {z : E ⊗[P] N}
    (h : z = ∑ r, v r ⊗ₜ[P] mm r) (r : Fin a) : ‖mm r‖ ≤ projectiveTensorNorm P z :=
  le_csInf (projectiveTensorNorm_bound_set_nonempty z) fun _ ⟨hC, _, y, n, h', hb⟩ =>
    norm_coeff_le_of_sum_tmul_eq hE hN hsph hon v hv mm y n (h.symm.trans h') hC hb r

theorem exists_isOrthonormal_eq_sum_tmul (z : E ⊗[P] N) : ∃ (d : ℕ) (v : Fin d → E) (mm : Fin d → N),
    IsOrthonormal (P := P) v ∧ z = ∑ r, v r ⊗ₜ[P] mm r := by
  obtain ⟨m, y, n, rfl⟩ := exists_eq_sum_tmul z
  have h0 : IsOrthonormal (P := P) (Fin.elim0 : Fin 0 → E) := ⟨fun i => i.elim0, fun c i => i.elim0⟩
  obtain ⟨b, w, hw, hy, -⟩ := exists_isOrthonormal_extension_span hE hsph hon Fin.elim0 h0 m y
  choose A hA using fun t => (Submodule.mem_span_range_iff_exists_fun P).1 (hy t)
  refine ⟨b, w, fun q => ∑ t, A t (Sum.inr q) • n t, isOrthonormal_right_of_sumElim hw, ?_⟩
  calc ∑ t, y t ⊗ₜ[P] n t = ∑ t, (∑ j, A t j • Sum.elim Fin.elim0 w j) ⊗ₜ[P] n t := by
        simp only [hA]
    _ = _ := by rw [sum_sum_smul_tmul_eq_sum_tmul_sum_smul, Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add]; rfl

end
end Desingularization.LogResolution.FiberSystems.ProjectiveTensorNorm
