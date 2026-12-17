import Foliation.AllRanks.Global.Assembly.StronglyGoodEtaleAlgebra

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_dual_coeffs_of_derivations {ι : Type*} [Fintype ι] (F : Submodule K (Derivation k K K)) (A O : Subalgebra k K) (hAO : A ≤ O)
    {n : ℕ} (x : Fin n → K) (hx : Algebra.adjoin k (Set.range x) = A)
    (hO : ∀ z ∈ O, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ b⁻¹ ∈ O ∧ z = a / b)
    (e : ι → Derivation k O O) (D : ι → Derivation k K K) (hDF : ∀ l, D l ∈ F)
    (hDe : ∀ l (a : O), ((e l a : O) : K) = D l a)
    (hsp : ∀ X ∈ foliationTangentSubmodule F O, ∃ c : ι → O, X = ∑ l, c l • e l)
    (D' : Derivation k K K) (hD'F : D' ∈ F) (hD' : ∀ i, D' (x i) ∈ O) :
    ∃ c : ι → O, ∀ z : O, D' (z : K) = ∑ l, (c l : K) * D l z := by
  have hmaps := derivation_mem_of_generators_fraction A O hAO x hx hO D' hD'
  let Y := Curves.GaloisCharts.derivationRestrictSubalgebra O D' hmaps
  have hY : Y ∈ foliationTangentSubmodule F O := ⟨D', hD'F, fun a => rfl⟩
  obtain ⟨c, hc⟩ := hsp Y hY
  refine ⟨c, fun z => ?_⟩
  have h1 : D' (z : K) = ((Y z : O) : K) := rfl
  rw [h1, hc, derivation_sum_smul_apply_of_module]
  push_cast
  simp only [smul_eq_mul]
  push_cast
  simp only [hDe]

theorem foliation_span_of_generators {ι : Type*} [Fintype ι] (F : Submodule K (Derivation k K K)) (A O : Subalgebra k K) (hAO : A ≤ O)
    {n : ℕ} (x : Fin n → K) (hx : Algebra.adjoin k (Set.range x) = A)
    (hO : ∀ z ∈ O, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ b⁻¹ ∈ O ∧ z = a / b)
    (e : ι → Derivation k O O) (D : ι → Derivation k K K) (hDF : ∀ l, D l ∈ F)
    (hDe : ∀ l (a : O), ((e l a : O) : K) = D l a)
    (hfr : ∀ z : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b)
    (hsp : ∀ X ∈ foliationTangentSubmodule F O, ∃ c : ι → O, X = ∑ l, c l • e l)
    (D' : Derivation k K K) (hD'F : D' ∈ F) :
    ∃ a : ι → K, ∀ z : O, D' (z : K) = ∑ l, a l * D l z := by
  classical
  obtain ⟨Δ, hΔ, hΔ0, h⟩ := exists_common_denominator A hfr Finset.univ (fun i => D' (x i))
  obtain ⟨c, hc⟩ := exists_dual_coeffs_of_derivations F A O hAO x hx hO e D hDF hDe hsp (Δ • D') (F.smul_mem Δ hD'F)
    (fun i => hAO (by simpa using h i (Finset.mem_univ i)))
  refine ⟨fun l => (c l : K) / Δ, fun z => ?_⟩
  have h1 := hc z
  rw [Derivation.smul_apply, smul_eq_mul] at h1
  have e1 : D' z = Δ⁻¹ * (Δ * D' z) := by field_simp
  rw [e1, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by field_simp

theorem exists_dual_of_linearIndependent_derivations {ι : Type*} [Fintype ι] (F : Submodule K (Derivation k K K)) (A O : Subalgebra k K) (hAO : A ≤ O)
    {n : ℕ} (x : Fin n → K) (hx : Algebra.adjoin k (Set.range x) = A)
    (hO : ∀ z ∈ O, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ b⁻¹ ∈ O ∧ z = a / b)
    (e : ι → Derivation k O O) (D : ι → Derivation k K K) (hDF : ∀ l, D l ∈ F)
    (hDe : ∀ l (a : O), ((e l a : O) : K) = D l a)
    (hfr : ∀ z : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b)
    (hun : ∀ c : ι → O, ∑ l, c l • e l = 0 → ∀ l, c l = 0) [DecidableEq ι] :
    ∃ G : ι → Fin n → K, ∀ l l', ∑ i, D l' (x i) * G l i = if l' = l then 1 else 0 := by
  classical
  let f : (ι → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun a i => ∑ l, a l * D l (x i)
      map_add' := fun a b => by funext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by funext i; simp [Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker f = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun a ha => ?_
    have hai : ∀ i, ∑ l, a l * D l (x i) = 0 := fun i => congrFun ha i
    let D'' : Derivation k K K := ∑ l, a l • D l
    have hD0 := derivation_eq_zero_of_generators A O x hx hO D'' (fun i => by
      simp only [D'', derivation_sum_smul_apply_of_module, smul_eq_mul]; exact hai i)
    obtain ⟨Δ, hΔ, hΔ0, h⟩ := exists_common_denominator A hfr Finset.univ a
    have hz : ∑ l, (⟨Δ * a l, hAO (h l (Finset.mem_univ l))⟩ : O) • e l = 0 := by
      refine Derivation.ext fun z => Subtype.ext ?_
      have h1 := hD0 z z.2
      simp only [D'', derivation_sum_smul_apply_of_module, smul_eq_mul] at h1
      rw [derivation_sum_smul_apply_of_module, Derivation.zero_apply]
      push_cast
      simp only [smul_eq_mul]
      push_cast
      simp only [hDe]
      calc ∑ l, Δ * a l * D l z = Δ * ∑ l, a l * D l z := by rw [Finset.mul_sum]; simp [mul_assoc]
        _ = 0 := by rw [h1, mul_zero]
    funext l
    have h2 := congrArg Subtype.val (hun _ hz l)
    simp only [ZeroMemClass.coe_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left hΔ0
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  have hgw : ∀ (w : Fin n → K) l, g w l = ∑ i, w i * g (fun j => if i = j then 1 else 0) l := by
    intro w l
    conv_lhs => rw [pi_eq_sum_univ w]
    simp [map_sum, map_smul]
  refine ⟨fun l i => g (fun j => if i = j then 1 else 0) l, fun l l' => ?_⟩
  have hfa : f (fun j => if l' = j then (1 : K) else 0) = fun i => D l' (x i) := by
    funext i; simp [f]
  calc ∑ i, D l' (x i) * g (fun j => if i = j then 1 else 0) l = g (fun i => D l' (x i)) l := (hgw _ l).symm
    _ = _ := by rw [← hfa, ← LinearMap.comp_apply, hg]; rfl

theorem saturated_localRing_of_generators {ι : Type*} [Fintype ι] (F : Submodule K (Derivation k K K)) (A O : Subalgebra k K) (hAO : A ≤ O)
    {n : ℕ} (x : Fin n → K) (hx : Algebra.adjoin k (Set.range x) = A)
    (hO : ∀ z ∈ O, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ b⁻¹ ∈ O ∧ z = a / b)
    (e : ι → Derivation k O O) (D : ι → Derivation k K K) (hDF : ∀ l, D l ∈ F)
    (hDe : ∀ l (a : O), ((e l a : O) : K) = D l a)
    (hsp : ∀ X ∈ foliationTangentSubmodule F O, ∃ c : ι → O, X = ∑ l, c l • e l)
    (hun : ∀ c : ι → O, ∑ l, c l • e l = 0 → ∀ l, c l = 0)
    (xO : Fin n → O) (hxO : ∀ i, (xO i : K) = x i) (Δ : O) (hΔ0 : (Δ : K) ≠ 0) :
    ∀ (β : ι → O) (v : Fin n → O), (∀ i, ∑ l, e l (xO i) * β l = Δ * v i) →
      ∃ β₀ : ι → O, ∀ l, β l = Δ * β₀ l := by
  intro β v hβ
  let D' : Derivation k K K := (Δ : K)⁻¹ • ∑ l, (β l : K) • D l
  have hD'F : D' ∈ F := F.smul_mem _ (Submodule.sum_mem _ fun l _ => F.smul_mem _ (hDF l))
  have hD'z : ∀ z : K, D' z = (Δ : K)⁻¹ * ∑ l, (β l : K) * D l z := by
    intro z
    simp only [D', Derivation.smul_apply, derivation_sum_smul_apply_of_module, smul_eq_mul]
  have hD'x : ∀ i, D' (x i) = v i := by
    intro i
    have h := congrArg (fun y : O => (y : K)) (hβ i)
    push_cast at h
    have h2 : ∑ l, (β l : K) * D l (x i) = (Δ : K) * v i := by
      rw [← h]; refine Finset.sum_congr rfl fun l _ => ?_; rw [hDe, hxO, mul_comm]
    rw [hD'z, h2]; field_simp
  obtain ⟨c, hc⟩ := exists_dual_coeffs_of_derivations F A O hAO x hx hO e D hDF hDe hsp D' hD'F
    (fun i => by rw [hD'x]; exact (v i).2)
  have hzero : ∑ l, (β l - Δ * c l) • e l = 0 := by
    refine Derivation.ext fun z => Subtype.ext ?_
    rw [derivation_sum_smul_apply_of_module, Derivation.zero_apply]
    have h1 := hc z
    rw [hD'z] at h1
    have h2 : ∑ l, (β l : K) * D l z = (Δ : K) * ∑ l, (c l : K) * D l z := by rw [← h1]; field_simp
    push_cast
    simp only [smul_eq_mul]
    push_cast
    simp only [hDe, sub_mul, Finset.sum_sub_distrib, h2, Finset.mul_sum, mul_assoc, sub_self]
  exact ⟨c, fun l => sub_eq_zero.1 (hun _ hzero l)⟩

end Foliation.AllRanks.Global.Assembly
