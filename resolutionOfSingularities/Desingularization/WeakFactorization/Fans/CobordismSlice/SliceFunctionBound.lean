import Desingularization.WeakFactorization.Fans.CobordismSlice.SliceFunction
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.CobordismSlice
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ} {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ} {a : ℚ}

theorem exists_linearMap_projection_eq {σt : Finset (Fin (m + 1) → ℤ)} (hi : ProjectionIndependent σt) (val : (Fin (m + 1) → ℤ) → ℚ) :
    ∃ L : (Fin m → ℚ) →ₗ[ℚ] ℚ, ∀ v ∈ σt, L (projRat (toRatVec v)) = val v := by
  classical
  have hli : LinearIndependent ℚ (fun v : σt => projRat (toRatVec (v : Fin (m + 1) → ℤ))) := hi
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span hli).constr ℚ (fun v : σt => val v))
  refine ⟨g, fun v hv => ?_⟩
  have h1 := congrArg (fun φ => φ (Module.Basis.span hli ⟨v, hv⟩)) hg
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis] at h1
  rwa [Module.Basis.span_apply] at h1

private theorem projRat_sum_smul_aux (s : Finset (Fin (m + 1) → ℤ)) (c : (Fin (m + 1) → ℤ) → ℚ) :
    projRat (∑ v ∈ s, c v • toRatVec v) = ∑ v ∈ s, c v • projRat (toRatVec v) := by
  funext i
  simp [projRat, Finset.sum_apply]

theorem linearMap_projection_sum {σt : Finset (Fin (m + 1) → ℤ)} {val : (Fin (m + 1) → ℤ) → ℚ} {L : (Fin m → ℚ) →ₗ[ℚ] ℚ}
    (hL : ∀ v ∈ σt, L (projRat (toRatVec v)) = val v) (c : (Fin (m + 1) → ℤ) → ℚ) :
    L (projRat (∑ v ∈ σt, c v • toRatVec v)) = ∑ v ∈ σt, c v * val v := by
  rw [projRat_sum_smul_aux, map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [map_smul, hL v hv, smul_eq_mul]

theorem exists_projection_sum_eq {σt : Finset (Fin (m + 1) → ℤ)} (hi : ProjectionIndependent σt) {σ₀ : Finset (Fin m → ℤ)}
    (hσ₀ : σ₀ ∈ Δ₀.cones) (hsub : projRat '' rationalCone σt ⊆ rationalCone σ₀) (hcard : σt.card = σ₀.card)
    {z : Fin m → ℚ} (hz : z ∈ rationalCone σ₀) : ∃ e : (Fin (m + 1) → ℤ) → ℚ, z = projRat (∑ v ∈ σt, e v • toRatVec v) := by
  classical
  let f : σt → (Fin m → ℚ) := fun v => projRat (toRatVec (v : Fin (m + 1) → ℤ))
  have hli : LinearIndependent ℚ f := hi
  let P : Submodule ℚ (Fin m → ℚ) := Submodule.span ℚ (Set.range f)
  let Q : Submodule ℚ (Fin m → ℚ) :=
    Submodule.span ℚ ((σ₀.image (toRatVec : (Fin m → ℤ) → Fin m → ℚ) : Finset (Fin m → ℚ)) : Set (Fin m → ℚ))
  have hcone : ∀ w ∈ rationalCone σ₀, w ∈ Q := by
    rintro w ⟨c, -, rfl⟩
    refine Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.coe_image]
    exact ⟨u, hu, rfl⟩
  have hPQ : P ≤ Q := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    apply hcone
    apply hsub
    refine ⟨toRatVec v, ⟨fun u => if u = v then 1 else 0, fun u => by dsimp only; split_ifs <;> norm_num, ?_⟩, rfl⟩
    rw [Finset.sum_eq_single v]
    · beta_reduce
      rw [if_pos rfl, one_smul]
      rfl
    · intro u _ huv
      simp [huv]
    · intro h
      exact absurd hv h
  have hfinP : Module.finrank ℚ P = σt.card := by
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  have hfinQ : Module.finrank ℚ Q ≤ σt.card :=
    calc Module.finrank ℚ Q ≤ (σ₀.image (toRatVec : (Fin m → ℤ) → Fin m → ℚ)).card := finrank_span_finset_le_card (R := ℚ) _
      _ ≤ σ₀.card := Finset.card_image_le
      _ = σt.card := hcard.symm
  have hEq : P = Q := Submodule.eq_of_le_of_finrank_le hPQ (by omega)
  have hzP : z ∈ P := hEq ▸ hcone z hz
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hzP
  refine ⟨fun v => if h : v ∈ σt then c ⟨v, h⟩ else 0, ?_⟩
  rw [projRat_sum_smul_aux, ← hc, ← Finset.sum_coe_sort σt]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [f, v.2]

theorem sliceFunction_le (hΔ : Δ.IsRefinement Δ₀) (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) (hw : ¬ IsWallValue S F a)
    {σt : Finset (Fin (m + 1) → ℤ)} (hi : ProjectionIndependent σt) (htop : rationalCone σt ⊆ fiberMaxLocus S F a)
    {σ₀ : Finset (Fin m → ℤ)} (hσ₀ : σ₀ ∈ Δ₀.cones) (hsub : projRat '' rationalCone σt ⊆ rationalCone σ₀)
    (hcard : σt.card = σ₀.card) {L : (Fin m → ℚ) →ₗ[ℚ] ℚ} (hL : ∀ y ∈ rationalCone σt, L (projRat y) = heightShiftedFunction F a y)
    {z : Fin m → ℚ} (hz : z ∈ rationalCone σ₀) : sliceFunction S F a z ≤ L z := by
  classical
  have hkey : ∀ y ∈ rationalCone σt, sliceFunction S F a (projRat y) = L (projRat y) := fun y hy => by
    rw [sliceFunction_of_mem_upperBoundary hc hF hw (htop hy), hL y hy]
  obtain ⟨e, he⟩ := exists_projection_sum_eq hi hσ₀ hsub hcard hz
  obtain ⟨M, hM⟩ : ∃ M : ℚ, M = ∑ v ∈ σt, |e v| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ Finset.sum_nonneg fun v _ => abs_nonneg _
  obtain ⟨ε, hε⟩ : ∃ ε : ℚ, ε = 1 / (1 + M) := ⟨_, rfl⟩
  have hM1 : (0 : ℚ) < 1 + M := by linarith
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one hM1]; linarith
  have hεM' : ε * (1 + M) = 1 := by rw [hε, one_div, inv_mul_cancel₀ hM1.ne']
  have hεM : 1 - ε = ε * M := by linear_combination -hεM'
  obtain ⟨P, hPdef⟩ : ∃ P : Fin (m + 1) → ℚ, P = ∑ v ∈ σt, (1 : ℚ) • toRatVec v := ⟨_, rfl⟩
  have hPc : P ∈ rationalCone σt := ⟨fun _ => 1, fun _ => zero_le_one, by rw [hPdef]; rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : Fin (m + 1) → ℚ, Y = ∑ v ∈ σt, (ε * e v + (1 - ε) * 1) • toRatVec v := ⟨_, rfl⟩
  have hYc : Y ∈ rationalCone σt := by
    refine ⟨fun v => if v ∈ σt then ε * e v + (1 - ε) * 1 else 0, fun v => ?_, ?_⟩
    · dsimp only
      split_ifs with hv
      · have h1 : |e v| ≤ M := hM ▸ Finset.single_le_sum (f := fun v => |e v|) (fun v _ => abs_nonneg _) hv
        have h2 : -M ≤ e v := by have := neg_abs_le (e v); linarith
        have h3 : 0 ≤ ε * (e v + M) := mul_nonneg hε0.le (by linarith)
        nlinarith
      · exact le_rfl
    · rw [hYdef]
      exact Finset.sum_congr rfl fun v hv => by simp [hv]; rfl
  have hpz : projRat Y = ε • z + (1 - ε) • projRat P := by
    rw [he, hYdef, hPdef, projRat_sum_smul_aux, projRat_sum_smul_aux, projRat_sum_smul_aux, Finset.smul_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_smul, smul_smul, ← add_smul]
  have hpσ₀ : projRat P ∈ rationalCone σ₀ := hsub ⟨P, hPc, rfl⟩
  have hconc := sliceFunction_concave hΔ hc hF hw hσ₀ hz hpσ₀ hε0.le hε1
  rw [← hpz, hkey Y hYc, hkey P hPc, hpz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hconc
  have h4 : ε * sliceFunction S F a z ≤ ε * L z := by linarith
  exact le_of_mul_le_mul_left h4 hε0

end Desingularization.WeakFactorization.Fans.CobordismSlice
