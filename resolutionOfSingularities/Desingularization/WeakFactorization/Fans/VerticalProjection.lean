import Desingularization.WeakFactorization.Fans.StepProperties
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

section
variable {d : ℕ}

theorem toRatVec_mem_cone {σ : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hv : v ∈ σ) : toRatVec v ∈ rationalCone σ := by
  refine ⟨fun w => if w = v then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ite_smul, hv]
  rfl

theorem zero_mem_cone (σ : Finset (Fin d → ℤ)) : (0 : Fin d → ℚ) ∈ rationalCone σ := by
  exact ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

theorem cone_mono {σ τ : Finset (Fin d → ℤ)} (h : σ ⊆ τ) : rationalCone σ ⊆ rationalCone τ := by
  rintro x ⟨c, hc, rfl⟩
  refine ⟨fun v => if v ∈ σ then c v else 0, fun v => by dsimp only; split_ifs; exacts [hc v, le_rfl], ?_⟩
  calc ∑ v ∈ σ, c v • (fun i => ((v i : ℤ) : ℚ))
      = ∑ v ∈ σ, (if v ∈ σ then c v else 0) • (fun i => ((v i : ℤ) : ℚ)) :=
        Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
    _ = ∑ v ∈ τ, (if v ∈ σ then c v else 0) • (fun i => ((v i : ℤ) : ℚ)) :=
        Finset.sum_subset h fun v _ hv => by rw [if_neg hv, zero_smul]

theorem coeff_eq_zero_of_linearIndependent {V : Type*} [AddCommGroup V] [Module ℚ V] {σ : Finset (Fin d → ℤ)}
    {f : (Fin d → ℤ) → V} (h : LinearIndependent ℚ (fun v : (σ : Set (Fin d → ℤ)) => f v))
    (g : (Fin d → ℤ) → ℚ) (hg : ∑ v ∈ σ, g v • f v = 0) : ∀ v ∈ σ, g v = 0 := by
  intro v hv
  rw [Fintype.linearIndependent_iff] at h
  have key := h (fun i => g i) (by
    convert hg using 1
    exact Finset.sum_finset_coe (fun v => g v • f v) σ)
  exact key ⟨v, hv⟩

theorem coeff_eq_of_linearIndependent {V : Type*} [AddCommGroup V] [Module ℚ V] {σ : Finset (Fin d → ℤ)}
    {f : (Fin d → ℤ) → V} (h : LinearIndependent ℚ (fun v : (σ : Set (Fin d → ℤ)) => f v))
    (g g' : (Fin d → ℤ) → ℚ) (hg : ∑ v ∈ σ, g v • f v = ∑ v ∈ σ, g' v • f v) :
    ∀ v ∈ σ, g v = g' v := by
  intro v hv
  have key := coeff_eq_zero_of_linearIndependent h (fun v => g v - g' v)
    (by simp only [sub_smul, Finset.sum_sub_distrib, hg, sub_self])
  exact sub_eq_zero.mp (key v hv)

theorem exists_nontrivial_relation {V : Type*} [AddCommGroup V] [Module ℚ V] {σ : Finset (Fin d → ℤ)}
    {f : (Fin d → ℤ) → V} (h : ¬ LinearIndependent ℚ (fun v : (σ : Set (Fin d → ℤ)) => f v)) :
    ∃ g : (Fin d → ℤ) → ℚ, ∑ v ∈ σ, g v • f v = 0 ∧ ∃ v ∈ σ, g v ≠ 0 := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨g, hg, i, hi⟩ := h
  refine ⟨fun v => if hv : v ∈ σ then g ⟨v, hv⟩ else 0, ?_, i.1, Finset.mem_coe.mp i.2, ?_⟩
  · calc ∑ v ∈ σ, (if hv : v ∈ σ then g ⟨v, hv⟩ else 0) • f v
        = ∑ j : (σ : Set (Fin d → ℤ)), (if hv : (j : Fin d → ℤ) ∈ σ then g ⟨j, hv⟩ else 0) • f j :=
          (Finset.sum_finset_coe (fun v => (if hv : v ∈ σ then g ⟨v, hv⟩ else 0) • f v) σ).symm
      _ = ∑ j : (σ : Set (Fin d → ℤ)), g j • f j :=
          Finset.sum_congr rfl fun j _ => by rw [dif_pos (Finset.mem_coe.mp j.2)]
      _ = 0 := hg
  · simp only
    rw [dif_pos (Finset.mem_coe.mp i.2)]
    exact hi

end

section
variable {m : ℕ}

def projRatLinear (m : ℕ) : (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun := projRat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def heightCoordLinear (m : ℕ) : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ where
  toFun := heightCoord
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem projRatLinear_apply (x : Fin (m + 1) → ℚ) : projRatLinear m x = projRat x := rfl
@[simp] theorem heightCoordLinear_apply (x : Fin (m + 1) → ℚ) : heightCoordLinear m x = heightCoord x := rfl

theorem projRat_add (x y : Fin (m + 1) → ℚ) : projRat (x + y) = projRat x + projRat y := rfl
theorem projRat_sub (x y : Fin (m + 1) → ℚ) : projRat (x - y) = projRat x - projRat y := rfl
theorem projRat_smul (c : ℚ) (x : Fin (m + 1) → ℚ) : projRat (c • x) = c • projRat x := rfl
theorem heightCoord_add (x y : Fin (m + 1) → ℚ) : heightCoord (x + y) = heightCoord x + heightCoord y := rfl
theorem heightCoord_sub (x y : Fin (m + 1) → ℚ) : heightCoord (x - y) = heightCoord x - heightCoord y := rfl
theorem heightCoord_smul (c : ℚ) (x : Fin (m + 1) → ℚ) : heightCoord (c • x) = c * heightCoord x := rfl

theorem projRat_vertical : projRat (vertical : Fin (m + 1) → ℚ) = 0 := by
  funext i
  simp [projRat, vertical, (Fin.castSucc_lt_last i).ne]

theorem heightCoord_vertical : heightCoord (vertical : Fin (m + 1) → ℚ) = 1 := by
  simp [heightCoord, vertical]

theorem projRat_add_smul_vertical (x : Fin (m + 1) → ℚ) (t : ℚ) : projRat (x + t • vertical) = projRat x := by
  rw [projRat_add, projRat_smul, projRat_vertical, smul_zero, add_zero]

theorem heightCoord_add_smul_vertical (x : Fin (m + 1) → ℚ) (t : ℚ) : heightCoord (x + t • vertical) = heightCoord x + t := by
  rw [heightCoord_add, heightCoord_smul, heightCoord_vertical, mul_one]

theorem eq_heightCoord_smul_vertical {x : Fin (m + 1) → ℚ} (h : projRat x = 0) : x = heightCoord x • vertical := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [heightCoord, vertical]
  | cast j =>
    have hj : x j.castSucc = 0 := congrFun h j
    simp [hj, vertical, (Fin.castSucc_lt_last j).ne]

theorem eq_add_smul_vertical {x y : Fin (m + 1) → ℚ} (h : projRat y = projRat x) : y = x + (heightCoord y - heightCoord x) • vertical := by
  have hz : projRat (y - x) = 0 := by rw [projRat_sub, h, sub_self]
  have e := eq_heightCoord_smul_vertical hz
  rw [heightCoord_sub] at e
  rw [← e]
  abel

theorem vertical_ne_zero : (vertical : Fin (m + 1) → ℚ) ≠ 0 := by
  intro h0
  have e := congrArg heightCoord h0
  rw [heightCoord_vertical] at e
  simp [heightCoord] at e

theorem not_projectionIndependent_of_vertical_segment {σ : Finset (Fin (m + 1) → ℤ)} {x : Fin (m + 1) → ℚ} {s : ℚ} (hs : s ≠ 0)
    (hx : x ∈ rationalCone σ) (hxs : x + s • vertical ∈ rationalCone σ) : ¬ ProjectionIndependent σ := by
  intro hpi
  obtain ⟨c, -, hxeq⟩ := hx
  obtain ⟨c', -, hc'⟩ := hxs
  change x = ∑ v ∈ σ, c v • toRatVec v at hxeq
  change x + s • vertical = ∑ v ∈ σ, c' v • toRatVec v at hc'
  have key : ∑ v ∈ σ, (c' v - c v) • toRatVec v = s • (vertical : Fin (m + 1) → ℚ) := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hc', ← hxeq]
    abel
  have hproj : ∑ v ∈ σ, (c' v - c v) • projRat (toRatVec v) = 0 := by
    have e := congrArg (projRatLinear m) key
    simpa [map_sum, projRat_vertical] using e
  have hz := coeff_eq_zero_of_linearIndependent (f := fun v => projRat (toRatVec v)) hpi _ hproj
  have hsv : s • (vertical : Fin (m + 1) → ℚ) = 0 := by
    rw [← key]
    exact Finset.sum_eq_zero fun v hv => by rw [hz v hv, zero_smul]
  rcases smul_eq_zero.mp hsv with h0 | h0
  · exact hs h0
  · exact vertical_ne_zero h0

end

section
variable {m : ℕ}

theorem exists_fanCircuit_of_not_projectionIndependent {S : SimplicialFan (m + 1)} {σ : Finset (Fin (m + 1) → ℤ)} (hσ : σ ∈ S.cones)
    (h : ¬ ProjectionIndependent σ) : ∃ c ⊆ σ, IsFanCircuit S c := by
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image
    (σ.powerset.filter fun τ => ¬ ProjectionIndependent τ) Finset.card
    ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self σ, h⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hc
  refine ⟨c, hc.1, S.subset_mem σ hσ c hc.1, hc.2, fun τ hτ => ?_⟩
  by_contra hn
  have hle := hmin τ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hτ.1.trans hc.1), hn⟩)
  exact absurd (Finset.card_lt_card hτ) (not_lt.mpr hle)

theorem linearMap_agree_on_combination {σ : Finset (Fin (m + 1) → ℤ)} {ℓ ℓ' : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ}
    (h : ∀ v ∈ σ, ℓ (toRatVec v) = ℓ' (toRatVec v)) (g : (Fin (m + 1) → ℤ) → ℚ) :
    ℓ (∑ v ∈ σ, g v • toRatVec v) = ℓ' (∑ v ∈ σ, g v • toRatVec v) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [map_smul, map_smul, h v hv]

theorem vertical_slope_unique {S : SimplicialFan (m + 1)} {F : (Fin (m + 1) → ℚ) → ℚ} {σ : Finset (Fin (m + 1) → ℤ)}
    (hc : IsFanCircuit S σ) {ℓ ℓ' : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ} (h : LinearOnCone F σ ℓ) (h' : LinearOnCone F σ ℓ') :
    ℓ vertical = ℓ' vertical := by
  have hli := S.linearIndependent σ hc.1
  obtain ⟨g, hg, v₀, hv₀, hgv₀⟩ :=
    exists_nontrivial_relation (f := fun v => projRat (toRatVec v)) hc.2.1
  have hpx : projRat (∑ v ∈ σ, g v • toRatVec v) = 0 := by
    have e : projRatLinear m (∑ v ∈ σ, g v • toRatVec v) = 0 := by
      rw [map_sum]
      simpa using hg
    simpa only [projRatLinear_apply] using e
  have hxne : ∑ v ∈ σ, g v • toRatVec v ≠ 0 := fun h0 =>
    hgv₀ (coeff_eq_zero_of_linearIndependent (f := toRatVec) hli g h0 v₀ hv₀)
  have hxe := eq_heightCoord_smul_vertical hpx
  have hh : heightCoord (∑ v ∈ σ, g v • toRatVec v) ≠ 0 := by
    intro h0
    apply hxne
    rw [hxe, h0, zero_smul]
  have hagree : ∀ v ∈ σ, ℓ (toRatVec v) = ℓ' (toRatVec v) := fun v hv => by
    rw [← h _ (toRatVec_mem_cone hv), ← h' _ (toRatVec_mem_cone hv)]
  have e := linearMap_agree_on_combination hagree g
  rw [hxe, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
  exact mul_left_cancel₀ hh e

end

theorem finite_wall_values : WallsFinite := by
  intro m Δ₀ S F _
  refine Set.Finite.subset
    (S.cones.image fun σ => if hσ : ∃ ℓ, LinearOnCone F σ ℓ then hσ.choose vertical else 0).finite_toSet ?_
  rintro a ⟨σ, ℓ, hc, hl, rfl⟩
  rw [Finset.coe_image]
  refine ⟨σ, hc.1, ?_⟩
  have hσ : ∃ ℓ, LinearOnCone F σ ℓ := ⟨ℓ, hl⟩
  simp only [dif_pos hσ]
  exact vertical_slope_unique hc hσ.choose_spec hl

end Desingularization.WeakFactorization.Fans
