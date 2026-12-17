import Desingularization.WeakFactorization.Fans.PiecewiseLinearExtension
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

def toRatVecLinear (d : ℕ) : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℚ) where
  toFun := toRatVec
  map_add' u v := by funext i; simp [toRatVec]
  map_smul' k v := by funext i; simp [toRatVec]

theorem regular_cone_linearIndependent (Δ : RegularFan m) {τ₀ : Finset (Fin m → ℤ)} (hτ₀ : τ₀ ∈ Δ.cones) :
    LinearIndependent ℚ (fun u : (τ₀ : Set (Fin m → ℤ)) => toRatVec (u : Fin m → ℤ)) := by
  obtain ⟨b, hb⟩ := Δ.unimodular τ₀ hτ₀
  have hf : ∀ u : (τ₀ : Set (Fin m → ℤ)), ∃ i, b i = u := fun u => hb u.2
  choose f hf using hf
  have hinj : Function.Injective f := fun u u' h => Subtype.ext (by rw [← hf u, ← hf u', h])
  have hZ : LinearIndependent ℤ (fun u : (τ₀ : Set (Fin m → ℤ)) => (u : Fin m → ℤ)) := by
    have h := b.linearIndependent.comp f hinj
    convert h using 1
    funext u
    simp [hf]
  have hker : LinearMap.ker (toRatVecLinear m) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    funext i
    have h := congrFun hv i
    simpa [toRatVecLinear, toRatVec] using h
  have hZQ : LinearIndependent ℤ (fun u : (τ₀ : Set (Fin m → ℤ)) => toRatVec (u : Fin m → ℤ)) :=
    hZ.map' (toRatVecLinear m) hker
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).mp hZQ

private lemma toRatVec_mem_rationalCone_of_mem {d : ℕ} {τ : Finset (Fin d → ℤ)} {w : Fin d → ℤ}
    (hw : w ∈ τ) : toRatVec w ∈ rationalCone τ := by
  refine ⟨fun u => if u = w then 1 else 0, fun u => by dsimp only; split_ifs <;> norm_num, ?_⟩
  show toRatVec w = ∑ u ∈ τ, (if u = w then (1 : ℚ) else 0) • fun i => ((u i : ℤ) : ℚ)
  rw [Finset.sum_eq_single_of_mem w hw (fun u _ hu => by simp [hu]), if_pos rfl, one_smul]
  rfl

private lemma projRat_finset_sum {d : ℕ} (s : Finset (Fin (d + 1) → ℤ)) (c : (Fin (d + 1) → ℤ) → ℚ)
    (y : (Fin (d + 1) → ℤ) → Fin (d + 1) → ℚ) :
    projRat (∑ v ∈ s, c v • y v) = ∑ v ∈ s, c v • projRat (y v) := by
  funext i
  simp [projRat, Finset.sum_apply]

theorem projRat_ray_mem_cone_of_pos_coeff {Δ₀ : RegularFan m} {τ : Finset (Fin (m + 1) → ℤ)}
    (hlies : ∃ τ₀ ∈ Δ₀.cones, projRat '' rationalCone τ ⊆ rationalCone τ₀)
    {c : (Fin (m + 1) → ℤ) → ℚ} (hc : ∀ v, 0 ≤ c v) {x : Fin (m + 1) → ℚ}
    (hx : x = ∑ v ∈ τ, c v • toRatVec v) {σ₀ : Finset (Fin m → ℤ)} (hσ₀ : σ₀ ∈ Δ₀.cones)
    (hpx : projRat x ∈ rationalCone σ₀) {v : Fin (m + 1) → ℤ} (hv : v ∈ τ) (hcv : 0 < c v) :
    projRat (toRatVec v) ∈ rationalCone σ₀ := by
  classical
  obtain ⟨τ₀, hτ₀, hsub⟩ := hlies
  have hmem : ∀ w ∈ τ, projRat (toRatVec w) ∈ rationalCone τ₀ := fun w hw =>
    hsub ⟨toRatVec w, toRatVec_mem_rationalCone_of_mem hw, rfl⟩
  choose! a ha0 hax using hmem
  have hxτ₀ : projRat x ∈ rationalCone τ₀ := hsub ⟨x, ⟨c, hc, hx⟩, rfl⟩
  have hxint : projRat x ∈ rationalCone (τ₀ ∩ σ₀) := by
    rw [← Δ₀.cone_inter τ₀ hτ₀ σ₀ hσ₀]
    exact ⟨hxτ₀, hpx⟩
  obtain ⟨e, -, hex⟩ := hxint
  
  have hA : projRat x = ∑ u ∈ τ₀, (∑ w ∈ τ, c w * a w u) • toRatVec u := by
    rw [hx, projRat_finset_sum]
    rw [Finset.sum_congr rfl (fun w hw => by rw [hax w hw])]
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  
  have hE : projRat x = ∑ u ∈ τ₀, (if u ∈ σ₀ then e u else 0) • toRatVec u := by
    rw [hex]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem]
    rfl
  have hli := regular_cone_linearIndependent Δ₀ hτ₀
  have hzero : ∀ u ∈ τ₀, (∑ w ∈ τ, c w * a w u) - (if u ∈ σ₀ then e u else 0) = 0 := by
    have hsum : ∑ u ∈ τ₀, ((∑ w ∈ τ, c w * a w u) - (if u ∈ σ₀ then e u else 0)) • toRatVec u = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hA, ← hE, sub_self]
    rw [Finset.sum_subtype τ₀ (p := fun u => u ∈ (τ₀ : Set (Fin m → ℤ))) (fun u => Finset.mem_coe.symm)] at hsum
    intro u hu
    exact Fintype.linearIndependent_iff.mp hli
      (fun u : (τ₀ : Set (Fin m → ℤ)) => (∑ w ∈ τ, c w * a w u) - (if (u : Fin m → ℤ) ∈ σ₀ then e u else 0))
      hsum ⟨u, hu⟩
  have hav : ∀ u ∈ τ₀, u ∉ σ₀ → a v u = 0 := by
    intro u hu hus
    have h1 : ∑ w ∈ τ, c w * a w u = 0 := by simpa [hus] using hzero u hu
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w hw => mul_nonneg (hc w) (ha0 w hw u))).mp h1 v hv
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hcv.ne'
    · exact h
  refine ⟨fun u => if u ∈ τ₀ then a v u else 0, fun u => by
    dsimp only
    split_ifs
    · exact ha0 v hv u
    · exact le_rfl, ?_⟩
  rw [hax v hv]
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.inter_comm]
  symm
  refine Finset.sum_subset Finset.inter_subset_left ?_
  intro u hu hnot
  have hus : u ∉ σ₀ := fun h => hnot (Finset.mem_inter.mpr ⟨hu, h⟩)
  rw [hav u hu hus, zero_smul]

end Desingularization.WeakFactorization.Fans
