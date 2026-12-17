import Desingularization.WeakFactorization.Fans.StarSubdivisionExistence
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

section
variable {k : ℕ}

theorem gcd_nonneg (w : Fin k → ℤ) : 0 ≤ Finset.univ.gcd w := by
  exact Int.nonneg_of_normalize_eq_self Finset.normalize_gcd

theorem gcd_pos_of_ne_zero {w : Fin k → ℤ} (hw : w ≠ 0) : 0 < Finset.univ.gcd w := by
  refine lt_of_le_of_ne (gcd_nonneg w) (Ne.symm ?_)
  intro h0
  apply hw
  funext i
  exact Finset.gcd_eq_zero_iff.mp h0 i (Finset.mem_univ i)

theorem eq_gcd_mul_primitivePart (w : Fin k → ℤ) (i : Fin k) : w i = Finset.univ.gcd w * primitivePart w i := by
  exact (Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm

theorem toRatVec_eq_gcd_smul_primitivePart (w : Fin k → ℤ) : toRatVec w = ((Finset.univ.gcd w : ℤ) : ℚ) • toRatVec (primitivePart w) := by
  funext i
  simp only [toRatVec, Pi.smul_apply, smul_eq_mul]
  rw [← Int.cast_mul, ← eq_gcd_mul_primitivePart]

theorem isPrimitive_primitivePart {w : Fin k → ℤ} (hw : w ≠ 0) : IsPrimitive (primitivePart w) := by
  have hg := gcd_pos_of_ne_zero hw
  have hd : Finset.univ.gcd (primitivePart w) * Finset.univ.gcd w ∣ 1 * Finset.univ.gcd w := by
    rw [one_mul]
    apply Finset.dvd_gcd
    intro i _
    rw [eq_gcd_mul_primitivePart w i]
    have h1 := mul_dvd_mul_left (Finset.univ.gcd w) (Finset.gcd_dvd (f := primitivePart w) (Finset.mem_univ i))
    rwa [mul_comm] at h1
  have h1 : Finset.univ.gcd (primitivePart w) ∣ 1 := (mul_dvd_mul_iff_right hg.ne').mp hd
  show Finset.univ.gcd (primitivePart w) = 1
  exact Int.eq_one_of_dvd_one (gcd_nonneg _) h1

theorem toRatVec_injective : Function.Injective (toRatVec : (Fin k → ℤ) → (Fin k → ℚ)) := by
  intro a b h
  funext i
  have h1 := congrFun h i
  simp only [toRatVec] at h1
  exact_mod_cast h1

theorem toRatVec_sub (a b : Fin k → ℤ) : toRatVec (a - b) = toRatVec a - toRatVec b := by
  funext i
  simp [toRatVec]
theorem toRatVec_zsmul (n : ℤ) (a : Fin k → ℤ) : toRatVec (n • a) = (n : ℚ) • toRatVec a := by
  funext i
  simp [toRatVec]
theorem toRatVec_zero : toRatVec (0 : Fin k → ℤ) = 0 := by
  funext i
  simp [toRatVec]
theorem toRatVec_sum {ι : Type*} (s : Finset ι) (f : ι → Fin k → ℤ) : toRatVec (∑ i ∈ s, f i) = ∑ i ∈ s, toRatVec (f i) := by
  funext i
  simp [toRatVec, Finset.sum_apply]

theorem exists_clear_denominators (p : Fin k → ℚ) : ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ z : ℤ, (N : ℚ) * p i = z := by
  refine ⟨∏ i, (p i).den, Finset.prod_pos fun i _ => (p i).den_pos, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => (p j).den) (Finset.mem_univ i)
  refine ⟨(c : ℤ) * (p i).num, ?_⟩
  rw [hc]
  push_cast
  rw [← Rat.mul_den_eq_num (p i)]
  ring

end

variable {m : ℕ}

theorem toRatVec_projInt (u : Fin (m + 1) → ℤ) : toRatVec (projInt u) = projRat (toRatVec u) := rfl

theorem ProjectionIndependent.projInt_ne_zero {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) {u : Fin (m + 1) → ℤ} (hu : u ∈ σ) :
    projInt u ≠ 0 := by
  intro h0
  apply h.ne_zero ⟨u, hu⟩
  show projRat (toRatVec u) = 0
  rw [← toRatVec_projInt, h0, toRatVec_zero]

theorem exists_pos_projRat_eq_smul {u : Fin (m + 1) → ℤ} (hu : projInt u ≠ 0) :
    ∃ g : ℚ, 0 < g ∧ projRat (toRatVec u) = g • toRatVec (primitivePart (projInt u)) := by
  refine ⟨((Finset.univ.gcd (projInt u) : ℤ) : ℚ), Int.cast_pos.mpr (gcd_pos_of_ne_zero hu), ?_⟩
  rw [← toRatVec_projInt]
  exact toRatVec_eq_gcd_smul_primitivePart _

theorem ProjectionIndependent.linearIndependent_primitivePart {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) :
    LinearIndependent ℚ (fun u : (σ : Set (Fin (m + 1) → ℤ)) => toRatVec (primitivePart (projInt (u : Fin (m + 1) → ℤ)))) := by
  choose g hg using fun u : (σ : Set (Fin (m + 1) → ℤ)) => exists_pos_projRat_eq_smul (h.projInt_ne_zero u.2)
  have key : ∀ u : (σ : Set (Fin (m + 1) → ℤ)),
      toRatVec (primitivePart (projInt (u : Fin (m + 1) → ℤ))) = (g u)⁻¹ • projRat (toRatVec (u : Fin (m + 1) → ℤ)) := by
    intro u
    rw [(hg u).2, smul_smul, inv_mul_cancel₀ (hg u).1.ne', one_smul]
  have hu := h.units_smul (fun u => Units.mk0 (g u)⁻¹ (inv_ne_zero (hg u).1.ne'))
  convert hu using 1
  funext u
  rw [key u]
  rfl

theorem ProjectionIndependent.injOn_primitivePart {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) :
    Set.InjOn (fun u => primitivePart (projInt u)) (σ : Set (Fin (m + 1) → ℤ)) := by
  intro u hu u' hu' heq
  have := h.linearIndependent_primitivePart.injective (a₁ := ⟨u, hu⟩) (a₂ := ⟨u', hu'⟩) (by
    show toRatVec (primitivePart (projInt u)) = toRatVec (primitivePart (projInt u'))
    exact congrArg toRatVec heq)
  exact congrArg Subtype.val this

theorem ProjectionIndependent.mono {σ τ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) (hτ : τ ⊆ σ) : ProjectionIndependent τ := by
  exact h.comp (Set.inclusion (Finset.coe_subset.mpr hτ)) (Set.inclusion_injective _)

theorem ProjectionIndependent.coeff_eq_zero {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) {c : (Fin (m + 1) → ℤ) → ℚ}
    (hc : ∑ u ∈ σ, c u • toRatVec (primitivePart (projInt u)) = 0) : ∀ u ∈ σ, c u = 0 := by
  intro u hu
  have hli := h.linearIndependent_primitivePart
  refine Fintype.linearIndependent_iff.mp hli (fun v => c v) ?_ ⟨u, hu⟩
  rw [Finset.sum_finset_coe (fun v => c v • toRatVec (primitivePart (projInt v))) σ]
  exact hc

theorem mem_saturation_projImage_iff {σ : Finset (Fin (m + 1) → ℤ)} {x : Fin m → ℤ} :
    x ∈ saturation (projImage σ) ↔ ∃ c : (Fin (m + 1) → ℤ) → ℚ, ∑ u ∈ σ, c u • toRatVec (primitivePart (projInt u)) = toRatVec x := by
  have hset : toRatVec '' (projImage σ : Set (Fin m → ℤ)) =
      Set.range (fun u : (σ : Set (Fin (m + 1) → ℤ)) => toRatVec (primitivePart (projInt (u : Fin (m + 1) → ℤ)))) := by
    ext y
    simp [projImage]
  have hx : (Int.castAddHom ℚ).compLeft (Fin m) x = toRatVec x := by
    funext i
    simp [toRatVec]
  simp only [saturation, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, hx]
  rw [hset, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun u => if hu : u ∈ σ then c ⟨u, hu⟩ else 0, ?_⟩
    rw [← hc, ← Finset.sum_finset_coe]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp
  · rintro ⟨c, hc⟩
    refine ⟨fun u => c u, ?_⟩
    rw [← hc]
    exact Finset.sum_finset_coe (fun u => c u • toRatVec (primitivePart (projInt u))) σ

theorem lattice_parallel : LatticePointInParallelogram := by
  intro m γ hγ hmult
  rw [projectionMultiplicity, if_pos hγ] at hmult
  have hnle : ¬ saturation (projImage γ) ≤ AddSubgroup.closure (projImage γ : Set (Fin m → ℤ)) := by
    intro hle
    rw [AddSubgroup.relIndex_eq_one.mpr hle] at hmult
    exact lt_irrefl _ hmult
  obtain ⟨x, hxs, hxc⟩ := Set.not_subset.mp hnle
  obtain ⟨c, hc⟩ := mem_saturation_projImage_iff.mp hxs
  have hq : toRatVec (x - ∑ u ∈ γ, ⌊c u⌋ • primitivePart (projInt u)) =
      ∑ u ∈ γ, Int.fract (c u) • toRatVec (primitivePart (projInt u)) := by
    rw [toRatVec_sub, toRatVec_sum, ← hc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [toRatVec_zsmul, ← sub_smul, Int.self_sub_floor]
  refine ⟨γ.filter (fun u => Int.fract (c u) ≠ 0), Finset.filter_subset _ _, ?_,
    x - ∑ u ∈ γ, ⌊c u⌋ • primitivePart (projInt u), ?_⟩
  · rw [Finset.filter_nonempty_iff]
    by_contra hall
    push Not at hall
    apply hxc
    have hx : x = ∑ u ∈ γ, ⌊c u⌋ • primitivePart (projInt u) := by
      apply toRatVec_injective
      rw [toRatVec_sum, ← hc]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [toRatVec_zsmul]
      congr 1
      have h0 := hall u hu
      rw [Int.fract, sub_eq_zero] at h0
      exact h0
    rw [hx]
    refine AddSubgroup.sum_mem _ fun u hu => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun v => primitivePart (projInt v)) hu)
  · refine ⟨fun u => Int.fract (c u), fun u hu =>
      ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (Finset.mem_filter.mp hu).2), Int.fract_lt_one _⟩, ?_⟩
    rw [hq]
    symm
    exact Finset.sum_filter_of_ne fun u _ hne hf => hne (by simp [hf])

theorem mid_point : ParallelogramCentreExists := by
  intro m τ q hne hind _hprim hpar
  obtain ⟨a, ha, hq⟩ := hpar
  have key : ∀ u, ∃ g : ℚ, u ∈ τ →
      (0 < g ∧ projRat (toRatVec u) = g • toRatVec (primitivePart (projInt u))) := by
    intro u
    by_cases hu : u ∈ τ
    · obtain ⟨g, hg⟩ := exists_pos_projRat_eq_smul (hind.projInt_ne_zero hu)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hu⟩
  choose G hG using key
  obtain ⟨y, hydef⟩ : ∃ y : Fin (m + 1) → ℚ, y = ∑ u ∈ τ, (a u / G u) • toRatVec u := ⟨_, rfl⟩
  have hy : projRat y = toRatVec q := by
    rw [hq]
    have hsum : projRat y = ∑ u ∈ τ, (a u / G u) • projRat (toRatVec u) := by
      funext i
      simp [hydef, projRat, Finset.sum_apply]
    rw [hsum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [(hG u hu).2, smul_smul, div_mul_cancel₀ _ (hG u hu).1.ne']
  obtain ⟨N, hN, hNz⟩ := exists_clear_denominators y
  choose z hz using hNz
  have hzy : toRatVec z = (N : ℚ) • y := by
    funext i
    simp only [toRatVec, Pi.smul_apply, smul_eq_mul]
    exact (hz i).symm
  have hq0 : toRatVec q ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := hne
    have h1 := hind.coeff_eq_zero (c := a) (by rw [← hq, h0]) u hu
    exact (ha u hu).1.ne' h1
  have hz0 : z ≠ 0 := by
    intro h0
    apply hq0
    rw [← hy]
    have hy0 : y = 0 := by
      have h1 : (N : ℚ) • y = 0 := by rw [← hzy, h0, toRatVec_zero]
      exact (smul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hN.ne')
    rw [hy0]
    rfl
  have hd : (0 : ℚ) < ((Finset.univ.gcd z : ℤ) : ℚ) := Int.cast_pos.mpr (gcd_pos_of_ne_zero hz0)
  have hv : toRatVec (primitivePart z) = ((N : ℚ) / ((Finset.univ.gcd z : ℤ) : ℚ)) • y := by
    have h1 := toRatVec_eq_gcd_smul_primitivePart z
    rw [hzy] at h1
    rw [div_eq_inv_mul, mul_smul, h1, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
  have hNd : (0 : ℚ) < (N : ℚ) / ((Finset.univ.gcd z : ℤ) : ℚ) := div_pos (Nat.cast_pos.mpr hN) hd
  refine ⟨primitivePart z, isPrimitive_primitivePart hz0,
    ⟨fun u => ((N : ℚ) / ((Finset.univ.gcd z : ℤ) : ℚ)) * (a u / G u), fun u hu => ?_, ?_⟩,
    (N : ℚ) / ((Finset.univ.gcd z : ℤ) : ℚ), hNd, ?_⟩
  · exact mul_pos hNd (div_pos (ha u hu).1 (hG u hu).1)
  · rw [hv, hydef, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_smul]
  · rw [hv, ← hy]
    funext i
    simp [projRat]

end Desingularization.WeakFactorization.Fans
