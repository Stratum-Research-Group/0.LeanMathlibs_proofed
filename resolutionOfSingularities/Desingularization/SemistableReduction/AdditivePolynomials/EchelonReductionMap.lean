import Desingularization.SemistableReduction.AdditivePolynomials.ReducedEchelonForm
open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.TriangularEchelonReduction

variable {m : ℕ} {mo : MonomialOrder (Fin m)} {κ : Type u} [Field κ] {R : Type u} [CommRing R]
  {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ} {π : Fin r → Fin m →₀ ℕ}

theorem map_smul {R' : Type u} [CommRing R'] (f : R →+* R') (c : R) (x : MvPolynomial (Fin m) R) :
    map f (c • x) = f c • map f x := by
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]

noncomputable def echelonReduceMap (φ : κ →+* R) (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ) :
    MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R :=
  LinearMap.id - ∑ s, (lcoeff R (π s)).smulRight (map φ (G s))

theorem echelonReduceMap_apply (φ : κ →+* R) (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ)
    (x : MvPolynomial (Fin m) R) :
    echelonReduceMap φ G π x = x - ∑ s, x.coeff (π s) • map φ (G s) := by
  simp [echelonReduceMap, LinearMap.sum_apply]

variable {φ : κ →+* R}

theorem coeff_pivot_map_eq_ite (h : IsReducedEchelon mo G π) (s t : Fin r) :
    (map φ (G s)).coeff (π t) = if s = t then 1 else 0 := by
  rw [coeff_map, h.piv]
  split_ifs <;> simp

theorem coeff_pivot_echelonReduceMap (h : IsReducedEchelon mo G π) (x : MvPolynomial (Fin m) R) (t : Fin r) :
    (echelonReduceMap φ G π x).coeff (π t) = 0 := by
  simp [echelonReduceMap_apply, coeff_sum, coeff_pivot_map_eq_ite h]

theorem echelonReduceMap_idem (h : IsReducedEchelon mo G π) (x : MvPolynomial (Fin m) R) :
    echelonReduceMap φ G π (echelonReduceMap φ G π x) = echelonReduceMap φ G π x := by
  conv_lhs => rw [echelonReduceMap_apply]
  simp [coeff_pivot_echelonReduceMap h]

theorem echelonReduceMap_eq_zero_iff (h : IsReducedEchelon mo G π) (x : MvPolynomial (Fin m) R) :
    echelonReduceMap φ G π x = 0 ↔ x ∈ Submodule.span R (Set.range fun s => map φ (G s)) := by
  constructor
  · intro hx
    rw [echelonReduceMap_apply, sub_eq_zero] at hx
    rw [hx]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro hx
    have hle : Submodule.span R (Set.range fun s => map φ (G s)) ≤ LinearMap.ker (echelonReduceMap φ G π) := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro t
      simp [echelonReduceMap_apply, coeff_pivot_map_eq_ite h]
    exact hle hx

theorem span_image_map_le_of_span_le {A B : Set (MvPolynomial (Fin m) κ)}
    (hAB : Submodule.span κ A ≤ Submodule.span κ B) :
    Submodule.span R (map φ '' A) ≤ Submodule.span R (map φ '' B) := by
  rw [Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  suffices H : ∀ y ∈ Submodule.span κ B, map φ y ∈ Submodule.span R (map φ '' B) from
    H a (hAB (Submodule.subset_span ha))
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem spanMap_eq_span_map_of_span_eq {J : Set (MvPolynomial (Fin m) κ)}
    (hs : Submodule.span κ (Set.range G) = Submodule.span κ J) :
    spanMap φ J = Submodule.span R (Set.range fun s => map φ (G s)) := by
  have e : (Set.range fun s => map φ (G s)) = map φ '' Set.range G := by
    rw [← Set.range_comp]; rfl
  rw [e, UnipotentFrames.spanMap]
  exact le_antisymm (span_image_map_le_of_span_le hs.ge) (span_image_map_le_of_span_le hs.le)

theorem echelonReduceMap_mem_supportedLT (h : IsReducedEchelon mo G π) {δ : mo.syn} {x : MvPolynomial (Fin m) R} (hx : x ∈ supportedLT mo R δ) :
    echelonReduceMap φ G π x ∈ supportedLT mo R δ := by
  rw [echelonReduceMap_apply]
  refine sub_mem hx (Submodule.sum_mem _ fun s _ => ?_)
  by_cases hc : x.coeff (π s) = 0
  · rw [hc, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (mem_supportedLT_of_mem_supportedLE_of_lt (mem_supportedLT_iff.1 hx _ (mem_support_iff.2 hc)) (map_mem_supportedLE φ (h.le s)))

theorem map_sub_echelonReduceMap_eq_zero {M : Type u} [AddCommGroup M] [Module R M] (L : MvPolynomial (Fin m) R →ₗ[R] M)
    {δ : mo.syn} (hL : ∀ s, mo.toSyn (π s) < δ → L (map φ (G s)) = 0)
    {x : MvPolynomial (Fin m) R} (hx : x ∈ supportedLT mo R δ) : L (x - echelonReduceMap φ G π x) = 0 := by
  rw [echelonReduceMap_apply, sub_sub_cancel, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [_root_.map_smul]
  by_cases hs : mo.toSyn (π s) < δ
  · rw [hL s hs, smul_zero]
  · rw [coeff_eq_zero_of_mem_supportedLT hx (not_lt.1 hs), zero_smul]

theorem map_echelonReduceMap {R' : Type u} [CommRing R'] (f : R →+* R') (x : MvPolynomial (Fin m) R) :
    map f (echelonReduceMap φ G π x) = echelonReduceMap (f.comp φ) G π (map f x) := by
  simp only [echelonReduceMap_apply, map_sub, map_sum, map_smul, coeff_map, map_map]

end Desingularization.SemistableReduction.AdditivePolynomials.TriangularEchelonReduction
