import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.EchelonForm
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TriangularFiltration

variable {m : ℕ} {mo : MonomialOrder (Fin m)} {κ : Type u} [Field κ] {R : Type u} [CommRing R]
  {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ} {π : Fin r → Fin m →₀ ℕ}

theorem reductionMap_smul {R' : Type u} [CommRing R'] (f : R →+* R') (c : R) (x : MvPolynomial (Fin m) R) :
    map f (c • x) = f c • map f x := by
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]

noncomputable def quotientRing (φ : κ →+* R) (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ) :
    MvPolynomial (Fin m) R →ₗ[R] MvPolynomial (Fin m) R :=
  LinearMap.id - ∑ s, (lcoeff R (π s)).smulRight (map φ (G s))

theorem quotientMap_apply (φ : κ →+* R) (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ)
    (x : MvPolynomial (Fin m) R) :
    quotientRing φ G π x = x - ∑ s, x.coeff (π s) • map φ (G s) := by
  simp [quotientRing, LinearMap.sum_apply]

variable {φ : κ →+* R}

theorem coeff_map_generator (h : EchelonForm mo G π) (s t : Fin r) :
    (map φ (G s)).coeff (π t) = if s = t then 1 else 0 := by
  rw [coeff_map, h.piv]; split_ifs <;> simp

theorem coeff_quotientMap (h : EchelonForm mo G π) (x : MvPolynomial (Fin m) R) (t : Fin r) :
    (quotientRing φ G π x).coeff (π t) = 0 := by
  simp [quotientMap_apply, coeff_sum, coeff_map_generator h]

theorem quotientMap_idem (h : EchelonForm mo G π) (x : MvPolynomial (Fin m) R) : quotientRing φ G π (quotientRing φ G π x) = quotientRing φ G π x := by
  conv_lhs => rw [quotientMap_apply]
  simp [coeff_quotientMap h]

theorem quotientMap_eq_zero_iff (h : EchelonForm mo G π) (x : MvPolynomial (Fin m) R) :
    quotientRing φ G π x = 0 ↔ x ∈ Submodule.span R (Set.range fun s => map φ (G s)) := by
  constructor
  · intro hx
    rw [quotientMap_apply, sub_eq_zero] at hx
    rw [hx]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro hx
    have : Submodule.span R (Set.range fun s => map φ (G s)) ≤ LinearMap.ker (quotientRing φ G π) := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro t
      simp [quotientMap_apply, coeff_map_generator h]
    exact this hx

theorem span_map_le {A B : Set (MvPolynomial (Fin m) κ)}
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
  | smul c x _ hx => rw [reductionMap_smul]; exact Submodule.smul_mem _ _ hx

theorem extension_eq_span {J : Set (MvPolynomial (Fin m) κ)}
    (hs : Submodule.span κ (Set.range G) = Submodule.span κ J) :
    extension φ J = Submodule.span R (Set.range fun s => map φ (G s)) := by
  have e : (Set.range fun s => map φ (G s)) = map φ '' Set.range G := by
    rw [← Set.range_comp]; rfl
  rw [e, DimensionThree.extension]
  exact le_antisymm (span_map_le hs.ge) (span_map_le hs.le)

theorem quotientMap_mem_filtrationLt (h : EchelonForm mo G π) {δ : mo.syn} {x : MvPolynomial (Fin m) R} (hx : x ∈ lt mo R δ) :
    quotientRing φ G π x ∈ lt mo R δ := by
  rw [quotientMap_apply]
  refine sub_mem hx (Submodule.sum_mem _ fun s _ => ?_)
  by_cases hc : x.coeff (π s) = 0
  · rw [hc, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (filtrationLe_le_filtrationLt (mem_filtrationLt.1 hx _ (mem_support_iff.2 hc)) (filtrationLe_map φ (h.le s)))

theorem sub_quotientMap_mem_span {M : Type u} [AddCommGroup M] [Module R M] (L : MvPolynomial (Fin m) R →ₗ[R] M)
    {δ : mo.syn} (hL : ∀ s, mo.toSyn (π s) < δ → L (map φ (G s)) = 0)
    {x : MvPolynomial (Fin m) R} (hx : x ∈ lt mo R δ) : L (x - quotientRing φ G π x) = 0 := by
  rw [quotientMap_apply, sub_sub_cancel, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_smul]
  by_cases hs : mo.toSyn (π s) < δ
  · rw [hL s hs, smul_zero]
  · rw [coeff_eq_zero_of_mem_filtrationLt hx (not_lt.1 hs), zero_smul]

theorem quotientMap_natCast {R' : Type u} [CommRing R'] (f : R →+* R') (x : MvPolynomial (Fin m) R) :
    map f (quotientRing φ G π x) = quotientRing (f.comp φ) G π (map f x) := by
  simp only [quotientMap_apply, map_sub, map_sum, reductionMap_smul, coeff_map, map_map]

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TriangularFiltration
