import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.OrthonormalPBasis.EchelonReductionMap
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

variable {m : ℕ} {mo : MonomialOrder (Fin m)} {κ : Type u} [Field κ]
  {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ} {π : Fin r → Fin m →₀ ℕ}

noncomputable def reducedSubstitution (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ) (R : Type u) [CommRing R]
    [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (s : Fin r) : MvPolynomial (Fin m) R :=
  reductionMap (algebraMap κ R) G π (linearSubst g (map (algebraMap κ R) (G s)))

theorem reducedSubstitution_map {R R' : Type u} [CommRing R] [Algebra κ R] [CommRing R'] [Algebra κ R']
    (f : R →ₐ[κ] R') (g : Matrix (Fin m) (Fin m) R) (s : Fin r) :
    reducedSubstitution G π R' (g.map f) s = map (f : R →+* R') (reducedSubstitution G π R g s) := by
  have h1 := map_linearSubst (f : R →+* R') g (map (algebraMap κ R) (G s))
  simp only [AlgHom.coe_toRingHom] at h1
  rw [reducedSubstitution, reducedSubstitution, map_reductionMap, h1, map_map, AlgHom.comp_algebraMap]

variable {R : Type u} [CommRing R] [Algebra κ R]

theorem memUnitriangularStabilizer_iff_reducedSubstitution_eq_zero (h : IsReducedEchelon mo G π) {J : Set (MvPolynomial (Fin m) κ)}
    (hs : Submodule.span κ (Set.range G) = Submodule.span κ J) {g : Matrix (Fin m) (Fin m) R}
    (hg : IsLowerUnitriangular g) : MemUnitriangularStabilizer (algebraMap κ R) J g ↔ ∀ s, reducedSubstitution G π R g s = 0 := by
  rw [MemUnitriangularStabilizer, spanMap_eq_span_map_of_span_eq hs]
  constructor
  · rintro ⟨-, hst⟩ s
    rw [reducedSubstitution, reductionMap_eq_zero_iff h]
    exact hst _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro hW
    refine ⟨hg, fun x hx => ?_⟩
    have : Submodule.span R (Set.range fun s => map (algebraMap κ R) (G s)) ≤
        (Submodule.span R (Set.range fun s => map (algebraMap κ R) (G s))).comap
          (linearSubst g).toLinearMap := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro s
      exact (reductionMap_eq_zero_iff h _).1 (hW s)
    exact this hx

theorem coeff_reducedSubstitution_mul (hmo : IsVariableOrderMonotone mo) (h : IsReducedEchelon mo G π) {g g' : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g)
    (hg' : IsLowerUnitriangular g') {s0 : Fin r} {β0 : Fin m →₀ ℕ}
    (hb : ∀ s, mo.toSyn (π s) < mo.toSyn (π s0) → reducedSubstitution G π R g' s = 0)
    (hc : reducedSubstitution G π R g s0 ∈ supportedLE mo R (mo.toSyn β0)) :
    (reducedSubstitution G π R (g * g') s0).coeff β0 = (reducedSubstitution G π R g s0).coeff β0 + (reducedSubstitution G π R g' s0).coeff β0 := by
  set φ := algebraMap κ R
  set q := reductionMap φ G π
  set y := map φ (G s0) with hy0
  set w := reducedSubstitution G π R g s0 with hw0
  have hy : y ∈ supportedLE mo R (mo.toSyn (π s0)) := map_mem_supportedLE φ (h.le s0)
  have hqy : q y = 0 := (reductionMap_eq_zero_iff h y).2 (Submodule.subset_span ⟨s0, rfl⟩)
  set D := linearSubst g y - y with hD0
  have hDl : D ∈ supportedLT mo R (mo.toSyn (π s0)) := linearSubst_sub_self_mem_supportedLT hg hmo hy
  have hD : q D = w := by rw [hD0, map_sub, hqy, sub_zero]; rfl
  have e0 : linearSubst g y = y + (D - q D) + w := by rw [← hD, hD0]; abel
  have e1 : reducedSubstitution G π R (g * g') s0 = reducedSubstitution G π R g' s0 + q (linearSubst g' (D - q D)) + q (linearSubst g' w) := by
    show q (linearSubst (g * g') y) = _
    rw [linearSubst_mul, AlgHom.comp_apply, e0, map_add, map_add, map_add, map_add]; rfl
  have h2 : q (linearSubst g' (D - q D)) = 0 :=
    apply_sub_reductionMap_eq_zero (q.comp (linearSubst g').toLinearMap) (fun s hs => hb s hs) hDl
  have h3 : q (linearSubst g' w) = w + q (linearSubst g' w - w) := by
    rw [map_sub, hw0, reducedSubstitution, reductionMap_reductionMap h]; abel
  have h4 : (q (linearSubst g' w - w)).coeff β0 = 0 :=
    coeff_eq_zero_of_mem_supportedLT (reductionMap_mem_supportedLT h (linearSubst_sub_self_mem_supportedLT hg' hmo hc)) le_rfl
  rw [e1, h2, add_zero, h3, MvPolynomial.coeff_add_apply, MvPolynomial.coeff_add_apply, h4, add_zero, add_comm]

theorem coeff_mem_subring_of_hasIntegralMonicTriangularBasis {R : Type u} [Field R] [Algebra κ R] (hmo : IsVariableOrderMonotone mo) (h : IsReducedEchelon mo G π)
    {J : Set (MvPolynomial (Fin m) κ)} (hs : Submodule.span κ (Set.range G) = Submodule.span κ J)
    (O : Subring R) (hO : ∀ x, algebraMap κ R x ∈ O) {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g)
    {s0 : Fin r} (hb : ∀ s, mo.toSyn (π s) < mo.toSyn (π s0) → reducedSubstitution G π R g s = 0)
    (hI : HasIntegralMonicTriangularBasis mo O ((spanMap (algebraMap κ R) J).map (linearSubst g).toLinearMap)) (β : Fin m →₀ ℕ) :
    (reducedSubstitution G π R g s0).coeff β ∈ O := by
  classical
  obtain ⟨r', G', hsp, hO', hmon, hinj⟩ := hI
  set φ := algebraMap κ R
  set q := reductionMap φ G π
  set y := map φ (G s0)
  have hyE : y ∈ spanMap φ J := by rw [spanMap_eq_span_map_of_span_eq hs]; exact Submodule.subset_span ⟨s0, rfl⟩
  have hy : y ∈ supportedLE mo R (mo.toSyn (π s0)) := map_mem_supportedLE φ (h.le s0)
  set f := linearSubst g y with hf0
  have hfV : f ∈ (spanMap φ J).map (linearSubst g).toLinearMap := Submodule.mem_map_of_mem hyE
  have hfl : f ∈ supportedLE mo R (mo.toSyn (π s0)) := linearSubst_mem_supportedLE hg hmo hy
  have hf1 : f.coeff (π s0) = 1 := by
    rw [hf0, coeff_linearSubst_of_mem_supportedLE hg hmo hy, coeff_map_pivot h, if_pos rfl]
  rw [← hsp] at hfV
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hfV
  have hne : (Finset.univ.filter fun t => a t ≠ 0).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
    have : f = 0 := by
      rw [← ha]
      exact Finset.sum_eq_zero fun t _ => by rw [not_not.1 (hc (Finset.mem_univ t)), zero_smul]
    rw [this, MvPolynomial.coeff_zero_apply] at hf1; exact zero_ne_one hf1
  obtain ⟨t0, ht0, hmax⟩ := Finset.exists_max_image _ (fun t => mo.toSyn (mo.degree (G' t))) hne
  have hG'le : ∀ t, G' t ∈ supportedLE mo R (mo.toSyn (mo.degree (G' t))) := fun t =>
    mem_supportedLE_iff.2 fun α hα => mo.le_degree hα
  have hG'1 : ∀ t, (G' t).coeff (mo.degree (G' t)) = 1 := fun t => hmon t
  have hfd : f.coeff (mo.degree (G' t0)) = a t0 := by
    rw [← ha, coeff_sum, Finset.sum_eq_single t0]
    · rw [AddMonoidAlgebra.coeff_smul_apply, hG'1, smul_eq_mul, mul_one]
    · intro t _ htt
      by_cases hat : a t = 0
      · rw [hat, zero_smul, MvPolynomial.coeff_zero_apply]
      · have hle := hmax t (Finset.mem_filter.2 ⟨Finset.mem_univ t, hat⟩)
        have hlt : mo.toSyn (mo.degree (G' t)) < mo.toSyn (mo.degree (G' t0)) :=
          lt_of_le_of_ne hle fun he => htt (hinj (mo.toSyn.injective he))
        rw [AddMonoidAlgebra.coeff_smul_apply, coeff_eq_zero_of_mem_supportedLT (mem_supportedLT_of_mem_supportedLE_of_lt hlt (hG'le t)) le_rfl, smul_zero]
    · intro hn; exact absurd (Finset.mem_univ t0) hn
  have hfLe : f ∈ supportedLE mo R (mo.toSyn (mo.degree (G' t0))) := by
    rw [← ha]
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases hat : a t = 0
    · rw [hat, zero_smul]; exact zero_mem _
    · exact Submodule.smul_mem _ _
        (supportedLE_mono (hmax t (Finset.mem_filter.2 ⟨Finset.mem_univ t, hat⟩)) (hG'le t))
  have hat0 : a t0 ≠ 0 := (Finset.mem_filter.1 ht0).2
  have hd1 : mo.toSyn (mo.degree (G' t0)) ≤ mo.toSyn (π s0) :=
    mem_supportedLE_iff.1 hfl _ (mem_support_iff.2 (by rw [hfd]; exact hat0))
  have hd2 : mo.toSyn (π s0) ≤ mo.toSyn (mo.degree (G' t0)) :=
    mem_supportedLE_iff.1 hfLe (π s0) (mem_support_iff.2 (by rw [hf1]; exact one_ne_zero))
  have hd : mo.degree (G' t0) = π s0 := mo.toSyn.injective (le_antisymm hd1 hd2)
  have hG0le : G' t0 ∈ supportedLE mo R (mo.toSyn (π s0)) := by rw [← hd]; exact hG'le t0
  have hG01 : (G' t0).coeff (π s0) = 1 := by rw [← hd]; exact hG'1 t0
  have hh : G' t0 - f ∈ supportedLT mo R (mo.toSyn (π s0)) := by
    refine sub_mem_supportedLT hG0le hfl fun β hβ => ?_
    rw [mo.toSyn.injective hβ, hG01, hf1]
  have hhV : G' t0 - f ∈ (spanMap φ J).map (linearSubst g).toLinearMap := by
    rw [← hsp]; exact sub_mem (Submodule.subset_span ⟨t0, rfl⟩) hfV
  obtain ⟨v, hvE, hv⟩ := Submodule.mem_map.1 hhV
  have hv' : linearSubst g v = G' t0 - f := hv
  have hvl : v ∈ supportedLT mo R (mo.toSyn (π s0)) := by
    by_cases hv0 : v = 0
    · rw [hv0]; exact zero_mem _
    have hvle : v ∈ supportedLE mo R (mo.toSyn (mo.degree v)) := mem_supportedLE_iff.2 fun α hα => mo.le_degree hα
    have hc := coeff_linearSubst_of_mem_supportedLE hg hmo hvle
    have hlt : mo.toSyn (mo.degree v) < mo.toSyn (π s0) := by
      refine mem_supportedLT_iff.1 hh _ (mem_support_iff.2 ?_)
      rw [← hv', hc]; exact mo.coeff_degree_ne_zero_iff.2 hv0
    exact mem_supportedLT_of_mem_supportedLE_of_lt hlt hvle
  have hqv : q (linearSubst g v) = 0 := by
    have h0 : q v = 0 := (reductionMap_eq_zero_iff h v).2 (by rw [← spanMap_eq_span_map_of_span_eq hs]; exact hvE)
    have := apply_sub_reductionMap_eq_zero (q.comp (linearSubst g).toLinearMap) (fun s hs' => hb s hs') hvl
    rwa [h0, sub_zero] at this
  have hW : reducedSubstitution G π R g s0 = q (G' t0) := by
    rw [hv', map_sub, sub_eq_zero] at hqv
    exact hqv.symm
  rw [hW, reductionMap_apply, AddMonoidAlgebra.coeff_sub_apply, coeff_sum]
  refine O.sub_mem (hO' t0 β) (O.sum_mem fun s _ => ?_)
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_map]
  exact O.mul_mem (hO' t0 _) (hO _)

end Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution
