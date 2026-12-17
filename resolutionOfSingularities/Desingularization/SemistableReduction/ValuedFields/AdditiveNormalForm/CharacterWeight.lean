import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.QuotientMapFiltration
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TriangularFiltration

variable {m : ℕ} {mo : MonomialOrder (Fin m)} {κ : Type u} [Field κ]
  {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ} {π : Fin r → Fin m →₀ ℕ}

noncomputable def weight (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ) (R : Type u) [CommRing R]
    [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (s : Fin r) : MvPolynomial (Fin m) R :=
  quotientRing (algebraMap κ R) G π (substitution g (map (algebraMap κ R) (G s)))

theorem apply_natCast {R R' : Type u} [CommRing R] [Algebra κ R] [CommRing R'] [Algebra κ R']
    (f : R →ₐ[κ] R') (g : Matrix (Fin m) (Fin m) R) (s : Fin r) :
    weight G π R' (g.map f) s = map (f : R →+* R') (weight G π R g s) := by
  have h1 := map_substitution (f : R →+* R') g (map (algebraMap κ R) (G s))
  simp only [AlgHom.coe_toRingHom] at h1
  rw [weight, weight, quotientMap_natCast, h1, map_map, AlgHom.comp_algebraMap]

variable {R : Type u} [CommRing R] [Algebra κ R]

theorem mem_stabilizer_iff (h : EchelonForm mo G π) {J : Set (MvPolynomial (Fin m) κ)}
    (hs : Submodule.span κ (Set.range G) = Submodule.span κ J) {g : Matrix (Fin m) (Fin m) R}
    (hg : IsUpperTriangular g) : Stabilizer (algebraMap κ R) J g ↔ ∀ s, weight G π R g s = 0 := by
  rw [Stabilizer, extension_eq_span hs]
  constructor
  · rintro ⟨-, hst⟩ s
    rw [weight, quotientMap_eq_zero_iff h]
    exact hst _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro hW
    refine ⟨hg, fun x hx => ?_⟩
    have : Submodule.span R (Set.range fun s => map (algebraMap κ R) (G s)) ≤
        (Submodule.span R (Set.range fun s => map (algebraMap κ R) (G s))).comap
          (substitution g).toLinearMap := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro s
      exact (quotientMap_eq_zero_iff h _).1 (hW s)
    exact this hx

theorem apply_add (hmo : IsGoodOrder mo) (h : EchelonForm mo G π) {g g' : Matrix (Fin m) (Fin m) R} (hg : IsUpperTriangular g)
    (hg' : IsUpperTriangular g') {s0 : Fin r} {β0 : Fin m →₀ ℕ}
    (hb : ∀ s, mo.toSyn (π s) < mo.toSyn (π s0) → weight G π R g' s = 0)
    (hc : weight G π R g s0 ∈ le mo R (mo.toSyn β0)) :
    (weight G π R (g * g') s0).coeff β0 = (weight G π R g s0).coeff β0 + (weight G π R g' s0).coeff β0 := by
  set φ := algebraMap κ R
  set q := quotientRing φ G π
  set y := map φ (G s0) with hy0
  set w := weight G π R g s0 with hw0
  have hy : y ∈ le mo R (mo.toSyn (π s0)) := filtrationLe_map φ (h.le s0)
  have hqy : q y = 0 := (quotientMap_eq_zero_iff h y).2 (Submodule.subset_span ⟨s0, rfl⟩)
  set D := substitution g y - y with hD0
  have hDl : D ∈ lt mo R (mo.toSyn (π s0)) := substitution_sub_self_mem_lt hg hmo hy
  have hD : q D = w := by rw [hD0, map_sub, hqy, sub_zero]; rfl
  have e0 : substitution g y = y + (D - q D) + w := by rw [← hD, hD0]; abel
  have e1 : weight G π R (g * g') s0 = weight G π R g' s0 + q (substitution g' (D - q D)) + q (substitution g' w) := by
    show q (substitution (g * g') y) = _
    rw [substitution_mul, AlgHom.comp_apply, e0, map_add, map_add, map_add, map_add]; rfl
  have h2 : q (substitution g' (D - q D)) = 0 :=
    sub_quotientMap_mem_span (q.comp (substitution g').toLinearMap) (fun s hs => hb s hs) hDl
  have h3 : q (substitution g' w) = w + q (substitution g' w - w) := by
    rw [map_sub, hw0, weight, quotientMap_idem h]; abel
  have h4 : (q (substitution g' w - w)).coeff β0 = 0 :=
    coeff_eq_zero_of_mem_filtrationLt (quotientMap_mem_filtrationLt h (substitution_sub_self_mem_lt hg' hmo hc)) le_rfl
  rw [e1, h2, add_zero, h3, MvPolynomial.coeff_add_apply, MvPolynomial.coeff_add_apply, h4, add_zero, add_comm]

theorem apply_intCast {R : Type u} [Field R] [Algebra κ R] (hmo : IsGoodOrder mo) (h : EchelonForm mo G π)
    {J : Set (MvPolynomial (Fin m) κ)} (hs : Submodule.span κ (Set.range G) = Submodule.span κ J)
    (O : Subring R) (hO : ∀ x, algebraMap κ R x ∈ O) {g : Matrix (Fin m) (Fin m) R} (hg : IsUpperTriangular g)
    {s0 : Fin r} (hb : ∀ s, mo.toSyn (π s) < mo.toSyn (π s0) → weight G π R g s = 0)
    (hI : integralBasis mo O ((extension (algebraMap κ R) J).map (substitution g).toLinearMap)) (β : Fin m →₀ ℕ) :
    (weight G π R g s0).coeff β ∈ O := by
  classical
  obtain ⟨r', G', hsp, hO', hmon, hinj⟩ := hI
  set φ := algebraMap κ R
  set q := quotientRing φ G π
  set y := map φ (G s0)
  have hyE : y ∈ extension φ J := by rw [extension_eq_span hs]; exact Submodule.subset_span ⟨s0, rfl⟩
  have hy : y ∈ le mo R (mo.toSyn (π s0)) := filtrationLe_map φ (h.le s0)
  set f := substitution g y with hf0
  have hfV : f ∈ (extension φ J).map (substitution g).toLinearMap := Submodule.mem_map_of_mem hyE
  have hfl : f ∈ le mo R (mo.toSyn (π s0)) := substitution_mem_le hg hmo hy
  have hf1 : f.coeff (π s0) = 1 := by
    rw [hf0, coeff_substitution_of_mem_le hg hmo hy, coeff_map_generator h, if_pos rfl]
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
  have hG'le : ∀ t, G' t ∈ le mo R (mo.toSyn (mo.degree (G' t))) := fun t =>
    mem_filtrationLe.2 fun α hα => mo.le_degree hα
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
        rw [AddMonoidAlgebra.coeff_smul_apply, coeff_eq_zero_of_mem_filtrationLt (filtrationLe_le_filtrationLt hlt (hG'le t)) le_rfl, smul_zero]
    · intro hn; exact absurd (Finset.mem_univ t0) hn
  have hfLe : f ∈ le mo R (mo.toSyn (mo.degree (G' t0))) := by
    rw [← ha]
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases hat : a t = 0
    · rw [hat, zero_smul]; exact zero_mem _
    · exact Submodule.smul_mem _ _
        (filtrationLe_mono (hmax t (Finset.mem_filter.2 ⟨Finset.mem_univ t, hat⟩)) (hG'le t))
  have hat0 : a t0 ≠ 0 := (Finset.mem_filter.1 ht0).2
  have hd1 : mo.toSyn (mo.degree (G' t0)) ≤ mo.toSyn (π s0) :=
    mem_filtrationLe.1 hfl _ (mem_support_iff.2 (by rw [hfd]; exact hat0))
  have hd2 : mo.toSyn (π s0) ≤ mo.toSyn (mo.degree (G' t0)) :=
    mem_filtrationLe.1 hfLe (π s0) (mem_support_iff.2 (by rw [hf1]; exact one_ne_zero))
  have hd : mo.degree (G' t0) = π s0 := mo.toSyn.injective (le_antisymm hd1 hd2)
  have hG0le : G' t0 ∈ le mo R (mo.toSyn (π s0)) := by rw [← hd]; exact hG'le t0
  have hG01 : (G' t0).coeff (π s0) = 1 := by rw [← hd]; exact hG'1 t0
  have hh : G' t0 - f ∈ lt mo R (mo.toSyn (π s0)) := by
    refine sub_mem_filtrationLt_of_mem_filtrationLe hG0le hfl fun β hβ => ?_
    rw [mo.toSyn.injective hβ, hG01, hf1]
  have hhV : G' t0 - f ∈ (extension φ J).map (substitution g).toLinearMap := by
    rw [← hsp]; exact sub_mem (Submodule.subset_span ⟨t0, rfl⟩) hfV
  obtain ⟨v, hvE, hv⟩ := Submodule.mem_map.1 hhV
  have hv' : substitution g v = G' t0 - f := hv
  have hvl : v ∈ lt mo R (mo.toSyn (π s0)) := by
    by_cases hv0 : v = 0
    · rw [hv0]; exact zero_mem _
    have hvle : v ∈ le mo R (mo.toSyn (mo.degree v)) := mem_filtrationLe.2 fun α hα => mo.le_degree hα
    have hc := coeff_substitution_of_mem_le hg hmo hvle
    have hlt : mo.toSyn (mo.degree v) < mo.toSyn (π s0) := by
      refine mem_filtrationLt.1 hh _ (mem_support_iff.2 ?_)
      rw [← hv', hc]; exact mo.coeff_degree_ne_zero_iff.2 hv0
    exact filtrationLe_le_filtrationLt hlt hvle
  have hqv : q (substitution g v) = 0 := by
    have h0 : q v = 0 := (quotientMap_eq_zero_iff h v).2 (by rw [← extension_eq_span hs]; exact hvE)
    have := sub_quotientMap_mem_span (q.comp (substitution g).toLinearMap) (fun s hs' => hb s hs') hvl
    rwa [h0, sub_zero] at this
  have hW : weight G π R g s0 = q (G' t0) := by
    rw [hv', map_sub, sub_eq_zero] at hqv
    exact hqv.symm
  rw [hW, quotientMap_apply, AddMonoidAlgebra.coeff_sub_apply, coeff_sum]
  refine O.sub_mem (hO' t0 β) (O.sum_mem fun s _ => ?_)
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_map]
  exact O.mul_mem (hO' t0 _) (hO _)

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TriangularFiltration
