import Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.BranchCountRegularity
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters.RadicalsOfParameterProducts
namespace Desingularization.FunctorialResolution.SncCharts.Ingredients.ModuloSquare
open IsLocalRing

universe u

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ModuloSquare.isUnit_quotient_mk_iff {A : Type u} [CommRing A] [IsLocalRing A] {J : Ideal A} (hJ : J ≤ maximalIdeal A) (x : A) :
    IsUnit (Ideal.Quotient.mk J x) ↔ IsUnit x := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  obtain ⟨w, hw⟩ := h.exists_right_inv
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq] at hw
  by_contra hx
  have hxm : x ∈ maximalIdeal A := (mem_maximalIdeal x).2 hx
  have h1 : (1 : A) ∈ maximalIdeal A := by
    have := (maximalIdeal A).sub_mem ((maximalIdeal A).mul_mem_right y hxm) (hJ hw)
    simp at this
  exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h1)

end

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.normalCrossings_moduloSquare : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsModuloSquare.{u} := by
  intro R R' _ _ _ _ _ _ t t' ψ ht hψ hd hS
  classical
  obtain ⟨-, m, z, hz, hdim, S, -, hrad, -, -⟩ := hS
  have : IsRegularLocalRing R := _root_.Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.isRegularLocalRing_of_span_eq_maximalIdeal z hz hdim
  set π := Ideal.Quotient.mk (Ideal.span {t ^ 2}) with hπ
  set π' := Ideal.Quotient.mk (Ideal.span {t' ^ 2}) with hπ'
  have hJ : Ideal.span {t ^ 2} ≤ maximalIdeal R :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ ht 2 (by norm_num))
  have hnt : Nontrivial (R ⧸ Ideal.span {t ^ 2}) :=
    Ideal.Quotient.nontrivial_iff.2 (fun h => (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hJ)))
  have hnt' : Nontrivial (R' ⧸ Ideal.span {t' ^ 2}) := ψ.symm.toEquiv.nontrivial
  have ht' : t' ∈ maximalIdeal R' := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have htop : Ideal.span {t' ^ 2} = ⊤ := Ideal.span_singleton_eq_top.2 (hu.pow 2)
    rw [← Ideal.Quotient.subsingleton_iff] at htop
    exact not_subsingleton _ htop
  have hJ' : Ideal.span {t' ^ 2} ≤ maximalIdeal R' :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ ht' 2 (by norm_num))
  have lift : ∀ x : R, ∃ x' : R', π' x' = ψ (π x) := fun x => Ideal.Quotient.mk_surjective _
  choose f hf using lift
  set z' : Fin m → R' := fun i => f (z i) with hz'def
  have hz'f : ∀ i, π' (z' i) = ψ (π (z i)) := fun i => hf (z i)
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hz'm : ∀ i, z' i ∈ maximalIdeal R' := by
    intro i
    rw [mem_maximalIdeal, mem_nonunits_iff, ← _root_.Desingularization.FunctorialResolution.SncCharts.ModuloSquare.isUnit_quotient_mk_iff hJ', hz'f, isUnit_map_iff ψ,
      _root_.Desingularization.FunctorialResolution.SncCharts.ModuloSquare.isUnit_quotient_mk_iff hJ]
    exact (mem_maximalIdeal _).1 (hzm i)
  have hmap : Ideal.map ψ (Ideal.map π (Ideal.span (Set.range z))) =
      Ideal.map π' (Ideal.span (Set.range z')) := by
    rw [Ideal.map_span, Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp,
      ← Set.range_comp]
    congr 2
    funext i
    exact (hz'f i).symm
  have hz' : Ideal.span (Set.range z') = maximalIdeal R' := by
    apply le_antisymm
    · exact Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hz'm i)
    · have hfg : (maximalIdeal R').FG := IsNoetherian.noetherian _
      refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg
        (le_of_eq (jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm) ?_
      intro x hx
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (ψ.symm (π' x))
      have hym : y ∈ maximalIdeal R := by
        rw [mem_maximalIdeal, mem_nonunits_iff, ← _root_.Desingularization.FunctorialResolution.SncCharts.ModuloSquare.isUnit_quotient_mk_iff hJ, hy, isUnit_map_iff ψ.symm,
          _root_.Desingularization.FunctorialResolution.SncCharts.ModuloSquare.isUnit_quotient_mk_iff hJ']
        exact (mem_maximalIdeal _).1 hx
      have hmem : π' x ∈ Ideal.map π' (Ideal.span (Set.range z')) := by
        rw [← hmap]
        have hy2 : π y = ψ.symm (π' x) := hy
        have : ψ (π y) = π' x := by rw [hy2, RingEquiv.apply_symm_apply]
        rw [← this]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (hz ▸ hym))
      obtain ⟨w, hw, hwx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hmem
      rw [Ideal.Quotient.eq] at hwx
      have hd2 : x - w ∈ maximalIdeal R' • maximalIdeal R' := by
        obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (by
          have := (Ideal.span {t' ^ 2}).neg_mem hwx
          simpa using this)
        rw [← he, pow_two, ← mul_assoc, smul_eq_mul]
        exact Ideal.mul_mem_mul ((maximalIdeal R').mul_mem_left e ht') ht'
      have : x = w + (x - w) := by ring
      rw [this]
      exact Submodule.add_mem_sup hw hd2
  have hdim' : ringKrullDim R' = m := hd ▸ hdim
  have hP : (Ideal.span {∏ i ∈ S, z i}).radical = Ideal.span {∏ i ∈ S, z i} :=
    _root_.Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters.radical_span_prod_eq z hz hdim S
  have htP : t ∈ Ideal.span {∏ i ∈ S, z i} := by
    rw [← hP, ← hrad]; exact Ideal.le_radical (Ideal.mem_span_singleton_self t)
  have hPt : ∏ i ∈ S, z i ∈ (Ideal.span {t}).radical := by
    rw [hrad]; exact Ideal.le_radical (Ideal.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 htP
  obtain ⟨N, hN⟩ := hPt
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hN
  have hprod : ψ (π (∏ i ∈ S, z i)) = π' (∏ i ∈ S, z' i) := by
    rw [map_prod, map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => (hz'f i).symm
  have ht'P : t' ∈ Ideal.span {∏ i ∈ S, z' i} := by
    have h1 : π' t' = π' (f c * ∏ i ∈ S, z' i) := by
      rw [← hψ, map_mul, hf c, ← hprod, ← map_mul, ← map_mul, hc]
    rw [Ideal.Quotient.eq] at h1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h1
    have hu : IsUnit (1 - b * t') :=
      isUnit_one_sub_self_of_mem_nonunits _ ((maximalIdeal R').mul_mem_left b ht')
    have h2 : (1 - b * t') * t' = f c * ∏ i ∈ S, z' i := by
      linear_combination -hb
    rw [← Ideal.unit_mul_mem_iff_mem _ hu, h2]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hP't : (∏ i ∈ S, z' i) ^ N ∈ Ideal.span {t'} := by
    have h1 : π' ((∏ i ∈ S, z' i) ^ N) = π' (f a * t') := by
      rw [map_pow, ← hprod, ← map_pow, ← map_pow, ← ha, map_mul, map_mul, map_mul, hf a, hψ]
    rw [Ideal.Quotient.eq] at h1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h1
    have h2 : (∏ i ∈ S, z' i) ^ N = (f a + b * t') * t' := by
      linear_combination -hb
    rw [h2]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  refine ⟨inferInstance, m, z', hz', hdim', S, fun l _ => Fin.elim0 l, ?_, fun l _ => Fin.elim0 l,
    fun l _ _ _ _ => Fin.elim0 l⟩
  apply le_antisymm
  · exact Ideal.radical_mono ((Ideal.span_singleton_le_iff_mem _).2 ht'P)
  · rw [Ideal.radical_le_radical_iff]
    exact (Ideal.span_singleton_le_iff_mem _).2 ⟨N, hP't⟩

end

end Desingularization.FunctorialResolution.SncCharts.Ingredients.ModuloSquare
