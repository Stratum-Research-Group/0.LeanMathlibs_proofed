import Foliation.Curves.LocalToGlobal.HenselisationFacts
import Foliation.Algebra.UnramifiedOverNormalEtale
import ResolutionCharZero.ForMathlib.RegularLocalRing
import Foliation.Compat.Regularity.IntegrallyClosedOfRegular

set_option linter.style.haveILetI false

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

theorem maximalIdeal_quotient_eq_map {R : Type u} [CommRing R] [IsLocalRing R] {I : Ideal R} (hI : I ≤ maximalIdeal R)
    [IsLocalRing (R ⧸ I)] : maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) := by
  have hmax : ((maximalIdeal R).map (Ideal.Quotient.mk I)).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
      (IsLocalRing.maximalIdeal.isMaximal R)).resolve_left fun htop => ?_
    have h1 : (1 : R ⧸ I) ∈ (maximalIdeal R).map (Ideal.Quotient.mk I) := htop ▸ Submodule.mem_top
    obtain ⟨r, hr, hr1⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
    rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hr1
    have h1m : (1 : R) ∈ maximalIdeal R := by
      have : (1 : R) = r - (r - 1) := by ring
      rw [this]
      exact Ideal.sub_mem _ hr (hI hr1)
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h1m)
  exact (IsLocalRing.eq_maximalIdeal hmax).symm

theorem isUnit_of_isUnit_quotient_mk {R : Type u} [CommRing R] [IsLocalRing R] {I : Ideal R} (hI : I ≤ maximalIdeal R)
    {y : R} (h : IsUnit (Ideal.Quotient.mk I y)) : IsUnit y := by
  obtain ⟨z, hz⟩ := h.exists_right_inv
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hz
  by_contra hy
  have hym : y ∈ maximalIdeal R := (mem_maximalIdeal _).2 hy
  have h1m : (1 : R) ∈ maximalIdeal R := by
    have : (1 : R) = y * z - (y * z - 1) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hym) (hI hz)
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h1m)

theorem maximalIdeal_not_le_sq_of_ne_bot {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (h : maximalIdeal R ≠ ⊥) : ¬ maximalIdeal R ≤ maximalIdeal R ^ 2 := by
  intro hle
  apply h
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
    (IsNoetherian.noetherian _) ?_ (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  rw [smul_eq_mul, ← pow_two]
  exact hle

theorem isRegularLocalRing_quotient_span_of_not_mem_sq {R : Type u} [CommRing R] [IsRegularLocalRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) {d : ℕ} (hd : (maximalIdeal R).spanFinrank = d + 1) :
    ∃ _ : IsRegularLocalRing (R ⧸ Ideal.span ({x} : Set R)),
      (maximalIdeal (R ⧸ Ideal.span ({x} : Set R))).spanFinrank = d := by
  haveI hreg := IsRegularLocalRing.quotient_span_singleton hx hx2
  refine ⟨hreg, ?_⟩
  have h := IsRegularLocalRing.ringKrullDim_quotient_span_singleton_add_one hx hx2
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ Ideal.span ({x} : Set R)),
    ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hd] at h
  have h' : (maximalIdeal (R ⧸ Ideal.span ({x} : Set R))).spanFinrank + 1 = d + 1 := by exact_mod_cast h
  omega

theorem injective_of_isLocalHom_of_map_maximalIdeal_eq : ∀ (d : ℕ) (C C' : Type u) [CommRing C] [CommRing C'] [IsRegularLocalRing C]
    [IsRegularLocalRing C'] (f : C →+* C'), IsLocalHom f → (maximalIdeal C).spanFinrank = d →
    (maximalIdeal C').spanFinrank = d → (maximalIdeal C).map f = maximalIdeal C' → Function.Injective f := by
  intro d
  induction d with
  | zero =>
    intro C C' _ _ _ _ f hf hd _ _
    have hbot : maximalIdeal C = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).1 hd
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hna : ¬ IsUnit a := fun hu => by
      have := hu.map f
      rw [ha] at this
      exact not_isUnit_zero this
    have : a ∈ maximalIdeal C := (mem_maximalIdeal _).2 hna
    rw [hbot] at this
    exact (Submodule.mem_bot C).1 this
  | succ d ih =>
    intro C C' _ _ _ _ f hf hd hd' hmap

    have hne : maximalIdeal C' ≠ ⊥ := by
      intro h
      rw [h, Submodule.spanFinrank_bot] at hd'
      omega
    obtain ⟨x, hxm, hx'⟩ : ∃ x ∈ maximalIdeal C, f x ∉ maximalIdeal C' ^ 2 := by
      by_contra hall
      push Not at hall
      apply maximalIdeal_not_le_sq_of_ne_bot hne
      have : (maximalIdeal C).map f ≤ maximalIdeal C' ^ 2 := Ideal.map_le_iff_le_comap.2 fun x hx => hall x hx
      rwa [hmap] at this
    have hx2 : x ∉ maximalIdeal C ^ 2 := by
      intro h
      apply hx'
      rw [← hmap, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem f h
    have hfxm : f x ∈ maximalIdeal C' := hmap ▸ Ideal.mem_map_of_mem f hxm
    have hfx0 : f x ≠ 0 := by
      intro h; apply hx'; rw [h]; exact Submodule.zero_mem _
    set I := Ideal.span ({x} : Set C) with hI
    set I' := Ideal.span ({f x} : Set C') with hI'
    obtain ⟨hQ, hQd⟩ := isRegularLocalRing_quotient_span_of_not_mem_sq hxm hx2 hd
    obtain ⟨hQ', hQd'⟩ := isRegularLocalRing_quotient_span_of_not_mem_sq hfxm hx' hd'
    have hII : I ≤ I'.comap f := by
      rw [hI, Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.subset_span rfl
    let g : C ⧸ I →+* C' ⧸ I' := Ideal.quotientMap I' f hII
    have hIm : I ≤ maximalIdeal C := by rw [hI, Ideal.span_le, Set.singleton_subset_iff]; exact hxm
    have hI'm : I' ≤ maximalIdeal C' := by rw [hI', Ideal.span_le, Set.singleton_subset_iff]; exact hfxm
    have hg : IsLocalHom g := by
      refine ⟨fun q hu => ?_⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hu' : IsUnit (Ideal.Quotient.mk I' (f c)) := by
        have : g (Ideal.Quotient.mk I c) = Ideal.Quotient.mk I' (f c) := Ideal.quotientMap_mk
        rwa [this] at hu
      exact ((hf.map_nonunit c (isUnit_of_isUnit_quotient_mk hI'm hu'))).map _
    have hgmap : (maximalIdeal (C ⧸ I)).map g = maximalIdeal (C' ⧸ I') := by
      rw [maximalIdeal_quotient_eq_map hIm, maximalIdeal_quotient_eq_map hI'm, Ideal.map_map, Ideal.quotientMap_comp_mk,
        ← Ideal.map_map, hmap]
    have hginj := ih (C ⧸ I) (C' ⧸ I') g hg hQd hQd' hgmap
    haveI : IsDomain C' := inferInstance
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    have hex : ∃ n, a ∉ I ^ n := by
      by_contra hall
      push Not at hall
      apply ha0
      have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing I (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal C).ne_top hIm)
      have : a ∈ ⨅ n, I ^ n := Submodule.mem_iInf _ |>.2 hall
      rw [hbot] at this
      exact (Submodule.mem_bot C).1 this
    classical
    let N := Nat.find hex
    have hN : a ∉ I ^ N := Nat.find_spec hex
    have hN0 : N ≠ 0 := by
      intro h
      apply hN; rw [h, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    have hprev : a ∈ I ^ (N - 1) := by
      by_contra h
      exact Nat.find_min hex (by omega : N - 1 < N) h
    rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hprev
    obtain ⟨b, hb⟩ := hprev
    have hbI : b ∉ I := by
      intro hbI
      apply hN
      rw [hI, Ideal.mem_span_singleton] at hbI
      obtain ⟨b', hb'⟩ := hbI
      rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      refine ⟨b', ?_⟩
      rw [hb, hb', ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hN0)]
    have hfb : f b = 0 := by
      have : f a = f x ^ (N - 1) * f b := by rw [hb, map_mul, map_pow]
      rw [ha] at this
      exact ((mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hfx0))
    have : g (Ideal.Quotient.mk I b) = 0 := by
      rw [Ideal.quotientMap_mk, hfb, map_zero]
    have hb0 := hginj (this.trans (map_zero g).symm)
    exact hbI (Ideal.Quotient.eq_zero_iff_mem.1 hb0)

theorem essEtaleOfUnramifiedRegularSameDim_holds : EssEtaleOfUnramifiedRegularSameDim.{u} := by
  intro C C' _ _ _ _ _ _ _ hdim hmap _ _
  have hsp : (maximalIdeal C).spanFinrank = (maximalIdeal C').spanFinrank := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := C),
      ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := C')] at hdim
    exact_mod_cast hdim
  have hinj := injective_of_isLocalHom_of_map_maximalIdeal_eq _ C C' (algebraMap C C') inferInstance rfl hsp.symm hmap
  haveI : Algebra.FormallyUnramified C C' := Algebra.FormallyUnramified.of_map_maximalIdeal hmap
  haveI : IsIntegrallyClosed C := Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing C
  exact Algebra.unramifiedOverNormalIsEssentiallyEtale C C' hinj inferInstance inferInstance inferInstance

end Foliation.Curves.LocalToGlobal
