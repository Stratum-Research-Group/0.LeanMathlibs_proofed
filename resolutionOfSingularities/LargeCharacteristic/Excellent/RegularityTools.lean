import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.BlowUp.FlatLocal

noncomputable section

universe u

open IsLocalRing Polynomial

namespace LargeCharacteristic

namespace Excellent

private theorem regularityTools_spanFinrank_le_add {A A' : Type u} [CommRing A] [CommRing A']
    [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing A'] [Algebra A A']
    [IsLocalHom (algebraMap A A')]
    [IsLocalRing (A' ⧸ (maximalIdeal A).map (algebraMap A A'))]
    [IsNoetherianRing (A' ⧸ (maximalIdeal A).map (algebraMap A A'))] :
    (maximalIdeal A').spanFinrank ≤ (maximalIdeal A).spanFinrank +
      (maximalIdeal (A' ⧸ (maximalIdeal A).map (algebraMap A A'))).spanFinrank := by
  set I : Ideal A' := (maximalIdeal A).map (algebraMap A A') with hI
  set π : A' →+* A' ⧸ I := Ideal.Quotient.mk I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have fgA := (maximalIdeal A).fg_of_isNoetherianRing
  have fgF := (maximalIdeal (A' ⧸ I)).fg_of_isNoetherianRing
  set S := (maximalIdeal A).generators
  set T := (maximalIdeal (A' ⧸ I)).generators
  have hSfin : S.Finite := Submodule.FG.finite_generators fgA
  have hTfin : T.Finite := Submodule.FG.finite_generators fgF
  set T' : Set A' := Function.surjInv hπ '' T
  have hIle : I ≤ maximalIdeal A' := map_maximalIdeal_le _
  have hmF : (maximalIdeal A').map π = maximalIdeal (A' ⧸ I) :=
    map_maximalIdeal_of_surjective π hπ
  have hcomap : ∀ J : Ideal A', (J.map π).comap π = J ⊔ I := by
    intro J
    rw [Ideal.comap_map_of_surjective _ hπ, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hspanT' : (Ideal.span T').map π = maximalIdeal (A' ⧸ I) := by
    rw [Ideal.map_span, ← Set.image_comp]
    have : (π ∘ Function.surjInv hπ) '' T = T := by
      ext x; simp [Function.surjInv_eq hπ]
    rw [this]
    exact Submodule.span_generators _
  have hIspan : I = Ideal.span (algebraMap A A' '' S) := by
    rw [hI, ← Ideal.map_span]
    congr 1
    exact (Submodule.span_generators _).symm
  have hT'le : T' ⊆ maximalIdeal A' := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 : π (Function.surjInv hπ t) ∈ (maximalIdeal A').map π := by
      rw [Function.surjInv_eq hπ, hmF]
      exact Submodule.FG.generators_mem _ ht
    have h2 : Function.surjInv hπ t ∈ ((maximalIdeal A').map π).comap π := h1
    rwa [hcomap, sup_eq_left.mpr hIle] at h2
  have hSle : algebraMap A A' '' S ⊆ maximalIdeal A' := by
    rintro _ ⟨s, hs, rfl⟩
    exact hIle (Ideal.mem_map_of_mem _ (Submodule.FG.generators_mem _ hs))
  have heq : Ideal.span (algebraMap A A' '' S ∪ T') = maximalIdeal A' := by
    apply le_antisymm
    · rw [Ideal.span_le]
      exact Set.union_subset hSle hT'le
    · intro x hx
      have h1 : π x ∈ (Ideal.span T').map π := by
        rw [hspanT', ← hmF]
        exact Ideal.mem_map_of_mem _ hx
      have h2 : x ∈ ((Ideal.span T').map π).comap π := h1
      rw [hcomap, hIspan] at h2
      rw [Ideal.span_union, sup_comm]
      exact h2
  rw [← heq]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite ((hSfin.image _).union (hTfin.image _))).trans ?_
  refine (Set.ncard_union_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Submodule.FG.generators_ncard fgA]
    exact Set.ncard_image_le hSfin
  · rw [← Submodule.FG.generators_ncard fgF]
    exact Set.ncard_image_le hTfin

theorem regularityTools_of_flat {A A' : Type u} [CommRing A] [CommRing A'] [IsLocalRing A]
    [IsLocalRing A'] [IsNoetherianRing A'] [Algebra A A'] [IsLocalHom (algebraMap A A')]
    [Module.Flat A A'] [IsRegularLocalRing A]
    [IsRegularLocalRing (A' ⧸ (maximalIdeal A).map (algebraMap A A'))] :
    IsRegularLocalRing A' := by
  have hh := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A)
    (maximalIdeal A')
  rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at hh
  have hA := (isRegularLocalRing_iff A).mp inferInstance
  have hF := (isRegularLocalRing_iff (A' ⧸ (maximalIdeal A).map (algebraMap A A'))).mp
    inferInstance
  rw [← maximalIdeal_height_eq_ringKrullDim] at hA hF
  have hA' : ((maximalIdeal A).spanFinrank : ℕ∞) = (maximalIdeal A).height := by
    exact_mod_cast hA
  have hF' : ((maximalIdeal (A' ⧸ (maximalIdeal A).map (algebraMap A A'))).spanFinrank : ℕ∞) =
      (maximalIdeal (A' ⧸ (maximalIdeal A).map (algebraMap A A'))).height := by
    exact_mod_cast hF
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← maximalIdeal_height_eq_ringKrullDim, hh, ← hA', ← hF']
  have := regularityTools_spanFinrank_le_add (A := A) (A' := A')
  exact_mod_cast this

private theorem regularityTools_span_val_eq_top_iff {R : Type*} [CommRing R] [IsLocalRing R]
    (t : Set (maximalIdeal R)) :
    Submodule.span R t = ⊤ ↔ Ideal.span (Subtype.val '' t) = maximalIdeal R := by
  rw [← (Submodule.map_injective_of_injective (Submodule.injective_subtype _)).eq_iff,
    Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  rfl

private theorem regularityTools_exists_gens {A A' : Type u} [CommRing A] [CommRing A']
    [IsLocalRing A] [IsLocalRing A'] [IsNoetherianRing A'] [Algebra A A']
    [IsLocalHom (algebraMap A A')] (Y : A') (hYm : Y ∈ maximalIdeal A')
    (hsup : (maximalIdeal A).map (algebraMap A A') ⊔ Ideal.span {Y} = maximalIdeal A')
    (hYnot : Y ∉ (maximalIdeal A).map (algebraMap A A')) :
    ∃ Z : Set A, Z.Finite ∧ Z ⊆ maximalIdeal A ∧
      Z.ncard + 1 ≤ (maximalIdeal A').spanFinrank ∧
      Ideal.span (algebraMap A A' '' Z ∪ {Y}) = maximalIdeal A' := by
  classical
  set k' := ResidueField A'
  have hφm : ∀ x ∈ maximalIdeal A, algebraMap A A' x ∈ maximalIdeal A' := fun x hx =>
    map_nonunit (algebraMap A A') x hx
  let w : maximalIdeal A → maximalIdeal A' := fun x => ⟨algebraMap A A' x, hφm x.1 x.2⟩
  let Y' : maximalIdeal A' := ⟨Y, hYm⟩
  let v : maximalIdeal A → CotangentSpace A' := fun x => (maximalIdeal A').toCotangent (w x)
  let vY : CotangentSpace A' := (maximalIdeal A').toCotangent Y'
  have hval : ∀ s : Set (maximalIdeal A),
      Subtype.val '' (w '' s ∪ {Y'}) = algebraMap A A' '' (Subtype.val '' s) ∪ {Y} := by
    intro s
    rw [Set.image_union, Set.image_singleton, ← Set.image_comp, ← Set.image_comp]
    rfl
  have key : ∀ s : Set (maximalIdeal A),
      Submodule.span k' ((maximalIdeal A').toCotangent '' (w '' s ∪ {Y'})) = ⊤ ↔
        Ideal.span (algebraMap A A' '' (Subtype.val '' s) ∪ {Y}) = maximalIdeal A' := by
    intro s
    rw [CotangentSpace.span_image_eq_top_iff, regularityTools_span_val_eq_top_iff, hval]
  have key0 : ∀ s : Set (maximalIdeal A),
      Submodule.span k' ((maximalIdeal A').toCotangent '' (w '' s)) = ⊤ ↔
        Ideal.span (algebraMap A A' '' (Subtype.val '' s)) = maximalIdeal A' := by
    intro s
    rw [CotangentSpace.span_image_eq_top_iff, regularityTools_span_val_eq_top_iff,
      ← Set.image_comp, ← Set.image_comp]
    rfl
  have hall : Submodule.span k' ((maximalIdeal A').toCotangent '' (w '' Set.univ ∪ {Y'})) = ⊤ := by
    rw [key, Ideal.span_union, Set.image_univ, Subtype.range_coe_subtype]
    exact hsup
  have himg : ∀ s : Set (maximalIdeal A),
      (maximalIdeal A').toCotangent '' (w '' s ∪ {Y'}) = v '' s ∪ {vY} := by
    intro s
    rw [Set.image_union, Set.image_singleton, ← Set.image_comp]
    rfl
  have himg0 : ∀ s : Set (maximalIdeal A),
      (maximalIdeal A').toCotangent '' (w '' s) = v '' s := by
    intro s
    rw [← Set.image_comp]
    rfl
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' k' v
  have hfin : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ

  have hv : ∀ x, v x ∈ Submodule.span k' (Set.range (v ∘ a)) := fun x => by
    rw [hsp]; exact Submodule.subset_span ⟨x, rfl⟩
  have hnot : vY ∉ Submodule.span k' (Set.range (v ∘ a)) := by
    intro hY
    have htop : Submodule.span k' ((maximalIdeal A').toCotangent '' (w '' Set.range a)) = ⊤ := by
      rw [himg0, ← Set.range_comp, eq_top_iff, ← hall, himg, Set.image_univ]
      apply Submodule.span_le.mpr
      rintro _ (⟨x, rfl⟩ | h)
      · exact hv x
      · rw [Set.mem_singleton_iff] at h
        subst h
        exact hY
    rw [key0] at htop
    apply hYnot
    have hle : Ideal.span (algebraMap A A' '' (Subtype.val '' Set.range a)) ≤
        (maximalIdeal A).map (algebraMap A A') := by
      rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩
      exact Ideal.mem_map_of_mem _ i.2
    exact hle (htop ▸ hYm)
  have hli2 := hli.option hnot
  have hcard := hli2.fintype_card_le_finrank
  rw [Fintype.card_option, ← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at hcard
  have hgen : Submodule.span k' ((maximalIdeal A').toCotangent '' (w '' Set.range a ∪ {Y'})) = ⊤ := by
    rw [eq_top_iff, ← hall, himg, himg, Set.image_univ]
    apply Submodule.span_le.mpr
    rintro _ (⟨x, rfl⟩ | h)
    · have := hv x
      refine Submodule.span_mono ?_ this
      rw [Set.range_comp]
      exact Set.subset_union_left
    · exact Submodule.subset_span (Or.inr h)
  rw [key] at hgen
  refine ⟨Subtype.val '' Set.range a, (Set.finite_range a).image _, ?_, ?_, hgen⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (a i).2
  · refine le_trans (Nat.add_le_add_right ?_ 1) hcard
    refine (Set.ncard_image_le (Set.finite_range a)).trans ?_
    rw [Set.ncard_range_of_injective ha, Nat.card_eq_fintype_card]

private theorem regularityTools_spanFinrank_le_of_retraction {A A' : Type u} [CommRing A]
    [CommRing A'] [IsLocalRing A] [IsLocalRing A'] [Algebra A A'] (w : A)
    (hw : w ∈ maximalIdeal A) (ψ : A' →+* A ⧸ Ideal.span {w})
    (hψ : ∀ c, ψ (algebraMap A A' c) = Ideal.Quotient.mk _ c) (Y : A') (hψY : ψ Y = 0)
    (Z : Set A) (hZfin : Z.Finite) (hZ : Z ⊆ maximalIdeal A)
    (hgen : Ideal.span (algebraMap A A' '' Z ∪ {Y}) = maximalIdeal A') :
    (maximalIdeal A).spanFinrank ≤ Z.ncard + 1 := by
  have hJ : Ideal.span {w} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact (mem_maximalIdeal w).mp hw
  have : Nontrivial (A ⧸ Ideal.span {w}) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : IsLocalRing (A ⧸ Ideal.span {w}) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hψs : Function.Surjective ψ := fun y => by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨_, hψ c⟩
  have h1 : (maximalIdeal A').map ψ = (maximalIdeal A).map (Ideal.Quotient.mk (Ideal.span {w})) := by
    rw [map_maximalIdeal_of_surjective _ hψs,
      map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  have h2 : (maximalIdeal A').map ψ = (Ideal.span Z).map (Ideal.Quotient.mk (Ideal.span {w})) := by
    rw [← hgen, Ideal.map_span, Ideal.map_span, Set.image_union, Set.image_singleton, hψY,
      Ideal.span_union, Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq, ← Set.image_comp]
    congr 2
    funext c
    exact hψ c
  have h3 : maximalIdeal A = Ideal.span (Z ∪ {w}) := by
    apply le_antisymm
    · intro x hx
      have h4 : Ideal.Quotient.mk (Ideal.span {w}) x ∈ (Ideal.span Z).map (Ideal.Quotient.mk (Ideal.span {w})) := by
        rw [← h2, h1]
        exact Ideal.mem_map_of_mem _ hx
      have h5 : x ∈ ((Ideal.span Z).map (Ideal.Quotient.mk (Ideal.span {w}))).comap (Ideal.Quotient.mk (Ideal.span {w})) := h4
      rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, ← Ideal.span_union] at h5
    · rw [Ideal.span_le]
      exact Set.union_subset hZ (Set.singleton_subset_iff.mpr hw)
  rw [h3]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite
    (hZfin.union (Set.finite_singleton w))).trans ?_
  refine (Set.ncard_union_le _ _).trans ?_
  rw [Set.ncard_singleton]

private theorem regularityTools_isField_quotient {p : ℕ} (hp : p.Prime) {A : Type u} [CommRing A]
    [IsLocalRing A] (a : A) (hex : ¬ ∃ b : A, a - b ^ p ∈ maximalIdeal A) :
    IsField ((A ⧸ maximalIdeal A)[X] ⧸
      Ideal.span {X ^ p - C (Ideal.Quotient.mk (maximalIdeal A) a)}) := by
  have hirr : Irreducible (X ^ p - C (residue A a)) := by
    refine X_pow_sub_C_irreducible_of_prime hp (fun c hc => ?_)
    obtain ⟨b, rfl⟩ := residue_surjective c
    refine hex ⟨b, ?_⟩
    rw [← residue_eq_zero_iff, map_sub, map_pow, hc, sub_self]
  have hmax : (Ideal.span {X ^ p - C (residue A a)} : Ideal (ResidueField A)[X]).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hirr
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmax

theorem regularityTools_of_adjoinRoot {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [CharP A p] (a : A)
    [IsRegularLocalRing (AdjoinRoot (Polynomial.X ^ p - Polynomial.C a))] :
    IsRegularLocalRing A := by
  classical
  set f : A[X] := X ^ p - C a with hf
  have hp : p.Prime := Fact.out
  have hmon : f.Monic := monic_X_pow_sub_C a hp.ne_zero
  have : Module.Free A (AdjoinRoot f) := hmon.free_adjoinRoot
  have : Module.Finite A (AdjoinRoot f) := hmon.finite_adjoinRoot
  have hinj : Function.Injective (algebraMap A (AdjoinRoot f)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.of, RingHom.comp_apply, AdjoinRoot.mk_eq_zero] at hc
    refine hmon.not_dvd_of_natDegree_lt (C_ne_zero.mpr hc0) ?_ hc
    rw [natDegree_C, hf, natDegree_X_pow_sub_C]
    exact hp.pos
  have : IsLocalHom (algebraMap A (AdjoinRoot f)) :=
    RingHom.IsIntegral.isLocalHom (fun x => Algebra.IsIntegral.isIntegral x) hinj
  have hdim : ringKrullDim A = ringKrullDim (AdjoinRoot f) := ringKrullDim_eq_of_isIntegral hinj
  have : CharP (AdjoinRoot f) p := charP_of_injective_algebraMap hinj p
  have hroot : (AdjoinRoot.root f) ^ p = AdjoinRoot.of f a := by
    have h := AdjoinRoot.mk_self (f := f)
    rw [hf, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
    exact h
  have hfmap : f.map (Ideal.Quotient.mk (maximalIdeal A)) =
      X ^ p - C (Ideal.Quotient.mk (maximalIdeal A) a) := by
    rw [hf, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  let e := AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot (maximalIdeal A) f
  by_cases hex : ∃ b : A, a - b ^ p ∈ maximalIdeal A
  · obtain ⟨b, hb⟩ := hex
    set Y : AdjoinRoot f := AdjoinRoot.root f - AdjoinRoot.of f b with hY
    have hYp : Y ^ p = AdjoinRoot.of f (a - b ^ p) := by
      rw [hY, sub_pow_char, hroot, map_sub, map_pow]
    have hYm : Y ∈ maximalIdeal (AdjoinRoot f) := by
      refine (maximalIdeal.isMaximal _).isPrime.mem_of_pow_mem p ?_
      rw [hYp]
      exact map_nonunit (algebraMap A (AdjoinRoot f)) _ hb
    have hcomap : ∀ c : A, AdjoinRoot.of f c ∈ maximalIdeal (AdjoinRoot f) →
        c ∈ maximalIdeal A := fun c hc => by
      rw [← maximalIdeal_comap (algebraMap A (AdjoinRoot f))]
      exact hc
    have hsup : (maximalIdeal A).map (algebraMap A (AdjoinRoot f)) ⊔ Ideal.span {Y} =
        maximalIdeal (AdjoinRoot f) := by
      refine le_antisymm (sup_le (map_maximalIdeal_le _)
        ((Ideal.span_singleton_le_iff_mem _).mpr hYm)) ?_
      intro x hx
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
      obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := b) (p := g)
      have hg : AdjoinRoot.mk f g = AdjoinRoot.of f (g.eval b) + Y * AdjoinRoot.mk f q := by
        have h := congrArg (AdjoinRoot.mk f) hq
        rw [map_sub, map_mul, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C] at h
        rw [hY]
        linear_combination h
      have hev : g.eval b ∈ maximalIdeal A := by
        apply hcomap
        have : AdjoinRoot.of f (g.eval b) = AdjoinRoot.mk f g - Y * AdjoinRoot.mk f q := by
          rw [hg]; ring
        rw [this]
        exact sub_mem hx (Ideal.mul_mem_right _ _ hYm)
      rw [hg]
      exact Submodule.add_mem_sup (Ideal.mem_map_of_mem _ hev)
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self Y))
    have hYnot : Y ∉ (maximalIdeal A).map (algebraMap A (AdjoinRoot f)) := by
      intro h
      have h0 : Ideal.Quotient.mk ((maximalIdeal A).map (AdjoinRoot.of f))
          (AdjoinRoot.mk f (X - C b)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
        exact h
      have h1 := congrArg e h0
      rw [AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot_mk_of, map_zero,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hfmap, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C] at h1
      refine (monic_X_pow_sub_C _ hp.ne_zero).not_dvd_of_natDegree_lt (X_sub_C_ne_zero _) ?_ h1
      rw [natDegree_X_sub_C, natDegree_X_pow_sub_C]
      exact hp.one_lt
    obtain ⟨Z, hZfin, hZ, hcard, hgen⟩ := regularityTools_exists_gens Y hYm hsup hYnot
    have hev0 : f.eval₂ (Ideal.Quotient.mk (Ideal.span {a - b ^ p}))
        (Ideal.Quotient.mk (Ideal.span {a - b ^ p}) b) = 0 := by
      rw [hf, eval₂_sub, eval₂_X_pow, eval₂_C, ← map_pow, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨-1, by ring⟩
    let ψ := AdjoinRoot.lift (Ideal.Quotient.mk (Ideal.span {a - b ^ p}))
      (Ideal.Quotient.mk (Ideal.span {a - b ^ p}) b) hev0
    have hψ : ∀ c, ψ (algebraMap A (AdjoinRoot f) c) = Ideal.Quotient.mk _ c := fun c => by
      rw [AdjoinRoot.algebraMap_eq]
      exact AdjoinRoot.lift_of hev0
    have hψY : ψ Y = 0 := by
      rw [hY, map_sub, AdjoinRoot.lift_root, AdjoinRoot.lift_of, sub_self]
    have hle := regularityTools_spanFinrank_le_of_retraction (a - b ^ p) hb ψ hψ Y hψY Z hZfin hZ
      hgen
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [hdim, ← (isRegularLocalRing_iff (AdjoinRoot f)).mp inferInstance]
    exact_mod_cast hle.trans hcard
  · have hfield : IsField (AdjoinRoot f ⧸ (maximalIdeal A).map (AdjoinRoot.of f)) :=
      MulEquiv.isField (by rw [hfmap]; exact regularityTools_isField_quotient hp a hex)
        e.toMulEquiv
    have hImax : ((maximalIdeal A).map (algebraMap A (AdjoinRoot f))).IsMaximal := by
      rw [AdjoinRoot.algebraMap_eq]
      exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr hfield
    have hm := IsLocalRing.eq_maximalIdeal hImax
    exact (BlowUp.isRegularLocalRing_iff_of_flat_map_maximalIdeal hm).mpr inferInstance

end Excellent

end LargeCharacteristic

end
