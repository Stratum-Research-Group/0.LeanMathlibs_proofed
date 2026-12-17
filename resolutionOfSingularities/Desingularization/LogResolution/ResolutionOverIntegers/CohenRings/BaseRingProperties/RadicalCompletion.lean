import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.CompletionRingHomUniqueness
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.CompletionSeparability
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison IsLocalRing
universe u

theorem isRadical_map_ker_localCompletion {R R' : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing R'] [IsLocalRing R']
    [IsNoetherianRing R'] (g : R →+* R') [IsLocalHom g] (hg : Function.Surjective g) (hr : IsReduced (CohenStructureAndGRings.LocalCompletion R')) :
    ((RingHom.ker g).map (algebraMap R (CohenStructureAndGRings.LocalCompletion R))).IsRadical := by
  have c := isCompletionOf_localCompletion R
  have c' := isCompletionOf_localCompletion R'
  have := c.noeth
  have := c'.ff
  set J := (RingHom.ker g).map (algebraMap R (CohenStructureAndGRings.LocalCompletion R)) with hJ
  have hc : (localCompletionMap g).comp (algebraMap R _) = (algebraMap R' _).comp g := RingHom.ext (localCompletionMap_algebraMap g)
  have hm : (maximalIdeal R).map g = maximalIdeal R' := IsLocalRing.map_maximalIdeal_of_surjective g hg
  have hker : RingHom.ker (localCompletionMap g) = J := by
    refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun r hr => by
      rw [Ideal.mem_comap, RingHom.mem_ker, localCompletionMap_algebraMap, RingHom.mem_ker.1 hr, map_zero])
    have hJm : J ≤ maximalIdeal _ := c.maxl ▸ Ideal.map_mono (le_maximalIdeal (RingHom.ker_ne_top g))
    have hne : J ≠ ⊤ := fun h => (maximalIdeal.isMaximal _).ne_top (top_le_iff.1 (h ▸ hJm))
    have : Nontrivial (CohenStructureAndGRings.LocalCompletion R ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hne
    have : IsLocalRing (CohenStructureAndGRings.LocalCompletion R ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (CohenStructureAndGRings.LocalCompletion R ⧸ J)) (maximalIdeal.isMaximal _).ne_top
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot, ← hK, Ideal.mem_iInf]
    intro m
    have hmq : ((maximalIdeal R ^ m).map (algebraMap R (CohenStructureAndGRings.LocalCompletion R))).map (Ideal.Quotient.mk J) =
        maximalIdeal (CohenStructureAndGRings.LocalCompletion R ⧸ J) ^ m := by
      rw [Ideal.map_pow, Ideal.map_pow, c.maxl, IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
    obtain ⟨r, hr⟩ := exists_sub_mem_map_maximalIdeal_pow c m x
    have h1 := Ideal.mem_map_of_mem (localCompletionMap g) hr
    rw [Ideal.map_map, hc, ← Ideal.map_map, map_sub, RingHom.mem_ker.1 hx, zero_sub, neg_mem_iff, localCompletionMap_algebraMap] at h1
    have h2 : g r ∈ (maximalIdeal R ^ m).map g := by
      have := Ideal.mem_comap.2 h1
      rwa [Ideal.comap_map_eq_self_of_faithfullyFlat] at this
    obtain ⟨r', hr', e⟩ := (Ideal.mem_map_iff_of_surjective g hg).1 h2
    have h3 : algebraMap R (CohenStructureAndGRings.LocalCompletion R) (r - r') ∈ J := Ideal.mem_map_of_mem _ (by rw [RingHom.mem_ker, map_sub, e, sub_self])
    have h4 : x = (x - algebraMap R _ r + algebraMap R _ r') + algebraMap R (CohenStructureAndGRings.LocalCompletion R) (r - r') := by rw [map_sub]; ring
    rw [h4, map_add, Ideal.Quotient.eq_zero_iff_mem.2 h3, add_zero, ← hmq]
    exact Ideal.mem_map_of_mem _ (add_mem hr (Ideal.mem_map_of_mem _ hr'))
  rw [← hker]
  intro x ⟨k, hk⟩
  rw [RingHom.mem_ker, map_pow] at hk
  exact IsNilpotent.eq_zero ⟨k, hk⟩

theorem isRadical_map_localCompletion {k R₁ R : Type u} [CommRing k] (hrc : ReducedCompletion k) [CommRing R₁] [IsNoetherianRing R₁] [Algebra k R₁]
    [Algebra.FiniteType k R₁] (q : Ideal R₁) [q.IsPrime] [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra R₁ R]
    [IsLocalization.AtPrime R q] (P : Ideal R) [hP : P.IsPrime] : (P.map (algebraMap R (CohenStructureAndGRings.LocalCompletion R))).IsRadical := by
  let P₁ := P.comap (algebraMap R₁ R)
  have hP₁ : P₁.IsPrime := Ideal.comap_isPrime _ P
  have hle : P₁ ≤ q := fun a ha => (IsLocalization.AtPrime.to_map_mem_maximal_iff R q a).1 (le_maximalIdeal hP.ne_top ha)
  let Q := q.map (Ideal.Quotient.mk P₁)
  have hQ : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hQq : ∀ a, Ideal.Quotient.mk P₁ a ∈ Q ↔ a ∈ q := fun a => by
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 hle]
  let R' := Localization.AtPrime Q
  let f : R₁ →+* R' := (algebraMap (R₁ ⧸ P₁) R').comp (Ideal.Quotient.mk P₁)
  have hu : ∀ y : q.primeCompl, IsUnit (f y) := fun y =>
    (IsLocalization.AtPrime.isUnit_to_map_iff R' Q _).2 fun h => y.2 ((hQq _).1 h)
  let g : R →+* R' := IsLocalization.lift (M := q.primeCompl) hu
  have hgf : ∀ a, g (algebraMap R₁ R a) = f a := IsLocalization.lift_eq hu
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj Q.primeCompl y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s, hs⟩ := s
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hs' : s ∈ q.primeCompl := fun h => hs ((hQq _).2 h)
    refine ⟨IsLocalization.mk' R a ⟨s, hs'⟩, (hu ⟨s, hs'⟩).mul_right_cancel ?_⟩
    rw [← hgf, ← map_mul, IsLocalization.mk'_spec, hgf, hgf]; exact h.symm
  have hinj : Function.Injective (algebraMap (R₁ ⧸ P₁) R') := IsLocalization.injective R' Q.primeCompl_le_nonZeroDivisors
  have hker : RingHom.ker g = P := by
    ext x
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj q.primeCompl x
    have h' : x * algebraMap R₁ R s = algebraMap R₁ R a := h
    have e : g x * f s = f a := by rw [← hgf, ← hgf, ← map_mul, h']
    have hf0 : f a = 0 ↔ a ∈ P₁ := (map_eq_zero_iff _ hinj).trans Ideal.Quotient.eq_zero_iff_mem
    rw [RingHom.mem_ker, ← (hu s).mul_left_eq_zero, e, hf0, Ideal.mem_comap, ← h',
      Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units R s)]
  have : IsLocalHom g := IsLocalHom.of_surjective g hg
  have : IsDomain R' := IsLocalization.isDomain_localization Q.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing R' := IsLocalization.isNoetherianRing Q.primeCompl R' inferInstance
  rw [← hker]
  exact isRadical_map_ker_localCompletion g hg (hrc (R₁ ⧸ P₁) Q inferInstance)

theorem isRadical_map_of_faithfullyFlat {R R' A₀ A' : Type u} [CommRing R] [CommRing R'] [CommRing A₀] [CommRing A'] [Algebra R R'] [Algebra R A₀]
    [Algebra R' A'] [Algebra A₀ A'] [Module.FaithfullyFlat R' A']
    (hsq : (algebraMap A₀ A').comp (algebraMap R A₀) = (algebraMap R' A').comp (algebraMap R R'))
    (hb : Function.Bijective (algebraMap A₀ A')) (P : Ideal R) (h : (P.map (algebraMap R A₀)).IsRadical) :
    (P.map (algebraMap R R')).IsRadical := by
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := A') (P.map (algebraMap R R')), Ideal.map_map, ← hsq, ← Ideal.map_map]
  refine Ideal.IsRadical.comap _ ?_
  intro x ⟨k, hk⟩
  obtain ⟨x, rfl⟩ := hb.2 x
  rw [← map_pow, ← Ideal.mem_comap, Ideal.comap_map_of_bijective _ hb] at hk
  exact Ideal.mem_map_of_mem _ (h ⟨k, hk⟩)

theorem eq_of_comap_span_eq {R R' : Type u} [CommRing R] [CommRing R'] [IsRegularLocalRing R'] (ρ : R →+* R') (π : R) {s : ℕ}
    (x : Fin s → R') (hx : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x) (hπ : ∀ l, ρ π ∈ Ideal.span {x l})
    (hI : ∀ P Q : Ideal R', P.IsPrime → Q.IsPrime → ρ π ∈ P → P.comap ρ = Q.comap ρ → P = Q) (l l' : Fin s)
    (h : (Ideal.span {x l}).comap ρ = (Ideal.span {x l'}).comap ρ) : l = l' := by
  have pr : ∀ l, (Ideal.span {x l}).IsPrime := fun l =>
    (Ideal.span_singleton_prime (FaithfullyFlatRegularParameters.prime_of_isPartOfRegularSystemOfParameters x hx l).ne_zero).2 (FaithfullyFlatRegularParameters.prime_of_isPartOfRegularSystemOfParameters x hx l)
  have e := hI _ _ (pr l) (pr l') (hπ l) h
  obtain ⟨hm, hli⟩ := hx
  by_contra hne
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (e.le (Ideal.mem_span_singleton_self (x l)))
  refine hli.notMem_span_image (s := {l'}) (x := l) hne ?_
  rw [Set.image_singleton]
  refine Submodule.mem_span_singleton.2 ⟨residue R' c, ?_⟩
  have : (⟨x l, hm l⟩ : maximalIdeal R') = c • ⟨x l', hm l'⟩ := Subtype.ext hc.symm
  simp only [this, map_smul]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.CompletionSeparability
