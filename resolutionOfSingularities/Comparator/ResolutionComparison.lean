/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjectures.Wikipedia.ResolutionOfSingularities

/-!
# Comparing formulations of resolution of singularities

The input gives a proper morphism from a regular integral scheme that is an isomorphism over the
regular locus. The target is `Scheme.HasResolution` from Formal Conjectures. The final two theorems
give the implications over perfect fields and over infinite perfect fields, respectively.

The local algebra argument relates regularity to smoothness over a perfect field via the Jacobian
criterion. The proofs of the regular-local-domain lemma and the affine smoothness criterion adapt
arguments in the [resolution sources](https://github.com/CBirkbeck/resolutionOfSingularities/tree/6e533b98c356d80284398dce6969f6c727f4b9de):
`Desingularization/KummerCovers/RegularLocalRingDomain.lean` and
`Desingularization/FunctorialResolution/SmoothnessOfRegularAlgebras/OverPerfectFields.lean`.
For the geometric criterion see [Stacks Project, Tag 0B8X](https://stacks.math.columbia.edu/tag/0B8X).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
universe u

namespace Desingularization

/-- A proper resolution by an integral regular scheme, isomorphic over the regular locus. -/
def HasResolutionOverRegularLocus (X : Scheme.{u}) : Prop :=
  ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
    IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
    (U : Set X).Nonempty ∧ IsIso (π ∣_ U) ∧
    ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)

/-- Every integral separated variety over a perfect field of positive characteristic admits
a resolution over its regular locus. -/
def ResolutionOverPerfectField : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    HasResolutionOverRegularLocus X

/-- Resolution over the regular locus for infinite perfect fields of positive characteristic. -/
def ResolutionOverInfinitePerfectField : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Infinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    HasResolutionOverRegularLocus X

end Desingularization

namespace AlgebraicGeometry.ResolutionComparison

open IsLocalRing Pointwise TensorProduct KaehlerDifferential

/-- A positive-dimensional local ring has a cotangent direction outside its minimal primes. -/
private theorem exists_parameter_avoiding_minimalPrimes (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hd : 0 < ringKrullDim R) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ p ∈ minimalPrimes R, x ∉ p := by
  classical
  -- Apply prime avoidance to the minimal primes together with the square of the maximal ideal.
  let s := insert (maximalIdeal R ^ 2) (minimalPrimes R)
  have hs := (minimalPrimes.finite_of_isNoetherianRing R).insert (maximalIdeal R ^ 2)
  have hnot : ¬ (maximalIdeal R : Set R) ⊆ ⋃ i ∈ s, ((id i : Ideal R) : Set R) := by
    rintro h
    obtain ⟨i, hi, hle⟩ := (Ideal.subset_union_prime_finite hs (f := id) (maximalIdeal R ^ 2)
      (maximalIdeal R ^ 2) fun i hi hne _ ↦ ((Set.mem_insert_iff.mp hi).resolve_left hne).1.1).mp h
    rcases Set.mem_insert_iff.mp hi with rfl | hi
    · exact (maximalIdeal_sq_lt_of_ringKrullDim_ne_zero hd.ne').not_ge hle
    · have heq : i = maximalIdeal R := le_antisymm (le_maximalIdeal hi.1.1.ne_top) hle
      rw [← maximalIdeal_height_eq_ringKrullDim, Ideal.height_eq_zero_iff.mpr (heq ▸ hi)] at hd
      exact hd.false
  obtain ⟨x, hxm, hx⟩ := Set.not_subset.mp hnot
  refine ⟨x, hxm, fun hx2 ↦ hx (Set.mem_biUnion (Set.mem_insert _ _) hx2), ?_⟩
  exact fun p hp hxp ↦ hx (Set.mem_biUnion (Set.mem_insert_of_mem _ hp) hxp)

private theorem isDomain_of_generators (n : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (g : Fin n → R),
      Ideal.span (Set.range g) = maximalIdeal R → (n : WithBot ℕ∞) ≤ ringKrullDim R →
      IsDomain R := by
  induction n with
  | zero =>
    intro R _ _ _ g hg _
    have : maximalIdeal R = ⊥ := by simpa [Set.range_eq_empty] using hg.symm
    exact (isField_iff_maximalIdeal_eq.mpr this).isDomain
  | succ n ih =>
    intro R _ _ _ g hg hd
    classical
    have hpos : 0 < ringKrullDim R := lt_of_lt_of_le (by exact_mod_cast n.succ_pos) hd
    obtain ⟨x, hxm, hx2, hxmin⟩ := exists_parameter_avoiding_minimalPrimes R hpos
    -- In an expression for x in the generators, at least one coefficient is a unit.
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (hg ▸ hxm)
    obtain ⟨j, hj⟩ : ∃ j, IsUnit (c j) := by
      by_contra! h
      apply hx2
      rw [← hc, pow_two]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul ((mem_maximalIdeal _).mpr (h i))
        (hg ▸ Ideal.subset_span ⟨i, rfl⟩)
    let I : Ideal R := Ideal.span {x}
    have hIm : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr hxm
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hIm)
    let q := Ideal.Quotient.mk I
    have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
    let g' : Fin n → R ⧸ I := fun i ↦ q (g (j.succAbove i))
    -- Modulo x, the relation expresses the j-th generator in terms of the other n.
    have hg' : Ideal.span (Set.range g') = maximalIdeal (R ⧸ I) := by
      rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective, ← hg,
        Ideal.map_span, ← Set.range_comp]
      refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.mpr ?_)
      · rintro _ ⟨i, rfl⟩
        exact ⟨j.succAbove i, rfl⟩
      · rintro _ ⟨i, rfl⟩
        change q (g i) ∈ _
        obtain rfl | hne := eq_or_ne i j
        · apply (Ideal.unit_mul_mem_iff_mem _ (hj.map q)).mp
          have hqx : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
          rw [← hc, Fin.sum_univ_succAbove _ i] at hqx
          simp only [smul_eq_mul, map_add, map_mul, map_sum] at hqx
          rw [eq_neg_of_add_eq_zero_left hqx]
          exact (Ideal.neg_mem_iff _).mpr (Ideal.sum_mem _ fun k _ ↦
            Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
          exact Ideal.subset_span ⟨k, rfl⟩
    have hd' : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := by
      apply ENat.WithBot.add_le_add_one_right_iff.mp
      rw [← Nat.cast_succ]
      apply hd.trans
      rw [← maximalIdeal_height_eq_ringKrullDim]
      exact Ideal.height_le_ringKrullDim_quotient_add_one hxm
    have := ih (R ⧸ I) g' hg' hd'
    have : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
    -- A minimal prime below (x) satisfies p = x p, since x lies outside p. Nakayama gives p = 0.
    obtain ⟨p, hp, hpI⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := I) bot_le
    have hp0 : p = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) p
        (IsNoetherian.noetherian _) _ (maximalIdeal_le_jacobson ⊥)
      intro y hy
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (hpI hy)
      exact Ideal.mul_mem_mul hxm ((hp.1.1.mem_or_mem hy).resolve_left (hxmin p hp))
    have : (⊥ : Ideal R).IsPrime := hp0 ▸ hp.1.1
    exact IsDomain.of_bot_isPrime R

private theorem regularLocalRing_isDomain (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R := by
  classical
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  let g : Fin s.card → R := Subtype.val ∘ s.equivFin.symm
  apply isDomain_of_generators s.card R g
  · have hrange : Set.range g = (s : Set R) := by
      simp only [g, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
      exact Subtype.range_val
    simpa only [hrange] using hspan
  · rw [hs]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal.le

/-- If the kernel is in the square of the maximal ideal, lifting minimal generators from the
regular quotient proves regularity of the source. -/
private theorem regular_of_ker_le_sq {P S : Type u} [CommRing P] [IsLocalRing P]
    [IsNoetherianRing P] [CommRing S] [IsRegularLocalRing S] (f : P →+* S)
    (hf : Function.Surjective f) (hker : RingHom.ker f ≤ maximalIdeal P ^ 2) :
    IsRegularLocalRing P := by
  classical
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal S)).exists_span_finset_card_eq_spanFinrank
  let t := s.image (Function.surjInv hf)
  have hmap : (Ideal.span (t : Set P)).map f = maximalIdeal S := by
    simpa [Ideal.map_span, t, Set.image_image, Function.surjInv_eq hf] using hspan
  let := hf.isLocalHom
  have hsup : Ideal.span (t : Set P) ⊔ RingHom.ker f = maximalIdeal P := by
    rw [RingHom.ker_eq_comap_bot, ← Ideal.comap_map_of_surjective f hf, hmap, maximalIdeal_comap]
  have hmt : maximalIdeal P ≤ Ideal.span (t : Set P) := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson ⊥)
    rw [Ideal.smul_eq_mul, ← sq]
    exact hsup.ge.trans (sup_le_sup_left hker _)
  have heq : maximalIdeal P = Ideal.span (t : Set P) := le_antisymm hmt (hsup ▸ le_sup_left)
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  calc
    _ ≤ ((maximalIdeal S).spanFinrank : WithBot ℕ∞) := by
      exact_mod_cast (show (maximalIdeal P).spanFinrank ≤ (maximalIdeal S).spanFinrank by
        rw [heq, ← hs]
        calc
          _ ≤ t.card := by
            simpa using Submodule.spanFinrank_span_le_ncard_of_finite (R := P) t.finite_toSet
          _ ≤ _ := Finset.card_image_le)
    _ = _ := IsRegularLocalRing.spanFinrank_maximalIdeal
    _ ≤ _ := ringKrullDim_le_of_surjective f hf

private theorem ker_inf_maximalIdeal_sq_le {P S : Type u} [CommRing P] [IsLocalRing P]
    [IsNoetherianRing P] [CommRing S] [IsRegularLocalRing S] (f : P →+* S)
    (hf : Function.Surjective f) :
    RingHom.ker f ⊓ maximalIdeal P ^ 2 ≤ maximalIdeal P * RingHom.ker f := by
  classical
  let K := RingHom.ker f
  rintro x ⟨hxK, hx2⟩
  by_contra hx
  -- Modulo mK, choose a hyperplane complementary to the line generated by x.
  let C : Set (Ideal P) := {J | maximalIdeal P * K ≤ J ∧ J ≤ K ∧ x ∉ J}
  obtain ⟨J, ⟨hmK, hJK, hxJ⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : _root_.IsNoetherian P P) C ⟨_, le_rfl, Ideal.mul_le_right, hx⟩
  have hK : K ≤ J ⊔ maximalIdeal P ^ 2 := by
    intro y hy
    by_cases hyJ : y ∈ J
    · exact Ideal.mem_sup_left hyJ
    have H : x ∈ J ⊔ Ideal.span {y} := by
      by_contra h
      apply hmax _ (show J ⊔ Ideal.span {y} ∈ C from
        ⟨hmK.trans le_sup_left, sup_le hJK ((Ideal.span_singleton_le_iff_mem _).mpr hy), h⟩)
      exact lt_of_le_of_ne le_sup_left fun e ↦
        hyJ (e ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self y))
    obtain ⟨j, hj, z, hz, hjz⟩ := Submodule.mem_sup.mp H
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have ha : IsUnit a := by
      by_contra h
      exact hxJ (hjz ▸ J.add_mem hj (hmK (Ideal.mul_mem_mul ((mem_maximalIdeal a).mpr h) hy)))
    have hay : a * y ∈ J ⊔ maximalIdeal P ^ 2 := by
      rw [eq_sub_of_add_eq' hjz]
      exact sub_mem (Ideal.mem_sup_right hx2) (Ideal.mem_sup_left hj)
    exact (Ideal.unit_mul_mem_iff_mem _ ha).mp hay
  let q := Ideal.Quotient.mk J
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : Nontrivial (P ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (RingHom.ker_ne_top f) hJK)
  have : IsLocalRing (P ⧸ J) := IsLocalRing.of_surjective' q hq
  let g := Ideal.Quotient.lift J f (fun _ hy ↦ RingHom.mem_ker.mp (hJK hy))
  have hg : Function.Surjective g := Ideal.Quotient.lift_surjective_of_surjective _ _ hf
  have hreg : IsRegularLocalRing (P ⧸ J) := by
    apply regular_of_ker_le_sq g hg
    rw [show RingHom.ker g = K.map q from Ideal.ker_quotient_lift ..]
    calc K.map q ≤ Ideal.map q (J ⊔ maximalIdeal P ^ 2) := Ideal.map_mono hK
         _ = maximalIdeal (P ⧸ J) ^ 2 := by
           rw [Ideal.map_sup, Ideal.map_pow, map_maximalIdeal_of_surjective q hq]
           simp [q]
  -- The image of x in the regular ring P/J has square zero.
  have := regularLocalRing_isDomain (P ⧸ J)
  apply hxJ
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply eq_zero_of_pow_eq_zero (n := 2)
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, pow_two]
  exact hmK (Ideal.mul_mem_mul (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top f) hxK) hxK)

/-- The conormal map at the residue field is injective for a regular local quotient. -/
private theorem cotangentComplexBaseChange_injective (k P S : Type u) [Field k] [CommRing P]
    [IsLocalRing P] [IsNoetherianRing P] [CommRing S] [IsRegularLocalRing S]
    [Algebra k P] [Algebra k S] [Algebra P S]
    [IsScalarTower k P S] [Algebra.FormallySmooth k P] [Algebra.FormallySmooth k (ResidueField S)]
    (h₁ : Function.Surjective (algebraMap P S)) :
    Function.Injective (cotangentComplexBaseChange k S P (ResidueField S)) := by
  have hκ : Function.Surjective (algebraMap P (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq P S (ResidueField S)]
    exact residue_surjective.comp h₁
  have hker := IsLocalRing.ker_eq_maximalIdeal (algebraMap P (ResidueField S)) hκ
  let I := RingHom.ker (algebraMap P S)
  let κ := ResidueField S
  have hpure : Function.Surjective (fun i : I ↦ (1 : κ) ⊗ₜ[P] i) := by
    have hs : Function.Surjective (Algebra.linearMap P κ) := hκ
    simpa [Function.comp_def, TensorProduct.lid_symm_apply] using
      (LinearMap.rTensor_surjective I hs).comp (TensorProduct.lid P I).symm.surjective
  let t := TensorProduct.mk P κ I 1
  have hkill : maximalIdeal P • (⊤ : Submodule P I) ≤ LinearMap.ker t := by
    refine Submodule.smul_le.mpr fun a ha i _ ↦ ?_
    have ha0 : algebraMap P κ a = 0 := (hker.symm ▸ ha : a ∈ RingHom.ker (algebraMap P κ))
    change (1 : κ) ⊗ₜ[P] (a • i) = 0
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ha0, TensorProduct.zero_tmul]
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨i, rfl⟩ := hpure x
  rw [cotangentComplexBaseChange_tmul, one_smul, kerToTensor_apply] at hx
  have hiκ : (i : P) ∈ RingHom.ker (algebraMap P (ResidueField S)) := by
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply P S (ResidueField S),
      RingHom.mem_ker.mp i.2, map_zero]
  have h0 : (RingHom.ker (algebraMap P (ResidueField S))).toCotangent ⟨i, hiκ⟩ = 0 := by
    apply (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff (R := k) hκ).mpr inferInstance
    rw [kerCotangentToTensor_toCotangent, map_zero]
    exact hx
  have hm2 : (i : P) ∈ maximalIdeal P ^ 2 := hker ▸ (Ideal.toCotangent_eq_zero _ _).mp h0
  apply hkill
  exact (Submodule.mem_smul_top_iff _ _ i).mpr
    (ker_inf_maximalIdeal_sq_le (algebraMap P S) h₁ ⟨i.2, hm2⟩)

/-- Apply the local Jacobian criterion to a presentation by a localized polynomial ring. -/
private theorem formallySmooth_localization_of_regular (k A : Type u) [Field k] [PerfectField k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (p : Ideal A) [p.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime p)] :
    Algebra.FormallySmooth k (Localization.AtPrime p) := by
  obtain ⟨n, f₀, hf₀⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType k A)
  let q : Ideal (MvPolynomial (Fin n) k) := p.comap f₀
  let fP := Localization.localAlgHom q p f₀ rfl
  have hf₁ : Function.Surjective fP := RingHom.surjective_localRingHom_of_surjective _ hf₀ p
  algebraize [fP.toRingHom]
  have : IsScalarTower k (Localization.AtPrime q) (Localization.AtPrime p) :=
    .of_algebraMap_eq' fP.comp_algebraMap.symm
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) (Localization.AtPrime q) :=
    .of_isLocalization q.primeCompl
  have : Algebra.FormallySmooth k (Localization.AtPrime q) := .comp _ (MvPolynomial (Fin n) k) _
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k)
    (Localization.AtPrime q)
  have : Module.Free (Localization.AtPrime q) Ω[Localization.AtPrime q⁄k] := .of_equiv e
  have : Module.Finite (Localization.AtPrime q) Ω[Localization.AtPrime q⁄k] := .equiv e
  have : Algebra.EssFiniteType k (ResidueField (Localization.AtPrime p)) :=
    .comp k (Localization.AtPrime p) _
  exact (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField
    (Localization.AtPrime q) hf₁ (IsNoetherian.noetherian _)).mpr
    (cotangentComplexBaseChange_injective k
      (Localization.AtPrime q) (Localization.AtPrime p) hf₁)

/-- Check smoothness on affine opens using the regularity of their localizations. -/
private theorem smooth_of_regular_stalks {k : Type u} [Field k] [PerfectField k]
    {W : Scheme.{u}} (g : W ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    (hreg : ∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) : Smooth g := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← top_le_iff]
  intro w _
  let U : (Spec (.of k)).Opens := ⊤
  have hU : IsAffineOpen U := isAffineOpen_top _
  obtain ⟨_, ⟨V, hV, rfl⟩, hw, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  have hVU : V ≤ g ⁻¹ᵁ U := by simp [U]
  have := g.finitePresentation_appLE hU hV hVU
  algebraize [(g.appLE U V hVU).hom]
  rw [Scheme.Hom.mem_smoothLocus, formallySmooth_stalkMap_iff U hU V hV hVU hw]
  let e : Γ(Spec (.of k), U) ≃+* k := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let := (MulEquiv.isField (Field.toIsField k) e.toMulEquiv).toField
  have : PerfectField Γ(Spec (.of k), U) := PerfectField.of_ringEquiv e.symm
  let v : V := ⟨w, hw⟩
  let := TopCat.Presheaf.algebra_section_stalk W.presheaf v
  have := hV.isLocalization_stalk v
  let p := (hV.primeIdealOf v).asIdeal
  let e' := IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (W.presheaf.stalk v.1)
  have := hreg v.1
  have : IsRegularLocalRing (Localization.AtPrime p) :=
    IsRegularLocalRing.of_ringEquiv e'.symm.toRingEquiv
  exact formallySmooth_localization_of_regular _ _ p

end AlgebraicGeometry.ResolutionComparison

namespace AlgebraicGeometry

open Desingularization

/-- An isomorphism over the regular locus supplies the dense opens for birationality. -/
private theorem hasResolution_of_resolutionOverRegularLocus {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [IsIntegral X] (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    (h : HasResolutionOverRegularLocus X) : Scheme.HasResolution sX := by
  obtain ⟨W, π, U, hW, hreg, hπ, hU, hiso, _⟩ := h
  refine ⟨W, π, hW, hπ, ResolutionComparison.smooth_of_regular_stalks (π ≫ sX) hreg, ?_⟩
  refine ⟨⟨π ⁻¹ᵁ U, ?_, U, U.isOpen.dense hU, asIso (π ∣_ U)⟩, ?_⟩
  · apply (π ⁻¹ᵁ U).isOpen.dense
    obtain ⟨x, hx⟩ := hU
    let w := inv (π ∣_ U) ⟨x, hx⟩
    exact ⟨w.1, w.2⟩
  · simp [Scheme.PartialIso.IsOver]

/-- Resolution over the regular locus implies the Formal Conjectures statement in positive
characteristic over every perfect field. -/
theorem resolution_of_singularities_of_resolutionOverPerfectField
    (h : ResolutionOverPerfectField.{u})
    (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX] :
    Scheme.HasResolution sX :=
  hasResolution_of_resolutionOverRegularLocus sX (h k p X sX)

/-- The infinite-field hypothesis gives the same conclusion for infinite perfect fields. -/
theorem resolution_of_singularities_of_resolutionOverInfinitePerfectField
    (h : ResolutionOverInfinitePerfectField.{u})
    (k : Type u) [Field k] [PerfectField k] [Infinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX] :
    Scheme.HasResolution sX :=
  hasResolution_of_resolutionOverRegularLocus sX (h k p X sX)

end AlgebraicGeometry
