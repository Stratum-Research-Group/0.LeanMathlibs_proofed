import LargeCharacteristic.BlowUpElementaryFacts

universe u

open CategoryTheory AlgebraicGeometry

namespace LargeCharacteristic

theorem resolutionConclusion_of_isRegularScheme {X : Scheme.{u}} (hX : IsRegularScheme X) :
    ResolutionConclusion (⊤ : X.IdealSheafData) (𝟙 X) ⊤ := by
  refine ⟨isBlowUp_top_id X, ?_, hX, inferInstance, ?_, inferInstance,
    fun x => ⟨fun _ => hX x, fun _ => trivial⟩, fun w => ⟨hX w, ?_⟩⟩
  · rw [Scheme.IdealSheafData.support_top]
    intro x hx
    exact absurd hx (by simp)
  · simp
  · have hreg := hX w
    have hfg : (IsLocalRing.maximalIdeal (X.presheaf.stalk w)).FG := IsNoetherian.noetherian _
    obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
    refine ⟨s.card, fun i => (s.equivFin.symm i : X.presheaf.stalk w), ∅, ?_, ?_, ?_⟩
    · rw [← hspan]
      congr 1
      ext a
      refine ⟨?_, fun ha => ⟨s.equivFin ⟨a, ha⟩, by simp⟩⟩
      rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).2
    · rw [hcard]
      exact ((isRegularLocalRing_iff _).1 hreg).symm
    · intro w' h
      simp

namespace PlaneOrigin

variable (k : Type u) [Field k]

noncomputable abbrev originPrime : Ideal (MvPolynomial (Fin 2) k) :=
  RingHom.ker (MvPolynomial.eval (0 : Fin 2 → k))

instance : (originPrime k).IsPrime :=
  RingHom.ker_isPrime _

noncomputable def idealSheaf : (Spec (CommRingCat.of (MvPolynomial (Fin 2) k))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span
    {(Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 2) k))).inv.hom (MvPolynomial.X 0),
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 2) k))).inv.hom (MvPolynomial.X 1)})

theorem span_pair_ne_span_singleton {A : Type*} [CommRing A] [IsLocalRing A] {x y g : A}
    (hx : x ∉ Ideal.span {y}) (hy : y ∉ Ideal.span {x}) :
    Ideal.span {x, y} ≠ Ideal.span {g} := by
  intro h
  have hxg : x ∈ Ideal.span {g} := h ▸ Ideal.subset_span (by simp)
  have hyg : y ∈ Ideal.span {g} := h ▸ Ideal.subset_span (by simp)
  have hg : g ∈ Ideal.span {x, y} := h ▸ Ideal.mem_span_singleton_self g
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hxg
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hyg
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hg
  by_cases hu : IsUnit a
  · apply hy
    obtain ⟨u, rfl⟩ := hu
    rw [Ideal.mem_span_singleton']
    refine ⟨b * ↑u⁻¹, ?_⟩
    calc b * ↑u⁻¹ * x = b * ↑u⁻¹ * (↑u * g) := by rw [ha]
      _ = b * g := by rw [mul_assoc, ← mul_assoc (↑u⁻¹ : A), Units.inv_mul, one_mul]
      _ = y := hb
  · apply hx
    have hca : c * a ∈ IsLocalRing.maximalIdeal A :=
      Ideal.mul_mem_left _ c ((IsLocalRing.mem_maximalIdeal a).2 hu)
    obtain ⟨v, hv⟩ :=
      IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ((IsLocalRing.mem_maximalIdeal _).1 hca)
    have e : (1 - c * a) * x = a * d * y := by
      linear_combination (-1 : A) * ha + (-a) * hcd
    rw [Ideal.mem_span_singleton']
    refine ⟨↑v⁻¹ * (a * d), ?_⟩
    calc ↑v⁻¹ * (a * d) * y = ↑v⁻¹ * ((1 - c * a) * x) := by rw [e, mul_assoc]
      _ = x := by rw [← hv, ← mul_assoc, Units.inv_mul, one_mul]

theorem algebraMap_X_notMem_span (i j : Fin 2) (hij : i ≠ j) :
    algebraMap (MvPolynomial (Fin 2) k) (Localization.AtPrime (originPrime k)) (MvPolynomial.X i) ∉
      Ideal.span {(algebraMap (MvPolynomial (Fin 2) k) (Localization.AtPrime (originPrime k))
        (MvPolynomial.X j))} := by
  intro h
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (originPrime k).primeCompl r
  dsimp only at hr
  have e : algebraMap (MvPolynomial (Fin 2) k) (Localization.AtPrime (originPrime k)) (MvPolynomial.X i * (s : MvPolynomial (Fin 2) k)) =
      algebraMap (MvPolynomial (Fin 2) k) (Localization.AtPrime (originPrime k)) (f * MvPolynomial.X j) := by
    rw [map_mul, map_mul, ← hr]
    linear_combination (algebraMap (MvPolynomial (Fin 2) k) (Localization.AtPrime (originPrime k)) (MvPolynomial.X j)) *
      IsLocalization.mk'_spec (Localization.AtPrime (originPrime k)) f s
  obtain ⟨t, ht⟩ :=
    (IsLocalization.eq_iff_exists (originPrime k).primeCompl (Localization.AtPrime (originPrime k))).1 e
  let φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval fun l => if l = j then 0 else Polynomial.X
  have hψ : (Polynomial.evalRingHom (0 : k)).comp (φ : MvPolynomial (Fin 2) k →+* Polynomial k) =
      MvPolynomial.eval 0 := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ]
    · intro l
      by_cases hl : l = j <;> simp [φ, hl]
  have key : ∀ q : MvPolynomial (Fin 2) k, q ∉ originPrime k → φ q ≠ 0 := by
    intro q hq h0
    apply hq
    rw [RingHom.mem_ker, ← RingHom.congr_fun hψ q]
    simp [h0]
  have hφ := congrArg φ ht
  rw [map_mul, map_mul, map_mul, map_mul] at hφ
  have hi : φ (MvPolynomial.X i) = Polynomial.X := by simp [φ, hij]
  have hj : φ (MvPolynomial.X j) = 0 := by simp [φ]
  rw [hi, hj, mul_zero, mul_zero] at hφ
  exact mul_ne_zero (key t t.2) (mul_ne_zero Polynomial.X_ne_zero (key s s.2)) hφ

set_option maxHeartbeats 850000 in
theorem not_isEffectiveCartier : ¬ IsEffectiveCartier (idealSheaf k) := by
  intro h
  let R := CommRingCat.of (MvPolynomial (Fin 2) k)
  let p : Spec R := (⟨originPrime k, inferInstance⟩ : PrimeSpectrum (MvPolynomial (Fin 2) k))
  obtain ⟨V, hpV, g, hg, -⟩ := h p
  have h1 := congrArg
    (Ideal.map ((Spec R).presheaf.germ (V : (Spec R).Opens) p hpV ≫ (Spec.stalkIso R p).hom).hom) hg
  rw [Ideal.map_span, Set.image_singleton, idealSheaf, Scheme.IdealSheafData.ofIdealTop_ideal,
    Ideal.map_map, Ideal.map_span, Set.image_pair] at h1
  have hx : ∀ r : MvPolynomial (Fin 2) k,
      (((Spec R).presheaf.germ (V : (Spec R).Opens) p hpV ≫ (Spec.stalkIso R p).hom).hom.comp
        ((Spec R).presheaf.map (homOfLE le_top).op).hom) ((Scheme.ΓSpecIso R).inv.hom r) =
        algebraMap (MvPolynomial (Fin 2) k) (Localization.AtPrime (originPrime k)) r := by
    intro r
    rw [← CommRingCat.hom_comp, ← CommRingCat.comp_apply]
    erw [TopCat.Presheaf.germ_res_assoc, Spec.germ_stalkMapIso_hom, Iso.inv_hom_id_assoc]
    rfl
  rw [hx, hx] at h1
  exact span_pair_ne_span_singleton (algebraMap_X_notMem_span k 0 1 (by decide))
    (algebraMap_X_notMem_span k 1 0 (by decide)) h1

end PlaneOrigin

end LargeCharacteristic
