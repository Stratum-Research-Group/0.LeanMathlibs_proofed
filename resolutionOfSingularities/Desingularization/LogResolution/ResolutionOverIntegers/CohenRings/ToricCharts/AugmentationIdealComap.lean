import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.PBasisEvaluationInjective
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace AugmentationIdealFlatness
open IsLocalRing MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatRelativelyPerfectRecognition

variable {p : ℕ} [hp : Fact p.Prime] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

noncomputable def augmentationIdeal (p : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) : Ideal (AddMonoidAlgebra (ZMod p) Q) :=
  Ideal.span (Set.range fun q : {q : Q // q ≠ 0} => AddMonoidAlgebra.single q.1 (1 : ZMod p))

theorem sub_single_zero_mem_augmentationIdeal (f : AddMonoidAlgebra (ZMod p) Q) :
    f - AddMonoidAlgebra.single 0 (f.coeff 0) ∈ augmentationIdeal p Q := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    have e : f + g - AddMonoidAlgebra.single 0 ((f + g).coeff 0) =
        (f - AddMonoidAlgebra.single 0 (f.coeff 0)) + (g - AddMonoidAlgebra.single 0 (g.coeff 0)) := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.single_add]; abel
    rw [e]; exact Ideal.add_mem _ hf hg
  | single q a =>
    by_cases hq : q = 0
    · subst hq; simp [AddMonoidAlgebra.coeff_single]
    · have e : AddMonoidAlgebra.single q a - AddMonoidAlgebra.single 0 ((AddMonoidAlgebra.single q a :
          AddMonoidAlgebra (ZMod p) Q).coeff 0) = AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single q 1 := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne (Ne.symm hq), AddMonoidAlgebra.single_zero, sub_zero]
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨q, hq⟩, rfl⟩)

theorem monoidAlgebraLift_single {C : Type u} [CommRing C] [CharP C p] (χ : Multiplicative Q →* C) (q : Q) (a : ZMod p) :
    monoidAlgebraLift (p := p) χ (AddMonoidAlgebra.single q a) = ZMod.castHom (dvd_refl p) C a * χ (Multiplicative.ofAdd q) := by
  simp [monoidAlgebraLift, AddMonoidAlgebra.liftNCRingHom_single]

theorem comap_monoidAlgebraLift_eq_augmentationIdeal {C : Type u} [CommRing C] [CharP C p] (χ : Multiplicative Q →* C) (z : Ideal C) [z.IsPrime]
    (hchi : ∀ q : Q, q ≠ 0 → χ (Multiplicative.ofAdd q) ∈ z) :
    z.comap (monoidAlgebraLift (p := p) χ) = augmentationIdeal p Q := by
  have hle : augmentationIdeal p Q ≤ z.comap (monoidAlgebraLift (p := p) χ) := by
    rw [augmentationIdeal, Ideal.span_le]
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, monoidAlgebraLift_single, map_one, one_mul]
    exact hchi q hq
  apply le_antisymm
  · intro f hf
    have h1 := sub_single_zero_mem_augmentationIdeal f
    have h0 : f.coeff 0 = 0 := by
      by_contra hne
      have hmem : monoidAlgebraLift (p := p) χ (AddMonoidAlgebra.single 0 (f.coeff 0)) ∈ z := by
        have := Ideal.sub_mem _ hf (hle h1)
        rwa [sub_sub_cancel] at this
      rw [monoidAlgebraLift_single, ofAdd_zero, map_one, mul_one] at hmem
      have hu : IsUnit (ZMod.castHom (dvd_refl p) C (f.coeff 0)) := (isUnit_iff_ne_zero.mpr hne).map _
      exact ‹z.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
    rw [h0, AddMonoidAlgebra.single_zero, sub_zero] at h1
    exact h1
  · exact hle

noncomputable def augmentationSupParametersIdeal (p : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) (c' c'' : ℕ) : Ideal (ToricPolynomialRing (ZMod p) Q (c' + c'')) :=
  (augmentationIdeal p Q).map (MvPolynomial.C) ⊔
    Ideal.span (Set.range fun i : Fin c' => (X (Fin.castAdd c'' i) : ToricPolynomialRing (ZMod p) Q (c' + c'')))

noncomputable def lastVariablesRingHom (p : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) (c' c'' : ℕ) :
    MvPolynomial (Fin c'') (ZMod p) →+* ToricPolynomialRing (ZMod p) Q (c' + c'') :=
  eval₂Hom ((MvPolynomial.C).comp AddMonoidAlgebra.singleZeroRingHom) (fun j => X (Fin.natAdd c' j))

theorem exists_sub_lastVariablesRingHom_mem {c' c'' : ℕ} (f : ToricPolynomialRing (ZMod p) Q (c' + c'')) :
    ∃ g, f - lastVariablesRingHom p Q c' c'' g ∈ augmentationSupParametersIdeal p Q c' c'' := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨MvPolynomial.C (a.coeff 0), ?_⟩
    rw [lastVariablesRingHom, eval₂Hom_C, RingHom.comp_apply, ← map_sub]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (sub_single_zero_mem_augmentationIdeal a))
  | add f g hf hg =>
    obtain ⟨g1, h1⟩ := hf
    obtain ⟨g2, h2⟩ := hg
    refine ⟨g1 + g2, ?_⟩
    have e : f + g - lastVariablesRingHom p Q c' c'' (g1 + g2) = (f - lastVariablesRingHom p Q c' c'' g1) + (g - lastVariablesRingHom p Q c' c'' g2) := by
      rw [map_add]; ring
    rw [e]; exact Ideal.add_mem _ h1 h2
  | mul_X f n hf =>
    obtain ⟨g, hg⟩ := hf
    induction n using Fin.addCases with
    | left i =>
      refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
    | right j =>
      refine ⟨g * X j, ?_⟩
      have e : lastVariablesRingHom p Q c' c'' (g * X j) = lastVariablesRingHom p Q c' c'' g * X (Fin.natAdd c' j) := by
        rw [map_mul, lastVariablesRingHom, eval₂Hom_X']
      rw [e, ← sub_mul]
      exact Ideal.mul_mem_right _ _ hg

theorem comap_toricPolynomialLift_eq_augmentationSupParametersIdeal {C : Type u} {K : Type*} [CommRing C] [CharP C p] [Field K] [CharP K p] (χ : Multiplicative Q →* C)
    {c' c'' : ℕ} (y' : Fin c' → C) (y'' : Fin c'' → C) (z : Ideal C) [z.IsPrime] (π : C →+* K)
    (hπ : ∀ x, x ∈ z ↔ π x = 0) (hchi : ∀ q : Q, q ≠ 0 → χ (Multiplicative.ofAdd q) ∈ z) (hy' : ∀ i, y' i ∈ z)
    (hinj : Function.Injective (eval₂Hom (ZMod.castHom (dvd_refl p) K) (fun j => π (y'' j)))) :
    z.comap (toricPolynomialLift (p := p) χ (Fin.append y' y'')) = augmentationSupParametersIdeal p Q c' c'' := by
  set φ := toricPolynomialLift (p := p) χ (Fin.append y' y'') with hφ
  have hC : φ.comp MvPolynomial.C = monoidAlgebraLift (p := p) χ := by rw [hφ, toricPolynomialLift, eval₂Hom_comp_C]
  have hge : augmentationSupParametersIdeal p Q c' c'' ≤ z.comap φ := by
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, hC, comap_monoidAlgebraLift_eq_augmentationIdeal χ z hchi]
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      show toricPolynomialLift (p := p) χ (Fin.append y' y'') (X (Fin.castAdd c'' i)) ∈ z
      rw [toricPolynomialLift, eval₂Hom_X', Fin.append_left]
      exact hy' i
  refine le_antisymm (fun f hf => ?_) hge
  obtain ⟨g, hg⟩ := exists_sub_lastVariablesRingHom_mem (p := p) (Q := Q) f
  have hσ : φ (lastVariablesRingHom p Q c' c'' g) ∈ z := by
    have := Ideal.sub_mem _ hf (hge hg)
    rwa [sub_sub_cancel] at this
  have hcomp : π.comp (φ.comp (lastVariablesRingHom p Q c' c'')) =
      eval₂Hom (ZMod.castHom (dvd_refl p) K) (fun j => π (y'' j)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
    · have h1 : φ (lastVariablesRingHom p Q c' c'' (MvPolynomial.C a)) = ZMod.castHom (dvd_refl p) C a := by
        rw [lastVariablesRingHom, eval₂Hom_C, RingHom.comp_apply, ← RingHom.comp_apply φ, hC]
        change monoidAlgebraLift (p := p) χ (AddMonoidAlgebra.single 0 a) = _
        rw [monoidAlgebraLift_single, ofAdd_zero, map_one, mul_one]
      rw [RingHom.comp_apply, RingHom.comp_apply, h1, eval₂Hom_C]
      exact RingHom.congr_fun (RingHom.ext_zmod (π.comp (ZMod.castHom (dvd_refl p) C))
        (ZMod.castHom (dvd_refl p) K)) a
    · rw [RingHom.comp_apply, RingHom.comp_apply, lastVariablesRingHom, eval₂Hom_X', hφ, toricPolynomialLift, eval₂Hom_X', Fin.append_right,
        eval₂Hom_X']
  have hg0 : g = 0 := by
    apply hinj
    rw [map_zero, ← hcomp, RingHom.comp_apply, RingHom.comp_apply, ← hπ]
    exact hσ
  rw [hg0, map_zero, sub_zero] at hg
  exact hg

end AugmentationIdealFlatness
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
