import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

open TensorProduct

theorem zariskisMainProperty_of_span_add_map_ideal {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (I : Ideal R) (a : Finset S)
    (h : ∀ s : S, ∃ y ∈ Submodule.span R (a : Set S), s - y ∈ I.map (algebraMap R S))
    (q : Ideal S) [q.IsPrime] (hq : I.map (algebraMap R S) ≤ q) : Algebra.ZariskisMainProperty R q := by
  classical
  let q' : PrimeSpectrum S := ⟨q, inferInstance⟩
  let p := q'.comap (algebraMap R S)
  have hIp : I ≤ p.asIdeal := Ideal.map_le_iff_le_comap.mp hq
  let ι : S →ₐ[R] p.asIdeal.Fiber S := Algebra.TensorProduct.includeRight
  have hker : ∀ w ∈ I.map (algebraMap R S), ι w = 0 := by
    have : I.map (algebraMap R S) ≤ RingHom.ker ι.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro c hc
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change ι (algebraMap R S c) = 0
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R p.asIdeal.ResidueField (p.asIdeal.Fiber S),
        (Ideal.algebraMap_residueField_eq_zero).mpr (hIp hc), map_zero]
    intro w hw
    exact this hw
  have hspan : ∀ y ∈ Submodule.span R (a : Set S),
      ι y ∈ Submodule.span p.asIdeal.ResidueField ((a.image ι : Finset _) : Set (p.asIdeal.Fiber S)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [map_smul, ← algebraMap_smul p.asIdeal.ResidueField r (ι x)]
      exact Submodule.smul_mem _ _ hx
  have hfin : Module.Finite p.asIdeal.ResidueField (p.asIdeal.Fiber S) := by
    refine ⟨⟨a.image ι, ?_⟩⟩
    rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul c s =>
      have e1 : c ⊗ₜ[R] s = c • ι s := by
        simp [ι, TensorProduct.smul_tmul']
      rw [e1]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨y, hy, hsy⟩ := h s
      have e2 : ι s = ι y := by
        have := hker _ hsy
        rwa [map_sub, sub_eq_zero] at this
      rw [e2]
      exact hspan y hy
  let e := PrimeSpectrum.preimageHomeomorphFiber R S p
  have hQ : Algebra.QuasiFiniteAt p.asIdeal.ResidueField (e ⟨q', rfl⟩).asIdeal := inferInstance
  have hlo : q'.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have : Algebra.QuasiFiniteAt R q :=
    .of_quasiFiniteAt_residueField p.asIdeal q'.asIdeal (e ⟨q', rfl⟩).asIdeal
      congr($(e.symm_apply_apply ⟨q', rfl⟩).1.asIdeal)
  exact .of_finiteType q

theorem exists_lift_noether_normalization {O A : Type*} [CommRing O] [CommRing A] [Algebra O A] [Algebra.FiniteType O A]
    (m : Ideal O) [hm : m.IsMaximal] (hne : m.map (algebraMap O A) ≠ ⊤) :
    ∃ (n : ℕ) (t : Fin n → A),
      (∀ Q : MvPolynomial (Fin n) O, MvPolynomial.aeval t Q ∈ m.map (algebraMap O A) → ∀ d, Q.coeff d ∈ m) ∧
      ∀ q : Ideal A, q.IsPrime → m.map (algebraMap O A) ≤ q →
        ∃ r, r ∉ q ∧ (MvPolynomial.aeval t : MvPolynomial (Fin n) O →ₐ[O] A).toRingHom.IsIntegralElem r ∧
          ∀ x, ∃ k : ℕ, (MvPolynomial.aeval t : MvPolynomial (Fin n) O →ₐ[O] A).toRingHom.IsIntegralElem (r ^ k * x) := by
  classical
  letI : Field (O ⧸ m) := Ideal.Quotient.field m
  haveI : Nontrivial (A ⧸ m.map (algebraMap O A)) := Ideal.Quotient.nontrivial_iff.mpr hne
  haveI : Algebra.FiniteType (O ⧸ m) (A ⧸ m.map (algebraMap O A)) :=
    Algebra.FiniteType.of_restrictScalars_finiteType O (O ⧸ m) (A ⧸ m.map (algebraMap O A))
  obtain ⟨n, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg (O ⧸ m) (A ⧸ m.map (algebraMap O A))
  have hsurj : Function.Surjective (Ideal.Quotient.mk (m.map (algebraMap O A))) := Ideal.Quotient.mk_surjective
  choose σ hσ using hsurj
  let t : Fin n → A := fun i => σ (g (MvPolynomial.X i))
  have hcomm : ∀ Q : MvPolynomial (Fin n) O, Ideal.Quotient.mk (m.map (algebraMap O A)) (MvPolynomial.aeval t Q)
      = g (MvPolynomial.map (Ideal.Quotient.mk m) Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rfl
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X, hσ]
  refine ⟨n, t, ?_, ?_⟩
  · intro Q hQ d
    have h0 : g (MvPolynomial.map (Ideal.Quotient.mk m) Q) = 0 := by
      rw [← hcomm]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hQ
    have h1 : MvPolynomial.map (Ideal.Quotient.mk m) Q = 0 := hinj (by rw [h0, map_zero])
    have h2 := congrArg (MvPolynomial.coeff d) h1
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.mp h2
  · intro q hqp hq
    letI : Algebra (MvPolynomial (Fin n) O) A := (MvPolynomial.aeval t : MvPolynomial (Fin n) O →ₐ[O] A).toRingHom.toAlgebra
    haveI : IsScalarTower O (MvPolynomial (Fin n) O) A :=
      IsScalarTower.of_algebraMap_eq (fun x => ((MvPolynomial.aeval t : MvPolynomial (Fin n) O →ₐ[O] A).commutes x).symm)
    haveI : Algebra.FiniteType (MvPolynomial (Fin n) O) A :=
      Algebra.FiniteType.of_restrictScalars_finiteType O (MvPolynomial (Fin n) O) A
    have hmap : (m.map (MvPolynomial.C : O →+* MvPolynomial (Fin n) O)).map (algebraMap (MvPolynomial (Fin n) O) A)
        = m.map (algebraMap O A) := by
      rw [Ideal.map_map]
      congr 1
      ext x
      exact (MvPolynomial.aeval t : MvPolynomial (Fin n) O →ₐ[O] A).commutes x
    letI : Algebra (MvPolynomial (Fin n) (O ⧸ m)) (A ⧸ m.map (algebraMap O A)) := g.toRingHom.toAlgebra
    obtain ⟨⟨abar, habar⟩⟩ : Module.Finite (MvPolynomial (Fin n) (O ⧸ m)) (A ⧸ m.map (algebraMap O A)) := hfin
    have key : ∀ z ∈ Submodule.span (MvPolynomial (Fin n) (O ⧸ m)) (abar : Set (A ⧸ m.map (algebraMap O A))),
        ∃ y ∈ Submodule.span (MvPolynomial (Fin n) O) ((abar.image σ : Finset A) : Set A),
          Ideal.Quotient.mk (m.map (algebraMap O A)) y = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx => exact ⟨σ x, Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩), hσ x⟩
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add x y _ _ hx hy =>
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨y', hy', rfl⟩ := hy
        exact ⟨x' + y', add_mem hx' hy', map_add _ _ _⟩
      | smul f x _ hx =>
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨F, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective f
        refine ⟨F • x', Submodule.smul_mem _ _ hx', ?_⟩
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        exact hcomm F
    have hz := zariskisMainProperty_of_span_add_map_ideal (R := MvPolynomial (Fin n) O) (S := A)
      (m.map (MvPolynomial.C : O →+* MvPolynomial (Fin n) O)) (abar.image σ)
      (by
        intro s
        obtain ⟨y, hy, hys⟩ := key (Ideal.Quotient.mk _ s) (by rw [habar]; trivial)
        refine ⟨y, hy, ?_⟩
        rw [hmap, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hys, sub_self]) q (by rw [hmap]; exact hq)
    obtain ⟨r, hr, hri, hrx⟩ := Algebra.zariskisMainProperty_iff.mp hz
    exact ⟨r, hr, hri, hrx⟩

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
