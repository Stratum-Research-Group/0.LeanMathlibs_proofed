import Foliation.AllRanks.Local.IndEtale.IndEtaleCancellationOfLocalMap
import Foliation.Algebra.LocalIndEtaleFaithfullyFlat
import Foliation.Algebra.EssentiallyEtaleNormal
import Foliation.Algebra.EssentiallyEtaleTrans
import Foliation.Curves.LocalToGlobal.EssentiallyEtaleFacts

universe u

namespace Foliation.AllRanks.Local.Slicing

open Polynomial IsLocalRing Algebra IndEtale
open scoped TensorProduct

noncomputable def kummerStandardEtalePair {A : Type*} [CommRing A] (m : ℕ) (hm : 0 < m) (a c : A) (hc : c * ((m : A) * a) = 1) :
    StandardEtalePair A where
  f := X ^ m - C a
  monic_f := monic_X_pow_sub_C a hm.ne'
  g := 1
  cond := ⟨C c * X, -C (c * m), 0, by
    rw [pow_zero, derivative_sub, derivative_X_pow, derivative_C, sub_zero]
    have hX : (X : A[X]) ^ (m - 1) * X = X ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    have hC : (C (c * ((m : A) * a)) : A[X]) = 1 := by rw [hc, C_1]
    simp only [C_mul] at hC ⊢
    linear_combination (C c * C (m : A)) * hX + hC⟩

theorem kummerStandardEtalePair_hasMap {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (m : ℕ) (hm : 0 < m) (a c : A)
    (hc : c * ((m : A) * a) = 1) (x : B) (hx : x ^ m = algebraMap A B a) : (kummerStandardEtalePair m hm a c hc).HasMap x := by
  refine ⟨?_, ?_⟩
  · simp [kummerStandardEtalePair, hx]
  · simp [kummerStandardEtalePair]

theorem exists_etale_adjoin_roots_of_units {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {ι : Type*} [Fintype ι]
    (m : ℕ) (hm : 0 < m) (hmA : IsUnit (m : A)) (a : ι → A) (ha : ∀ i, IsUnit (a i)) (g : ι → B)
    (hg : ∀ i, g i ^ m = algebraMap A B (a i)) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E), Algebra.Etale A E ∧ ∃ χ : E →ₐ[A] B,
      (∀ i, g i ∈ χ.range) ∧ ∀ e, χ e ∈ Algebra.adjoin A (Set.range g) := by
  classical
  suffices h : ∀ s : Finset ι, ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E), Algebra.Etale A E ∧
      ∃ χ : E →ₐ[A] B, (∀ i ∈ s, g i ∈ χ.range) ∧ ∀ e, χ e ∈ Algebra.adjoin A (Set.range g) by
    obtain ⟨E, i1, i2, hE, χ, h1, h2⟩ := h Finset.univ
    exact ⟨E, i1, i2, hE, χ, fun i => h1 i (Finset.mem_univ i), h2⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨A, inferInstance, inferInstance, inferInstance, Algebra.ofId A B, fun i hi => absurd hi (by simp),
      fun e => Subalgebra.algebraMap_mem _ e⟩
  | insert j s hj ih =>
    obtain ⟨E, i1, i2, hE, χ, h1, h2⟩ := ih
    obtain ⟨c, hc⟩ := (hmA.mul (ha j)).exists_left_inv
    let P := kummerStandardEtalePair m hm (a j) c hc
    have hPg : P.HasMap (g j) := kummerStandardEtalePair_hasMap m hm (a j) c hc (g j) (hg j)
    let S := Algebra.adjoin A (Set.range g)
    have hgS : P.HasMap (⟨g j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S) := by
      refine ⟨Subtype.ext ?_, ?_⟩
      · have := hPg.1
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using this
      · simp [P, kummerStandardEtalePair]
    let ψ : P.Ring →ₐ[A] B := P.lift (g j) hPg
    let ψS : P.Ring →ₐ[A] S := P.lift _ hgS
    have hψ : ∀ y, ψ y = (ψS y : B) := by
      intro y
      have : ψ = S.val.comp ψS := P.hom_ext (by simp [ψ, ψS, StandardEtalePair.lift_X])
      rw [this]; rfl
    letI : Algebra.Etale E (E ⊗[A] P.Ring) := inferInstance
    have hE' : Algebra.Etale A (E ⊗[A] P.Ring) := Algebra.Etale.comp A E (E ⊗[A] P.Ring)
    let χ' : E ⊗[A] P.Ring →ₐ[A] B := Algebra.TensorProduct.lift χ ψ (fun _ _ => Commute.all _ _)
    refine ⟨E ⊗[A] P.Ring, inferInstance, inferInstance, hE', χ', ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · refine ⟨1 ⊗ₜ P.X, ?_⟩
        simp [χ', ψ, StandardEtalePair.lift_X]
      · obtain ⟨e, he⟩ := (AlgHom.mem_range _).1 (h1 i hi)
        exact ⟨e ⊗ₜ 1, by simpa [χ'] using he⟩
    · intro z
      induction z using TensorProduct.induction_on with
      | zero => rw [_root_.map_zero]; exact S.zero_mem
      | tmul e y =>
        have : χ' (e ⊗ₜ y) = χ e * ψ y := by simp [χ']
        rw [this, hψ]
        exact S.mul_mem (h2 e) (ψS y).2
      | add z w hz hw => rw [_root_.map_add]; exact S.add_mem hz hw

theorem exists_essentiallyEtale_localization_adjoin_roots_of_units {A B : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B]
    [IsDomain B] [IsLocalRing B] [Algebra A B] (hinj : Function.Injective (algebraMap A B)) {ι : Type*} [Fintype ι]
    (m : ℕ) (hm : 0 < m) (hmA : IsUnit (m : A)) (a : ι → A) (ha : ∀ i, IsUnit (a i)) (g : ι → B)
    (hg : ∀ i, g i ^ m = algebraMap A B (a i)) :
    ∃ T : Subalgebra A B, EssentiallyEtale A T ∧ IsClosedUnderUnitInverse T ∧ ∀ i, g i ∈ T := by
  obtain ⟨E, _, _, hE, χ, h1, -⟩ := exists_etale_adjoin_roots_of_units m hm hmA a ha g hg
  have hinjC : Function.Injective (localizationComapHom χ) := localizationComapHom_injective χ (exists_idem_of_etale hinj χ)
  refine ⟨(localizationComapHom χ).range, ⟨E, inferInstance, inferInstance, hE, comapMaxIdeal χ, inferInstance,
    ⟨AlgEquiv.ofInjective _ hinjC⟩⟩, isClosedUnderUnitInverse_range_localizationComapHom χ, fun i => ?_⟩
  obtain ⟨e, he⟩ := (AlgHom.mem_range _).1 (h1 i)
  rw [← he]
  exact mem_range_localizationComapHom χ e

theorem essentiallyEtale_of_algEquiv {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    (h : EssentiallyEtale A B) (e : B ≃ₐ[A] C) : EssentiallyEtale A C := by
  obtain ⟨E, i1, i2, hE, q, hq, ⟨g⟩⟩ := h
  exact ⟨E, i1, i2, hE, q, hq, ⟨g.trans e⟩⟩

theorem essentiallyEtale_self (P : Type u) [CommRing P] [IsLocalRing P] : EssentiallyEtale P P :=
  ⟨P, inferInstance, inferInstance, inferInstance, maximalIdeal P, inferInstance,
    ⟨(IsLocalization.atUnits P (maximalIdeal P).primeCompl (S := Localization.AtPrime (maximalIdeal P))
      (fun x hx => notMem_maximalIdeal.mp hx)).symm⟩⟩

theorem localIndEtale_essentiallyEtale_trans_of_isLocalHom_total {A T B : Type u} [CommRing A] [CommRing T] [CommRing B] [Algebra A T] [Algebra T B]
    [Algebra A B] [IsScalarTower A T B] (hAT : EssentiallyEtale A T) (hTB : LocalIndEtale T B)
    (hloc : IsLocalHom (algebraMap A B)) : LocalIndEtale A B := by
  obtain ⟨-, ι, Bα, hdir, hcov, hα⟩ := hTB
  refine ⟨hloc, ι, fun i => (Bα i).restrictScalars A, ?_, hcov, fun i => ⟨?_, ?_⟩⟩
  · intro i j
    obtain ⟨l, hil, hjl⟩ := hdir i j
    exact ⟨l, fun x hx => hil hx, fun x hx => hjl hx⟩
  · have := (hα i).1
    exact ⟨fun x hx => (this.map_nonunit (⟨x.1, x.2⟩ : Bα i) hx)⟩
  · have h2 : EssentiallyEtale A (Bα i) := essentiallyEtaleTrans A T (Bα i) hAT (hα i).2
    exact essentiallyEtale_of_algEquiv h2
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }

theorem map_maximalIdeal_of_localIndEtale {P R : Type u} [CommRing P] [CommRing R] [IsLocalRing P] [IsLocalRing R]
    [Algebra P R] (h : LocalIndEtale P R) : (maximalIdeal P).map (algebraMap P R) = maximalIdeal R := by
  classical
  obtain ⟨hloc, ι, Rα, -, hcov, hα⟩ := h
  refine le_antisymm ((Ideal.map_le_iff_le_comap).2 (fun x hx => ?_)) (fun x hx => ?_)
  · rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => (mem_maximalIdeal x).1 hx (hloc.map_nonunit x hu)
  · obtain ⟨i, hi⟩ := hcov x
    have hv := (hα i).1
    obtain ⟨E, _, _, _, q, _, ⟨g⟩⟩ := (hα i).2
    have : Nontrivial (Rα i) := g.injective.nontrivial
    haveI : IsLocalRing (Rα i) := IsLocalRing.of_surjective' g.toRingEquiv.toRingHom g.surjective
    haveI : IsLocalHom (algebraMap P (Rα i)) := by
      refine ⟨fun a ha => hloc.map_nonunit a ?_⟩
      have : algebraMap P R a = (Rα i).val (algebraMap P (Rα i) a) := rfl
      rw [this]; exact ha.map _
    have hm := (Curves.LocalToGlobal.flatUnramifiedOfEssEtaleLocal P (Rα i) ⟨E, inferInstance, inferInstance,
      by assumption, q, inferInstance, ⟨g⟩⟩).2.1
    have hxi : (⟨x, hi⟩ : Rα i) ∈ maximalIdeal (Rα i) := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (mem_maximalIdeal x).1 hx (hu.map (Rα i).val)
    rw [← hm] at hxi
    have := Ideal.mem_map_of_mem (Rα i).val.toRingHom hxi
    rw [Ideal.map_map] at this
    exact this

theorem faithfullyFlat_of_localIndEtale {P R : Type u} [CommRing P] [CommRing R] [IsLocalRing P] [Algebra P R]
    (h : LocalIndEtale P R) : Module.FaithfullyFlat P R := by
  haveI : IsLocalRing R := isLocalRing_of_localIndEtale h
  haveI : IsLocalHom (algebraMap P R) := h.1
  exact faithfullyFlatLocalIndEtaleOverEssentiallyEtale P P R (essentiallyEtale_self P) h (by
    have : algebraMap P R = algebraMap P R := rfl
    exact h.1)

theorem dvd_of_dvd_algebraMap_of_faithfullyFlat {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (a b : A) (x : B) (hx : algebraMap A B b * x = algebraMap A B a) : ∃ y : A, b * y = a := by
  have h1 : algebraMap A B a ∈ (Ideal.span {b}).map (algebraMap A B) := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton']
    exact ⟨x, by rw [mul_comm]; exact hx⟩
  have h : a ∈ ((Ideal.span {b}).map (algebraMap A B)).comap (algebraMap A B) := h1
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat] at h
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 h
  exact ⟨y, by rw [mul_comm]; exact hy⟩

end Foliation.AllRanks.Local.Slicing
