import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ExtendsToRegularSystem
import Mathlib.Algebra.MvPolynomial.Equiv
universe u

theorem Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.extendsToRegularSystem_map_of_bijective {S T : Type u} [CommRing S] [IsLocalRing S] [CommRing T]
    [IsLocalRing T] (φ : S →+* T) (hφ : Function.Bijective φ) {s : ℕ} (x : Fin s → S)
    (hx : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.ExtendsToRegularSystem x) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.ExtendsToRegularSystem (fun i => φ (x i)) := by
  obtain ⟨c, y, hspan, hdim⟩ := hx
  let e : S ≃+* T := RingEquiv.ofBijective φ hφ
  refine ⟨c, fun j => φ (y j), ?_, ?_⟩
  · rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.append_comp_eq_comp_append (⇑φ) x y]
    have hr : Set.range (fun i => φ (Fin.append x y i)) = φ '' Set.range (Fin.append x y) :=
      Set.range_comp (⇑φ) (Fin.append x y)
    rw [hr, ← Ideal.map_span, hspan]
    have hm : (Ideal.map e (IsLocalRing.maximalIdeal S)).IsMaximal := Ideal.map_isMaximal_of_equiv e
    exact IsLocalRing.eq_maximalIdeal hm
  · rw [← ringKrullDim_eq_of_ringEquiv e]
    exact hdim

theorem Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.extendsToRegularSystem_mvPolynomial_fin_zero_localization {S : Type u} [CommRing S] [IsLocalRing S] (T : Type u) [CommRing T]
    [IsLocalRing T] [Algebra (MvPolynomial (Fin 0) S) T] (P : Ideal (MvPolynomial (Fin 0) S)) [P.IsPrime]
    [IsLocalization.AtPrime T P] (hP : P.comap MvPolynomial.C = IsLocalRing.maximalIdeal S) {s : ℕ}
    (x : Fin s → S) (hx : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.ExtendsToRegularSystem x) :
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.ExtendsToRegularSystem (fun i => algebraMap (MvPolynomial (Fin 0) S) T (MvPolynomial.C (x i))) := by
  have hunits : P.primeCompl ≤ IsUnit.submonoid (MvPolynomial (Fin 0) S) := by
    intro f hf
    obtain ⟨a, rfl⟩ := MvPolynomial.C_surjective (Fin 0) f
    have ha : a ∉ IsLocalRing.maximalIdeal S := by
      rw [← hP]
      exact hf
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at ha
    exact ha.map MvPolynomial.C
  let E := IsLocalization.atUnits (MvPolynomial (Fin 0) S) P.primeCompl (S := T) hunits
  have hE : Function.Bijective (algebraMap (MvPolynomial (Fin 0) S) T) := by
    convert E.bijective using 1
    funext r
    exact (E.commutes r).symm
  have hb : Function.Bijective ((algebraMap (MvPolynomial (Fin 0) S) T).comp MvPolynomial.C) :=
    hE.comp ⟨MvPolynomial.C_injective _ _, MvPolynomial.C_surjective _⟩
  exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.extendsToRegularSystem_map_of_bijective _ hb x hx

theorem Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.extendsToRegularSystem_mvPolynomial_localization (n : ℕ) {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (T : Type u) [CommRing T] [IsLocalRing T] [Algebra (MvPolynomial (Fin n) S) T]
    (P : Ideal (MvPolynomial (Fin n) S)) [P.IsPrime] [IsLocalization.AtPrime T P]
    (hP : P.comap MvPolynomial.C = IsLocalRing.maximalIdeal S) {s : ℕ} (x : Fin s → S)
    (hx : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.ExtendsToRegularSystem x) :
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.ExtendsToRegularSystem (fun i => algebraMap (MvPolynomial (Fin n) S) T (MvPolynomial.C (x i))) := by
  induction n generalizing T with
  | zero => exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.extendsToRegularSystem_mvPolynomial_fin_zero_localization T P hP x hx
  | succ n ih =>
    classical
    let e : MvPolynomial (Fin (n + 1)) S ≃ₐ[S] Polynomial (MvPolynomial (Fin n) S) :=
      MvPolynomial.finSuccEquiv S n
    let h : Polynomial (MvPolynomial (Fin n) S) ≃+* MvPolynomial (Fin (n + 1)) S := e.symm.toRingEquiv
    let j : MvPolynomial (Fin n) S →+* MvPolynomial (Fin (n + 1)) S := h.toRingHom.comp Polynomial.C
    let P' : Ideal (MvPolynomial (Fin n) S) := P.comap j
    have hjC : ∀ a : S, j (MvPolynomial.C a) = MvPolynomial.C a := by
      intro a
      have h1 : Polynomial.C (MvPolynomial.C a) = e (MvPolynomial.C a) := by
        rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
        rfl
      show e.symm (Polynomial.C (MvPolynomial.C a)) = MvPolynomial.C a
      rw [h1, AlgEquiv.symm_apply_apply]
    have hP' : P'.comap MvPolynomial.C = IsLocalRing.maximalIdeal S := by
      rw [← hP]
      ext a
      simp only [Ideal.mem_comap, P', hjC]
    let T' := Localization.AtPrime P'
    have ih' := ih T' P' hP'
    haveI : IsNoetherianRing T' := IsLocalization.isNoetherianRing P'.primeCompl T' inferInstance
    letI alg1 : Algebra (Polynomial (MvPolynomial (Fin n) S)) (Polynomial T') :=
      Polynomial.algebra (MvPolynomial (Fin n) S) T'
    haveI loc1 : IsLocalization (P'.primeCompl.map (Polynomial.C : MvPolynomial (Fin n) S →+* _))
        (Polynomial T') := Polynomial.isLocalization _ _
    letI alg2 : Algebra (MvPolynomial (Fin (n + 1)) S) (Polynomial T') :=
      ((algebraMap (Polynomial (MvPolynomial (Fin n) S)) (Polynomial T')).comp h.symm.toRingHom).toAlgebra
    let M : Submonoid (MvPolynomial (Fin (n + 1)) S) :=
      Submonoid.map h (P'.primeCompl.map (Polynomial.C : MvPolynomial (Fin n) S →+* _))
    haveI loc2 : IsLocalization M (Polynomial T') := IsLocalization.isLocalization_of_base_ringEquiv
      (P'.primeCompl.map (Polynomial.C : MvPolynomial (Fin n) S →+* _)) (Polynomial T') h
    have halg : ∀ a : MvPolynomial (Fin n) S,
        algebraMap (MvPolynomial (Fin (n + 1)) S) (Polynomial T') (j a) =
          Polynomial.C (algebraMap (MvPolynomial (Fin n) S) T' a) := by
      intro a
      show Polynomial.map (algebraMap (MvPolynomial (Fin n) S) T') (h.symm (h (Polynomial.C a))) = _
      rw [RingEquiv.symm_apply_apply, Polynomial.map_C]
    have hdisj : Disjoint (M : Set (MvPolynomial (Fin (n + 1)) S)) (P : Set (MvPolynomial (Fin (n + 1)) S)) := by
      rw [Set.disjoint_left]
      intro m hm hmP
      obtain ⟨b, hb, rfl⟩ := Submonoid.mem_map.1 hm
      obtain ⟨a, ha, rfl⟩ := Submonoid.mem_map.1 hb
      exact ha hmP
    let p : Ideal (Polynomial T') := P.map (algebraMap (MvPolynomial (Fin (n + 1)) S) (Polynomial T'))
    haveI hp : p.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M (Polynomial T') P inferInstance hdisj
    have hcomap : p.comap (algebraMap (MvPolynomial (Fin (n + 1)) S) (Polynomial T')) = P :=
      IsLocalization.under_map_of_isPrime_disjoint M (Polynomial T') inferInstance hdisj
    let T'' := Localization.AtPrime p
    haveI loc3 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M T'' p
    have key : (p.comap (algebraMap (MvPolynomial (Fin (n + 1)) S) (Polynomial T'))).primeCompl =
        P.primeCompl := by
      ext a
      rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
    haveI loc4 : IsLocalization P.primeCompl T'' := by
      have l3 : IsLocalization
          (p.comap (algebraMap (MvPolynomial (Fin (n + 1)) S) (Polynomial T'))).primeCompl T'' := loc3
      rw [key] at l3
      exact l3
    let φ : T'' ≃ₐ[MvPolynomial (Fin (n + 1)) S] T := IsLocalization.algEquiv P.primeCompl T'' T
    have hpC : p.comap (Polynomial.C : T' →+* Polynomial T') = IsLocalRing.maximalIdeal T' := by
      apply le_antisymm
      · exact IsLocalRing.le_maximalIdeal (Ideal.IsPrime.comap Polynomial.C).ne_top
      · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P' T', Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap, Ideal.mem_comap, ← halg]
        exact Ideal.mem_map_of_mem _ ha
    have hsv := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.extendsToRegularSystem_polynomial_localization T'' p hpC (fun i => algebraMap (MvPolynomial (Fin n) S) T' (MvPolynomial.C (x i))) ih'
    have hφ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension.extendsToRegularSystem_map_of_bijective (φ : T'' →+* T) φ.bijective _ hsv
    convert hφ using 2 with i
    rw [← halg, hjC]
    exact (φ.commutes _).symm
