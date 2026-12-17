import Mathlib
import ResolutionCharZero.ForMathlib.RegularLocalRing
import Foliation.Compat.Regularity.CotangentSpaceFinrank
import Foliation.Compat.Regularity.KaehlerFinrankTrdeg

open IsLocalRing TensorProduct KaehlerDifferential Module

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem comap_maximalIdeal_of_surjective {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] (φ : R →+* S) (hφ : Function.Surjective φ) :
    (maximalIdeal S).comap φ = maximalIdeal R := by
  have : ((maximalIdeal S).comap φ).IsMaximal := Ideal.comap_isMaximal_of_surjective φ hφ
  exact IsLocalRing.eq_maximalIdeal this

theorem spanFinrank_maximalIdeal_le_of_ker_le_sq {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing S]
    (φ : R →+* S) (hφ : Function.Surjective φ) (h : RingHom.ker φ ≤ maximalIdeal R ^ 2) :
    (maximalIdeal R).spanFinrank ≤ (maximalIdeal S).spanFinrank := by
  have : IsNoetherianRing S := isNoetherianRing_of_surjective R S φ hφ
  obtain ⟨t, hcard, hspan0⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal S))
  have hspan : Ideal.span (t : Set S) = maximalIdeal S := hspan0
  have hcm := comap_maximalIdeal_of_surjective φ hφ
  classical
  choose g hg using fun y : S => hφ y
  set T : Finset R := t.image g with hT
  have hTm : (T : Set R) ⊆ maximalIdeal R := by
    intro z hz
    simp only [hT, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    show g y ∈ maximalIdeal R
    rw [← hcm, Ideal.mem_comap, hg, ← hspan]
    exact Ideal.subset_span hy
  have hle : maximalIdeal R ≤ Ideal.span (T : Set R) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm) ?_
    intro z hz
    have hz' : φ z ∈ maximalIdeal S := by
      rw [← hcm] at hz; exact hz
    have hmap : φ z ∈ (Ideal.span (T : Set R)).map φ := by
      rw [Ideal.map_span]
      have : φ '' (T : Set R) = (t : Set S) := by
        ext y; simp [hT, hg]
      rw [this, hspan]
      exact hz'
    rw [Ideal.mem_map_iff_of_surjective φ hφ] at hmap
    obtain ⟨w, hw, hwz⟩ := hmap
    have hk : z - w ∈ RingHom.ker φ := by simp [RingHom.mem_ker, hwz]
    have hzw : z = w + (z - w) := by ring
    rw [hzw]
    refine Submodule.add_mem_sup hw ?_
    have h2 := h hk
    rwa [pow_two, ← Ideal.smul_eq_mul] at h2
  have heq : maximalIdeal R = Ideal.span (T : Set R) :=
    le_antisymm hle (Ideal.span_le.mpr hTm)
  rw [heq, ← hcard]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet T)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le

theorem spanFinrank_le_of_map_add_one {R : Type*} [CommRing R] (x : R) (J : Ideal R)
    (hx : x ∈ J) (hJ : (J.map (Ideal.Quotient.mk (Ideal.span {x}))).FG) :
    J.spanFinrank ≤ (J.map (Ideal.Quotient.mk (Ideal.span {x}))).spanFinrank + 1 := by
  classical
  set mk := Ideal.Quotient.mk (Ideal.span {x})
  have hmk : Function.Surjective mk := Ideal.Quotient.mk_surjective
  obtain ⟨t, hcard, hspan0⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hJ
  have hspan : Ideal.span (t : Set (R ⧸ Ideal.span {x})) = J.map mk := hspan0
  have hmem : ∀ y ∈ t, ∃ a ∈ J, mk a = y := fun y hy =>
    (Ideal.mem_map_iff_of_surjective mk hmk).mp (by rw [← hspan]; exact Submodule.subset_span hy)
  choose g hgJ hg using hmem
  set U : Finset R := t.attach.image fun y => g y.1 y.2 with hU
  set T : Finset R := insert x U with hT
  have hTJ : (T : Set R) ⊆ J := by
    intro z hz
    simp only [hT, hU, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe, Finset.mem_attach, true_and] at hz
    rcases hz with rfl | ⟨y, rfl⟩
    · exact hx
    · exact hgJ _ _
  have hJT : J ≤ Ideal.span (T : Set R) := by
    intro z hz
    have hz' : mk z ∈ (Ideal.span (U : Set R)).map mk := by
      rw [Ideal.map_span]
      have : mk '' (U : Set R) = (t : Set _) := by
        ext y
        simp only [hU, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨_, ⟨⟨y', hy'⟩, rfl⟩, rfl⟩
          rw [hg]; exact hy'
        · intro hy
          exact ⟨g y hy, ⟨⟨y, hy⟩, rfl⟩, hg y hy⟩
      rw [this, hspan]
      exact Ideal.mem_map_of_mem mk hz
    rw [Ideal.mem_map_iff_of_surjective mk hmk] at hz'
    obtain ⟨w, hw, hwz⟩ := hz'
    have hk : z - w ∈ Ideal.span {x} := by
      rw [← Ideal.Quotient.eq]; exact hwz.symm
    have hzw : z = w + (z - w) := by ring
    rw [hzw]
    refine Ideal.add_mem _ ?_ ?_
    · refine Ideal.span_mono ?_ hw
      rw [hT, Finset.coe_insert]; exact Set.subset_insert _ _
    · refine Ideal.span_mono ?_ hk
      rw [hT, Finset.coe_insert]
      intro a ha; rw [Set.mem_singleton_iff] at ha; rw [ha]; exact Set.mem_insert _ _
  have heq : J = Ideal.span (T : Set R) := le_antisymm hJT (Ideal.span_le.mpr hTJ)
  have h1 : J.spanFinrank ≤ T.card := by
    rw [heq]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet T)).trans ?_
    rw [Set.ncard_coe_finset]
  have h2 : T.card ≤ t.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_image_le).trans (by simp)) 1)
  omega

theorem ringKrullDim_eq_spanFinrank_maximalIdeal (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    ringKrullDim R = ((maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
  (IsRegularLocalRing.spanFinrank_maximalIdeal).symm

theorem spanFinrank_ker_le_of_ringKrullDim_eq_add : ∀ (r : ℕ) {R S : Type u} [CommRing R] [CommRing S] [IsRegularLocalRing R]
    [IsRegularLocalRing S] (φ : R →+* S), Function.Surjective φ →
    ringKrullDim R = ringKrullDim S + r → (RingHom.ker φ).spanFinrank ≤ r := by
  intro r
  induction r with
  | zero =>
    intro R S _ _ _ _ φ hφ hd
    suffices h : RingHom.ker φ = ⊥ by rw [h, Submodule.spanFinrank_bot]
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hnzd : x ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hx0
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnzd
    have hsp : Ideal.span {x} ≤ RingHom.ker φ := (Ideal.span_singleton_le_iff_mem _).mpr hx
    have h2 : ringKrullDim S ≤ ringKrullDim (R ⧸ Ideal.span {x}) :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.lift (Ideal.span {x}) φ
        (fun a ha => (RingHom.mem_ker).mp (hsp ha)))
        (Ideal.Quotient.lift_surjective_of_surjective _ _ hφ)
    rw [ringKrullDim_eq_spanFinrank_maximalIdeal R, ringKrullDim_eq_spanFinrank_maximalIdeal S] at hd
    rw [ringKrullDim_eq_spanFinrank_maximalIdeal R] at h1
    rw [ringKrullDim_eq_spanFinrank_maximalIdeal S] at h2
    have hab : (maximalIdeal R).spanFinrank = (maximalIdeal S).spanFinrank := by exact_mod_cast hd
    have h3 : (((maximalIdeal S).spanFinrank : ℕ) : WithBot ℕ∞) + 1 ≤
        (((maximalIdeal S).spanFinrank : ℕ) : WithBot ℕ∞) := by
      rw [← hab] at h2 ⊢
      exact (add_le_add_left h2 1).trans h1
    have h4 : (maximalIdeal S).spanFinrank + 1 ≤ (maximalIdeal S).spanFinrank := by exact_mod_cast h3
    omega
  | succ s ih =>
    intro R S _ _ _ _ φ hφ hd
    have hcm := comap_maximalIdeal_of_surjective φ hφ
    have hnot : ¬ RingHom.ker φ ≤ maximalIdeal R ^ 2 := by
      intro hle
      have h := spanFinrank_maximalIdeal_le_of_ker_le_sq φ hφ hle
      rw [ringKrullDim_eq_spanFinrank_maximalIdeal R, ringKrullDim_eq_spanFinrank_maximalIdeal S] at hd
      have : (maximalIdeal R).spanFinrank = (maximalIdeal S).spanFinrank + (s + 1) := by
        exact_mod_cast hd
      omega
    obtain ⟨x, hxk, hx2⟩ := Set.not_subset.mp hnot
    have hxm : x ∈ maximalIdeal R := by
      rw [← hcm, Ideal.mem_comap, (RingHom.mem_ker).mp hxk]; exact Ideal.zero_mem _
    haveI := IsRegularLocalRing.quotient_span_singleton hxm hx2
    have hdx := IsRegularLocalRing.ringKrullDim_quotient_span_singleton_add_one hxm hx2
    have hsp : Ideal.span {x} ≤ RingHom.ker φ := (Ideal.span_singleton_le_iff_mem _).mpr hxk
    set φ' := Ideal.Quotient.lift (Ideal.span {x}) φ (fun a ha => (RingHom.mem_ker).mp (hsp ha))
      with hφ'def
    have hφ' : Function.Surjective φ' := Ideal.Quotient.lift_surjective_of_surjective _ _ hφ
    have hd' : ringKrullDim (R ⧸ Ideal.span {x}) = ringKrullDim S + s := by
      rw [ringKrullDim_eq_spanFinrank_maximalIdeal R] at hdx
      rw [ringKrullDim_eq_spanFinrank_maximalIdeal R, ringKrullDim_eq_spanFinrank_maximalIdeal S] at hd
      rw [ringKrullDim_eq_spanFinrank_maximalIdeal (R ⧸ Ideal.span {x})] at hdx ⊢
      rw [ringKrullDim_eq_spanFinrank_maximalIdeal S]
      have e1 : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank := by
        exact_mod_cast hdx
      have e2 : (maximalIdeal R).spanFinrank = (maximalIdeal S).spanFinrank + (s + 1) := by
        exact_mod_cast hd
      have e3 : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = (maximalIdeal S).spanFinrank + s := by
        omega
      exact_mod_cast e3
    have hih := ih φ' hφ' hd'
    have hker : RingHom.ker φ' = (RingHom.ker φ).map (Ideal.Quotient.mk (Ideal.span {x})) :=
      Ideal.ker_quotient_lift _ _
    rw [hker] at hih
    have hfg : ((RingHom.ker φ).map (Ideal.Quotient.mk (Ideal.span {x}))).FG :=
      IsNoetherian.noetherian _
    have := spanFinrank_le_of_map_add_one x (RingHom.ker φ) hxk hfg
    omega

theorem finrank_residueField_tensor_le_card {S M : Type u} [CommRing S] [IsLocalRing S] [AddCommGroup M]
    [Module S M] (s : Finset M) (hs : Submodule.span S (s : Set M) = ⊤) :
    finrank (ResidueField S) (ResidueField S ⊗[S] M) ≤ s.card := by
  classical
  set s' : Finset (ResidueField S ⊗[S] M) := s.image (TensorProduct.mk S (ResidueField S) M 1)
  have h : Submodule.span (ResidueField S) (s' : Set (ResidueField S ⊗[S] M)) = ⊤ := by
    rw [Finset.coe_image, ← Submodule.baseChange_span, hs, Submodule.baseChange_top]
  calc finrank (ResidueField S) (ResidueField S ⊗[S] M)
      = finrank (ResidueField S) (⊤ : Submodule (ResidueField S) (ResidueField S ⊗[S] M)) :=
        by simp
    _ = finrank (ResidueField S) (Submodule.span (ResidueField S) (s' : Set (ResidueField S ⊗[S] M))) := by
        rw [h]
    _ ≤ s'.card := finrank_span_finset_le_card s'
    _ ≤ s.card := Finset.card_image_le

theorem formallySmooth_localization_of_isRegularLocalRing (K : Type u) [Field K] [PerfectField K]
    (A : Type u) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (p : Ideal A) [p.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime p)] :
    Algebra.FormallySmooth K (Localization.AtPrime p) := by
  classical
  obtain ⟨n, f₀, hf₀⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K A)
  let q : Ideal (MvPolynomial (Fin n) K) := p.comap f₀
  let P := Localization.AtPrime q
  let S := Localization.AtPrime p
  let fP : P →ₐ[K] S := IsLocalization.liftAlgHom (M := q.primeCompl)
      (f := (IsScalarTower.toAlgHom K A S).comp f₀) fun x ↦ by
    simpa using IsLocalization.map_units (M := p.primeCompl) S ⟨f₀ x.1, x.2⟩
  have hf₁ : Function.Surjective fP := by
    intro x
    obtain ⟨x, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
    obtain ⟨x, rfl⟩ := hf₀ x
    obtain ⟨s, rfl⟩ := hf₀ s
    refine ⟨IsLocalization.mk' (M := q.primeCompl) P x ⟨s, hs⟩, ?_⟩
    simp [fP, IsLocalization.lift_mk', Units.mul_inv_eq_iff_eq_mul, IsUnit.liftRight]
  algebraize [fP.toRingHom]
  have : IsScalarTower K P S := IsScalarTower.of_algebraMap_eq' fP.comp_algebraMap.symm
  have hsurj : Function.Surjective (algebraMap P S) := hf₁
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) K) P := .of_isLocalization q.primeCompl
  have : Algebra.FormallySmooth K P := .comp _ (MvPolynomial (Fin n) K) _
  let eΩ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin n) K) P
  have : Module.Free P Ω[P⁄K] := .of_equiv eΩ
  have : Module.Finite P Ω[P⁄K] := .equiv eΩ
  have hnP : finrank P Ω[P⁄K] = n := by
    rw [← eΩ.finrank_eq, Module.finrank_baseChange,
      Module.finrank_eq_card_basis (KaehlerDifferential.mvPolynomialBasis K (Fin n)), Fintype.card_fin]
  have hfg : (RingHom.ker (algebraMap P S)).FG := IsNoetherian.noetherian _
  have : IsRegularLocalRing P := inferInstance
  let E : Algebra.Extension K S := { Ring := P, σ := _, algebraMap_σ := Function.surjInv_eq hsurj }
  rw [Algebra.FormallySmooth.iff_injective_lTensor_residueField E hfg]

  let ψ : ResidueField S ⊗[S] E.Cotangent →ₗ[ResidueField S] ResidueField S ⊗[S] E.CotangentSpace := E.cotangentComplex.baseChange (ResidueField S)
  let χ : ResidueField S ⊗[S] E.CotangentSpace →ₗ[ResidueField S] ResidueField S ⊗[S] Ω[S⁄K] := E.toKaehler.baseChange (ResidueField S)
  have hψ : (ψ : _ → _) = E.cotangentComplex.lTensor (ResidueField S) := LinearMap.baseChange_eq_ltensor _
  have hχ : (χ : _ → _) = E.toKaehler.lTensor (ResidueField S) := LinearMap.baseChange_eq_ltensor _
  have hex : Function.Exact ψ χ := by
    rw [hψ, hχ]; exact lTensor_exact (ResidueField S) E.exact_cotangentComplex_toKaehler E.toKaehler_surjective
  have hχs : Function.Surjective χ := by
    rw [hχ]; exact LinearMap.lTensor_surjective (ResidueField S) E.toKaehler_surjective
  rw [← hψ]

  have hfgtop : (⊤ : Submodule P E.ker).FG := IsNoetherian.noetherian ⊤
  obtain ⟨t, htc, hts⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfgtop
  rw [Submodule.spanFinrank_top] at htc
  set s : Finset E.Cotangent := t.image (Algebra.Extension.Cotangent.mk (P := E)) with hsdef
  have hs : Submodule.span S (s : Set E.Cotangent) = ⊤ := by
    rw [eq_top_iff]
    rintro c -
    obtain ⟨y, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective c
    have hy : y ∈ Submodule.span P (t : Set E.ker) := by rw [hts]; trivial
    have hy' : Algebra.Extension.Cotangent.mk y ∈ Submodule.span P (s : Set E.Cotangent) := by
      rw [hsdef, Finset.coe_image, ← Submodule.map_span]
      exact Submodule.mem_map_of_mem hy
    exact Submodule.span_le_restrictScalars P S _ hy'
  have : Module.Finite S E.Cotangent := ⟨⟨s, hs⟩⟩
  have hsrc : finrank (ResidueField S) (ResidueField S ⊗[S] E.Cotangent) ≤ (RingHom.ker (algebraMap P S)).spanFinrank :=
    (finrank_residueField_tensor_le_card s hs).trans (Finset.card_image_le.trans htc.le)

  have : Module.Free S E.CotangentSpace := inferInstanceAs (Module.Free S (S ⊗[P] Ω[P⁄K]))
  have : Module.Finite S E.CotangentSpace := inferInstanceAs (Module.Finite S (S ⊗[P] Ω[P⁄K]))
  have hmid : finrank (ResidueField S) (ResidueField S ⊗[S] E.CotangentSpace) = n := by
    rw [Module.finrank_baseChange]
    show finrank S (S ⊗[P] Ω[P⁄K]) = n
    rw [Module.finrank_baseChange, hnP]

  have : Module.Finite S Ω[S⁄K] := Module.Finite.of_surjective E.toKaehler E.toKaehler_surjective
  have : Algebra.EssFiniteType A S := .of_isLocalization _ p.primeCompl
  have : Algebra.EssFiniteType K S := .comp _ A _
  have : Algebra.EssFiniteType K (ResidueField S) := inferInstanceAs (Algebra.EssFiniteType K (S ⧸ maximalIdeal S))
  have htgt := Compat.Regularity.finrank_residueField_tensor_kaehler K S

  have : Algebra.EssFiniteType (MvPolynomial (Fin n) K) P := .of_isLocalization _ q.primeCompl
  have : Algebra.EssFiniteType K P := .comp _ (MvPolynomial (Fin n) K) _
  have : Algebra.EssFiniteType K (ResidueField P) :=
    inferInstanceAs (Algebra.EssFiniteType K (P ⧸ maximalIdeal P))
  have hPn := Compat.Regularity.finrank_residueField_tensor_kaehler K P
  rw [Module.finrank_baseChange, hnP] at hPn

  have hdS := (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance
  have hdP := (IsRegularLocalRing.iff_finrank_cotangentSpace P).mp inferInstance

  have : IsLocalHom fP := ⟨fun a ha => (IsLocalHom.of_surjective (fP : P →+* S) hf₁).map_nonunit a ha⟩
  have hres : Function.Surjective (ResidueField.mapAlgHom fP) := by
    intro z
    obtain ⟨z, rfl⟩ := residue_surjective z
    obtain ⟨w, rfl⟩ := hf₁ z
    exact ⟨residue P w, ResidueField.mapAlgHom_residue fP w⟩
  let e : ResidueField P ≃ₐ[K] ResidueField S :=
    AlgEquiv.ofBijective (ResidueField.mapAlgHom fP) ⟨(ResidueField.mapAlgHom fP).toRingHom.injective, hres⟩
  have ht : finrank (ResidueField P) Ω[ResidueField P⁄K] = finrank (ResidueField S) Ω[ResidueField S⁄K] := by
    have h1 := Compat.Regularity.finrank_kaehler_eq_trdeg K (ResidueField P)
    have h2 := Compat.Regularity.finrank_kaehler_eq_trdeg K (ResidueField S)
    have h3 := e.trdeg_eq
    exact_mod_cast (h1.trans (h3.trans h2.symm))

  have hle : ringKrullDim S ≤ ringKrullDim P := ringKrullDim_le_of_surjective (algebraMap P S) hsurj
  set dS := finrank (ResidueField S) (CotangentSpace S) with hdSdef
  set dP := finrank (ResidueField P) (CotangentSpace P) with hdPdef
  have hdle : dS ≤ dP := by
    rw [← hdS, ← hdP] at hle; exact_mod_cast hle
  have hdim : ringKrullDim P = ringKrullDim S + ((dP - dS : ℕ) : WithBot ℕ∞) := by
    rw [← hdS, ← hdP, ← Nat.cast_add]; congr 1; omega
  have hker := spanFinrank_ker_le_of_ringKrullDim_eq_add (dP - dS) (algebraMap P S) hsurj hdim

  have hrn1 := LinearMap.finrank_range_add_finrank_ker χ
  have hrn2 := LinearMap.finrank_range_add_finrank_ker ψ
  have hrχ : LinearMap.range χ = ⊤ := LinearMap.range_eq_top.mpr hχs
  rw [hrχ, finrank_top] at hrn1
  have hkχ : LinearMap.ker χ = LinearMap.range ψ := LinearMap.exact_iff.mp hex
  rw [hkχ] at hrn1
  have hA : finrank (ResidueField S) (ResidueField S ⊗[S] E.Cotangent) ≤ dP - dS := hsrc.trans hker
  have hB : finrank (ResidueField S) (ResidueField S ⊗[S] Ω[S⁄K]) + finrank (ResidueField S) (LinearMap.range ψ) = n :=
    hrn1.trans hmid
  have hC : finrank (ResidueField S) (ResidueField S ⊗[S] Ω[S⁄K]) = dS + finrank (ResidueField S) Ω[ResidueField S⁄K] := htgt
  have hD : n = dP + finrank (ResidueField P) Ω[ResidueField P⁄K] := hPn
  have hz : finrank (ResidueField S) (LinearMap.ker ψ) = 0 := by omega
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.mp hz

end Foliation.AllRanks.Global.Assembly
