import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AugmentationIdealComap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace AugmentationIdealFlatness
open IsLocalRing MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatRelativelyPerfectRecognition

variable {p : ℕ} [hp : Fact p.Prime]

theorem flat_atPrime_of_away {C : Type u} [CommRing C] (z : Ideal C) [z.IsPrime] (h0 : C) (hh : h0 ∉ z)
    {R : Type*} [CommRing R] (f : R →+* C) (hf : ((algebraMap C (Localization.Away h0)).comp f).Flat) :
    ((algebraMap C (Localization.AtPrime z)).comp f).Flat := by
  have hle : Submonoid.powers h0 ≤ z.primeCompl := (Submonoid.powers_le).mpr hh
  let _ := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away h0) (Localization.AtPrime z)
    (Submonoid.powers h0) z.primeCompl hle
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.Away h0) (Localization.AtPrime z)
    (Submonoid.powers h0) z.primeCompl hle
  have := IsLocalization.isLocalization_of_submonoid_le (Localization.Away h0) (Localization.AtPrime z)
    (Submonoid.powers h0) z.primeCompl hle
  have hfl : (algebraMap (Localization.Away h0) (Localization.AtPrime z)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (Localization.AtPrime z)
      (z.primeCompl.map (algebraMap C (Localization.Away h0))))
  rw [IsScalarTower.algebraMap_eq C (Localization.Away h0) (Localization.AtPrime z), RingHom.comp_assoc]
  exact hf.comp hfl

theorem map_mk_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R)
    [IsLocalRing (R ⧸ I)] : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) := by
  have hI : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [sup_eq_left.mpr (le_maximalIdeal hI)]

theorem spanFinrank_span_range_le {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (Ideal.span (Set.range v)).spanFinrank ≤ n := by
  classical
  have e : Set.range v = ((Finset.univ.image v : Finset R) : Set R) := by simp
  rw [e]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

theorem localizationFlatOverToricPolynomial (hM : MiracleFlatness.{0, u}) (hF : FlatOfFlatOverBaseAndClosedFiber.{0, 0, u}) : LocalizationFlatOverToricPolynomial.{u} p := by
  intro r Q C _ _ χ c' c'' y' y'' z _ _ H
  classical
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).mpr H.toric.1
  haveI hRn : IsNoetherianRing (AddMonoidAlgebra (ZMod p) Q) := Algebra.FiniteType.isNoetherianRing (ZMod p) _
  haveI hCn : IsNoetherianRing C := H.noeth
  set φ := toricPolynomialLift (p := p) χ (Fin.append y' y'') with hφ
  set P0 : Ideal (ToricPolynomialRing (ZMod p) Q (c' + c'')) := z.comap φ with hP0
  haveI hP0p : P0.IsPrime := Ideal.comap_isPrime φ z
  set m : Ideal (AddMonoidAlgebra (ZMod p) Q) := P0.comap MvPolynomial.C with hm
  haveI hmp : m.IsPrime := Ideal.comap_isPrime _ P0
  have hCφ : φ.comp MvPolynomial.C = monoidAlgebraLift (p := p) χ := by rw [hφ, toricPolynomialLift, eval₂Hom_comp_C]
  have hm' : m = augmentationIdeal p Q := by rw [hm, hP0, Ideal.comap_comap, hCφ, comap_monoidAlgebraLift_eq_augmentationIdeal χ z H.chi_mem]
  have hmaxz : ∀ x : C, algebraMap C (Localization.AtPrime z) x ∈ maximalIdeal (Localization.AtPrime z) ↔ x ∈ z :=
    fun x => IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime z) z x
  have hy' : ∀ i, y' i ∈ z := fun i => (hmaxz _).mp (H.rsop ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
  have hP0eq : P0 = augmentationSupParametersIdeal p Q c' c'' := comap_toricPolynomialLift_eq_augmentationSupParametersIdeal χ y' y'' z
    ((residue (Localization.AtPrime z)).comp (algebraMap C (Localization.AtPrime z)))
    (fun x => by rw [RingHom.comp_apply, residue_eq_zero_iff, hmaxz]) H.chi_mem hy' (eval₂Hom_injective_of_isPBasis _ H.pbasis)
  let A := Localization.AtPrime m
  let B := Localization.AtPrime P0
  let Cz := Localization.AtPrime z
  let fAB : A →+* B := Localization.localRingHom m P0 MvPolynomial.C rfl
  let fBC : B →+* Cz := Localization.localRingHom P0 z φ rfl
  letI : Algebra A B := fAB.toAlgebra
  letI : Algebra B Cz := fBC.toAlgebra
  letI : Algebra A Cz := (fBC.comp fAB).toAlgebra
  haveI : IsScalarTower A B Cz := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsLocalHom (algebraMap A B) := Localization.isLocalHom_localRingHom _ _ _ _
  haveI : IsLocalHom (algebraMap B Cz) := Localization.isLocalHom_localRingHom _ _ _ _
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing m.primeCompl A hRn
  haveI : IsNoetherianRing B := IsLocalization.isNoetherianRing P0.primeCompl B inferInstance
  haveI : IsNoetherianRing Cz := IsLocalization.isNoetherianRing z.primeCompl Cz hCn
  have hAB : ∀ x, fAB (algebraMap _ A x) = algebraMap _ B (MvPolynomial.C x) := fun x =>
    Localization.localRingHom_to_map _ _ _ _ x
  have hBC : ∀ x, fBC (algebraMap _ B x) = algebraMap C Cz (φ x) := fun x =>
    Localization.localRingHom_to_map _ _ _ _ x
  have hR : ∀ x, fBC (fAB (algebraMap _ A x)) = algebraMap C Cz (monoidAlgebraLift (p := p) χ x) := by
    intro x
    rw [hAB, hBC, ← RingHom.comp_apply φ MvPolynomial.C, hCφ]
  haveI : IsScalarTower (AddMonoidAlgebra (ZMod p) Q) A B := IsScalarTower.of_algebraMap_eq (fun x => by
    change _ = fAB (algebraMap _ A x)
    rw [hAB, IsScalarTower.algebraMap_apply (AddMonoidAlgebra (ZMod p) Q) (ToricPolynomialRing (ZMod p) Q (c' + c'')) B]
    rfl)
  haveI : Module.Flat (ToricPolynomialRing (ZMod p) Q (c' + c'')) B := IsLocalization.flat B P0.primeCompl
  haveI : Module.Flat (AddMonoidAlgebra (ZMod p) Q) B := Module.Flat.trans _ (ToricPolynomialRing (ZMod p) Q (c' + c'')) B
  haveI hAflB : Module.Flat A B := (Module.flat_iff_of_isLocalization A m.primeCompl B).mpr inferInstance
  letI : Algebra (AddMonoidAlgebra (ZMod p) Q) Cz := ((algebraMap C Cz).comp (monoidAlgebraLift (p := p) χ)).toAlgebra
  haveI : IsScalarTower (AddMonoidAlgebra (ZMod p) Q) A Cz := IsScalarTower.of_algebraMap_eq (fun x => (hR x).symm)
  have hRC : Module.Flat (AddMonoidAlgebra (ZMod p) Q) Cz := by
    obtain ⟨h0, hh0, hfl0⟩ := H.flat0
    exact flat_atPrime_of_away z h0 hh0 _ hfl0
  haveI hAflC : Module.Flat A Cz := (Module.flat_iff_of_isLocalization A m.primeCompl Cz).mpr hRC
  set I : Ideal B := (maximalIdeal A).map (algebraMap A B) with hI
  set J : Ideal Cz := I.map (algebraMap B Cz) with hJdef
  have hJ : J = (nonzeroChartIdeal χ).map (algebraMap C Cz) := by
    have e1 : (fBC.comp fAB).comp (algebraMap _ A) = (algebraMap C Cz).comp (monoidAlgebraLift (p := p) χ) :=
      RingHom.ext fun x => hR x
    have e2 : (augmentationIdeal p Q).map (monoidAlgebraLift (p := p) χ) = nonzeroChartIdeal χ := by
      rw [augmentationIdeal, nonzeroChartIdeal, Ideal.map_span, ← Set.range_comp]
      refine congrArg Ideal.span (congrArg Set.range (funext fun q => ?_))
      exact (monoidAlgebraLift_single χ q.1 1).trans (by rw [map_one, one_mul])
    rw [hJdef, hI, Ideal.map_map, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
    change m.map ((fBC.comp fAB).comp (algebraMap _ A)) = _
    rw [e1, ← Ideal.map_map, hm', e2]
  have hImax : I ≤ maximalIdeal B := ((local_hom_TFAE (algebraMap A B)).out 1 3).mp (inferInstance : IsLocalHom (algebraMap A B))
  have hJmax : J ≤ maximalIdeal Cz := by rw [hJ, H.rsop]; exact le_sup_left
  haveI : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hImax)
  haveI : Nontrivial (Cz ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal Cz).ne_top hJmax)
  haveI : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  haveI : IsLocalRing (Cz ⧸ J) := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let v : Fin c' → B := fun i => algebraMap (ToricPolynomialRing (ZMod p) Q (c' + c'')) B (X (Fin.castAdd c'' i))
  have hmaxB : maximalIdeal B = I ⊔ Ideal.span (Set.range v) := by
    have e3 : fAB.comp (algebraMap _ A) = (algebraMap _ B).comp MvPolynomial.C := RingHom.ext hAB
    rw [← Localization.AtPrime.map_eq_maximalIdeal,
      congrArg (Ideal.map (algebraMap (ToricPolynomialRing (ZMod p) Q (c' + c'')) B)) hP0eq, augmentationSupParametersIdeal, Ideal.map_sup, Ideal.map_span, ← Set.range_comp, hI,
      ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map]
    change _ = m.map (fAB.comp (algebraMap _ A)) ⊔ _
    rw [e3, hm']
    rfl
  have hmaxBbar : maximalIdeal (B ⧸ I) = Ideal.span (Set.range (Ideal.Quotient.mk I ∘ v)) := by
    rw [← map_mk_maximalIdeal, hmaxB, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
      Set.range_comp]
  have hmaxCbar : maximalIdeal (Cz ⧸ J) = (maximalIdeal (B ⧸ I)).map (algebraMap (B ⧸ I) (Cz ⧸ J)) := by
    rw [← map_mk_maximalIdeal, H.rsop, ← hJ, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, hmaxBbar,
      Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
    refine congrArg Ideal.span (congrArg Set.range (funext fun i => ?_))
    simp only [Function.comp_apply, v]
    rw [Ideal.Quotient.algebraMap_quotient_map_quotient]
    congr 1
    change _ = fBC (algebraMap _ B _)
    rw [hBC, hφ, toricPolynomialLift, eval₂Hom_X', Fin.append_left]
  haveI : IsLocalHom (algebraMap (B ⧸ I) (Cz ⧸ J)) :=
    ((local_hom_TFAE (algebraMap (B ⧸ I) (Cz ⧸ J))).out 1 3).mpr hmaxCbar.ge
  have hdimC : ringKrullDim (Cz ⧸ J) = ((c' : ℕ∞) : WithBot ℕ∞) :=
    (ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hJ)).trans H.dim
  haveI : IsRegularLocalRing (Cz ⧸ J) := by
    haveI := H.reg
    exact IsRegularLocalRing.of_ringEquiv (Ideal.quotEquivOfEq hJ).symm
  have hle1 : ringKrullDim (Cz ⧸ J) ≤ ringKrullDim (B ⧸ I) :=
    ringKrullDim_le_of_map_maximalIdeal (algebraMap (B ⧸ I) (Cz ⧸ J)) hmaxCbar.symm
  have hspan : ((maximalIdeal (B ⧸ I)).spanFinrank : WithBot ℕ∞) ≤ ((c' : ℕ∞) : WithBot ℕ∞) := by
    rw [hmaxBbar]
    exact_mod_cast spanFinrank_span_range_le _
  haveI : IsRegularLocalRing (B ⧸ I) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hspan.trans (hdimC ▸ hle1))
  have hdimB : ringKrullDim (B ⧸ I) = ((c' : ℕ∞) : WithBot ℕ∞) :=
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal (B ⧸ I)).trans hspan) (hdimC ▸ hle1)
  have hfield : ringKrullDim ((Cz ⧸ J) ⧸ (maximalIdeal (B ⧸ I)).map (algebraMap (B ⧸ I) (Cz ⧸ J))) = 0 := by
    rw [← hmaxCbar]
    exact ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (maximalIdeal.isMaximal (Cz ⧸ J)))
  have hfib := hM (B ⧸ I) (Cz ⧸ J) (by rw [hdimC, hdimB, hfield, add_zero])
  have hflBC : Module.Flat B Cz := hF A B Cz hfib
  have e4 : (algebraMap C Cz).comp φ = fBC.comp (algebraMap _ B) := RingHom.ext fun x => (hBC x).symm
  change ((algebraMap C Cz).comp φ).Flat
  rw [e4]
  exact (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B P0.primeCompl)).comp hflBC

end AugmentationIdealFlatness
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
