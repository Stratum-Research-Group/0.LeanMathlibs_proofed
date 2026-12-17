import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.Coaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.EvaluationAtT
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.HomogeneousUnitsAtPrimes
open AlgebraicGeometry CategoryTheory Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.exists_homogeneous_units_at_prime {X X' S : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gX' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X') (gS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading S) (e : X' ⟶ X) (a : X ⟶ S)
    (hgX : gX.IsGradedCover) (hgX' : gX'.IsGradedCover) (hgS : gS.IsGradedCover) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX a) (hea : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX' (e ≫ a))
    {V' : X'.affineOpens} (hV' : V' ∈ gX'.St) {U : X.affineOpens} (hU : U ∈ gX.St)
    (f : Γ(X', V'.1)) (hf : X'.basicOpen f ≤ e ⁻¹ᵁ U.1) (𝔮 : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f)) [h𝔮 : 𝔮.IsPrime] :
    ∃ US1 ∈ gS.St, ∃ (dg : ℤ) (g : Γ(X', V'.1)) (dh : ℤ) (h : Γ(X, U.1)), g ∈ gX'.wt V' dg ∧ h ∈ gX.wt U dh ∧
      X'.basicOpen g ≤ (e ≫ a) ⁻¹ᵁ US1.1 ∧ X.basicOpen h ≤ a ⁻¹ᵁ US1.1 ∧
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f) (AddMonoidAlgebra.single 0 g) *
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.basicOpenToLaurentLocalization V' f (e.appLE U.1 (X'.basicOpen f) hf h) ∉ 𝔮 := by
  let ι := algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f)
  let C : Γ(X', V'.1) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V' := AddMonoidAlgebra.singleZeroRingHom
  let P : Ideal Γ(X', V'.1) := (𝔮.comap ι).comap C
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  let y := V'.2.fromSpec (⟨P, hP⟩ : PrimeSpectrum Γ(X', V'.1))
  have hfP : f ∉ P := fun h0 => h𝔮.ne_top (Ideal.eq_top_of_isUnit_mem _ h0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.isUnit_single_zero_in_localization V' f))
  have hyf : y ∈ X'.basicOpen f := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff V'.2 f _).mpr hfP
  have hyV : y ∈ V'.1 := X'.basicOpen_le f hyf
  have hey : e y ∈ U.1 := hf hyf
  obtain ⟨V1, hV1, US1, hUS1, heyV1, hV1a⟩ := ha.1 (e y)
  have hFy : (e ≫ a) y ∈ US1.1 := by
    rw [Scheme.Hom.comp_apply]; exact hV1a heyV1
  obtain ⟨W', hW', hyW', hW'V, hW'F⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_chart_le_preimage gS gX' hgS hgX' (e ≫ a) hea y US1 hUS1 hFy V' hV' hyV
  obtain ⟨dg, g, hg, hyg, hgW'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_homogeneous_basicOpen_le gX' hgX' hV' hW' hW'V y hyW'
  obtain ⟨V2, hV2, heyV2, hV2U, hV2V1⟩ := hgX.2.1 U hU V1 hV1 (e y) hey heyV1
  obtain ⟨dh, h, hh, heyh, hhV2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_homogeneous_basicOpen_le gX hgX hU hV2 hV2U (e y) heyV2
  refine ⟨US1, hUS1, dg, g, dh, h, hg, hh, hgW'.trans hW'F, hhV2.trans (hV2V1.trans hV1a), ?_⟩
  have hgq : ι (C g) ∉ 𝔮 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff V'.2 g _).mp hyg
  let hDf := V'.2.basicOpen f
  let 𝔮' : PrimeSpectrum Γ(X', X'.basicOpen f) := ⟨𝔮.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.basicOpenToLaurentLocalization V' f), Ideal.comap_isPrime _ _⟩
  have hy' : hDf.fromSpec 𝔮' = y := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_specMap_restrict V'.2 hDf (X'.basicOpen_le f) 𝔮']
    congr 1
    apply PrimeSpectrum.ext
    ext x
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.basicOpenToLaurentLocalization V' f (X'.presheaf.map (homOfLE (X'.basicOpen_le f)).op x) ∈ 𝔮 ↔ x ∈ P
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.basicOpenToLaurentLocalization_restrict]
    rfl
  have hyb : y ∈ X'.basicOpen (e.appLE U.1 (X'.basicOpen f) hf h) := by
    rw [Scheme.basicOpen_appLE]; exact ⟨hyf, heyh⟩
  have hhq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.basicOpenToLaurentLocalization V' f (e.appLE U.1 (X'.basicOpen f) hf h) ∉ 𝔮 :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff hDf _ 𝔮').mp (hy' ▸ hyb)
  intro hm
  rcases h𝔮.mem_or_mem hm with h1 | h1
  · exact hgq h1
  · exact hhq h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.exists_localization_comp_eq {X X' S : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gX' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X') (gS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading S) (e : X' ⟶ X) (a : X ⟶ S)
    (hgX : gX.IsGradedCover) (hgX' : gX'.IsGradedCover) (hgS : gS.IsGradedCover) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX a) (hea : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX' (e ≫ a))
    {V' : X'.affineOpens} (hV' : V' ∈ gX'.St) {U : X.affineOpens} (hU : U ∈ gX.St)
    [GradedRing (gX'.wt V')] [GradedRing (gX.wt U)]
    (f : Γ(X', V'.1)) (hf : X'.basicOpen f ≤ e ⁻¹ᵁ U.1) (𝔮 : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f)) [h𝔮 : 𝔮.IsPrime] :
    ∃ d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f, d ∉ 𝔮 ∧
      Spec.map (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f) (Localization.Away d))) ≫
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMapFromCoaction e V' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX'.wt V')) f ≫ a =
      Spec.map (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f) (Localization.Away d))) ≫
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMapFromTarget e V' f U hf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX.wt U)) ≫ a := by
  obtain ⟨US1, hUS1, dg, g, dh, h, hg, hh, hgF, hha, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.exists_homogeneous_units_at_prime gX gX' gS e a hgX hgX' hgS ha hea hV' hU f hf 𝔮
  refine ⟨_, hd, ?_⟩
  let ι := algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f)
  let C : Γ(X', V'.1) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V' := AddMonoidAlgebra.singleZeroRingHom
  let κ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.basicOpenToLaurentLocalization V' f
  let φf := e.appLE U.1 (X'.basicOpen f) hf
  let d := ι (C g) * κ (φf h)
  let j : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f →+* Localization.Away d := algebraMap _ _
  let θ := j.comp ι
  let E := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT θ
  let ρ' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX'.wt V')
  let ρU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX.wt U)
  have hdu : IsUnit (j d) := IsLocalization.Away.algebraMap_isUnit d
  have hν1 : IsUnit ((θ.comp C) g) :=
    isUnit_of_mul_isUnit_left (x := j (ι (C g))) (y := j (κ (φf h))) (by rw [← map_mul]; exact hdu)
  have hν2 : IsUnit (((j.comp κ).comp φf.hom) h) :=
    isUnit_of_mul_isUnit_right (x := j (ι (C g))) (y := j (κ (φf h))) (by rw [← map_mul]; exact hdu)
  let Dg : X'.affineOpens := X'.affineBasicOpen g
  have hDg : Dg ∈ gX'.St := hgX'.2.2.2.2 V' hV' dg g hg
  let Dh : X.affineOpens := X.affineBasicOpen h
  have hDh : Dh ∈ gX.St := hgX.2.2.2.2 U hU dh h hh
  letI iUS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gS.wt US1) (hgS.2.2.1 US1 hUS1).1 (hgS.2.2.1 US1 hUS1).2
  have := V'.2.isLocalization_basicOpen g
  have := U.2.isLocalization_basicOpen h
  have hgr1 : ∀ m b, b ∈ gX'.wt V' m → algebraMap Γ(X', V'.1) Γ(X', X'.basicOpen g) b ∈ gX'.wt Dg m :=
    fun m b hb => hgX'.2.2.2.1 V' hV' Dg hDg (X'.basicOpen_le g) m b hb
  have hgr2 : ∀ m b, b ∈ gX.wt U m → algebraMap Γ(X, U.1) Γ(X, X.basicOpen h) b ∈ gX.wt Dh m :=
    fun m b hb => hgX.2.2.2.1 U hU Dh hDh (X.basicOpen_le h) m b hb
  have hμ1 : IsUnit ((E.comp ((AddMonoidAlgebra.mapRingHom ℤ (θ.comp C)).comp ρ')) g) := by
    show IsUnit (E (AddMonoidAlgebra.mapRingHom ℤ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction _ g)))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_of_mem _ hg, AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT_single]
    exact hν1.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.isUnit_single_one θ dg)
  have hμ2 : IsUnit ((E.comp ((AddMonoidAlgebra.mapRingHom ℤ ((j.comp κ).comp φf.hom)).comp ρU)) h) := by
    show IsUnit (E (AddMonoidAlgebra.mapRingHom ℤ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction _ h)))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_of_mem _ hh, AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT_single]
    exact hν2.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.isUnit_single_one θ dh)
  let lam1 := IsLocalization.Away.lift (S := Γ(X', X'.basicOpen g)) g hμ1
  let kap1 := IsLocalization.Away.lift (S := Γ(X', X'.basicOpen g)) g hν1
  let lam2 := IsLocalization.Away.lift (S := Γ(X, X.basicOpen h)) h hμ2
  let kap2 := IsLocalization.Away.lift (S := Γ(X, X.basicOpen h)) h hν2
  have K1 : X'.presheaf.map (homOfLE (X'.basicOpen_le g)).op ≫ CommRingCat.ofHom lam1 =
      CommRingCat.ofHom (θ.comp ρ') := by
    ext x
    show lam1 (algebraMap Γ(X', V'.1) Γ(X', X'.basicOpen g) x) = θ (ρ' x)
    rw [IsLocalization.Away.lift_eq]
    conv_rhs => rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.eq_evalAtT_comp θ]
    rfl
  have K2 : X'.presheaf.map (homOfLE (X'.basicOpen_le g)).op ≫ CommRingCat.ofHom kap1 =
      CommRingCat.ofHom (θ.comp C) := by
    ext x
    show kap1 (algebraMap Γ(X', V'.1) Γ(X', X'.basicOpen g) x) = _
    rw [IsLocalization.Away.lift_eq]
    rfl
  have K3 : X.presheaf.map (homOfLE (X.basicOpen_le h)).op ≫ CommRingCat.ofHom lam2 =
      CommRingCat.ofHom (j.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT ι).comp ((AddMonoidAlgebra.mapRingHom ℤ (κ.comp φf.hom)).comp ρU))) := by
    ext x
    show lam2 (algebraMap Γ(X, U.1) Γ(X, X.basicOpen h) x) = j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT ι _)
    rw [IsLocalization.Away.lift_eq, ← RingHom.comp_apply j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT ι), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.comp_evalAtT]
    show E (AddMonoidAlgebra.mapRingHom ℤ _ (ρU x)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT θ (AddMonoidAlgebra.mapRingHom ℤ j (AddMonoidAlgebra.mapRingHom ℤ (κ.comp φf.hom) (ρU x)))
    rw [← RingHom.comp_apply (AddMonoidAlgebra.mapRingHom ℤ j), ← AddMonoidAlgebra.mapRingHom_comp]
    rfl
  have K4 : X.presheaf.map (homOfLE (X.basicOpen_le h)).op ≫ CommRingCat.ofHom kap2 =
      CommRingCat.ofHom ((j.comp κ).comp φf.hom) := by
    ext x
    show kap2 (algebraMap Γ(X, U.1) Γ(X, X.basicOpen h) x) = _
    rw [IsLocalization.Away.lift_eq]
    rfl
  have K5 : X'.presheaf.map (homOfLE (X'.basicOpen_le f)).op ≫ CommRingCat.ofHom (j.comp κ) =
      CommRingCat.ofHom (θ.comp C) := by
    ext x
    show j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.basicOpenToLaurentLocalization V' f (X'.presheaf.map (homOfLE (X'.basicOpen_le f)).op x)) = j (ι (C x))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.basicOpenToLaurentLocalization_restrict]
    rfl
  have hgF' : Dg.1 ≤ (e ≫ a) ⁻¹ᵁ US1.1 := hgF
  have hha' : Dh.1 ≤ a ⁻¹ᵁ US1.1 := hha
  have L1 : Spec.map (CommRingCat.ofHom j) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMapFromCoaction e V' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX'.wt V')) f ≫ a =
      Spec.map ((e ≫ a).appLE US1.1 Dg.1 hgF' ≫ CommRingCat.ofHom lam1) ≫ US1.2.fromSpec := by
    rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec (e ≫ a) US1.2 Dg.2 hgF']
    erw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.spec_map_fromSpec_eq_assoc V'.2 Dg.2 (X'.basicOpen_le g : Dg.1 ≤ V'.1) _ _ K1]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMapFromCoaction, Category.assoc]
    rw [← Spec.map_comp_assoc]
    rfl
  have L2 : Spec.map (CommRingCat.ofHom j) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMapFromTarget e V' f U hf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX.wt U)) ≫ a =
      Spec.map (a.appLE US1.1 Dh.1 hha' ≫ CommRingCat.ofHom lam2) ≫ US1.2.fromSpec := by
    rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec a US1.2 Dh.2 hha']
    erw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.spec_map_fromSpec_eq_assoc U.2 Dh.2 (X.basicOpen_le h : Dh.1 ≤ U.1) _ _ K3]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMapFromTarget, Category.assoc]
    rw [← Spec.map_comp_assoc]
    rfl
  have hκ : (e ≫ a).appLE US1.1 Dg.1 hgF' ≫ CommRingCat.ofHom kap1 = a.appLE US1.1 Dh.1 hha' ≫ CommRingCat.ofHom kap2 := by
    have : IsOpenImmersion US1.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec US1.2
    apply Spec.map_inj.mp
    apply (cancel_mono US1.2.fromSpec).mp
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec (e ≫ a) US1.2 Dg.2 hgF', IsAffineOpen.SpecMap_appLE_fromSpec a US1.2 Dh.2 hha']
    erw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.spec_map_fromSpec_eq_assoc V'.2 Dg.2 (X'.basicOpen_le g : Dg.1 ≤ V'.1) _ _ K2, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.spec_map_fromSpec_eq_assoc U.2 Dh.2 (X.basicOpen_le h : Dh.1 ≤ U.1) _ _ K4]
    have e1 : CommRingCat.ofHom ((j.comp κ).comp φf.hom) = φf ≫ CommRingCat.ofHom (j.comp κ) := rfl
    rw [e1, Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec_assoc e U.2 (V'.2.basicOpen f) hf,
      ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.spec_map_fromSpec_eq_assoc V'.2 (V'.2.basicOpen f) (X'.basicOpen_le f) _ _ K5]
  have R : (e ≫ a).appLE US1.1 Dg.1 hgF' ≫ CommRingCat.ofHom lam1 = a.appLE US1.1 Dh.1 hha' ≫ CommRingCat.ofHom lam2 := by
    ext u
    show (lam1.comp ((e ≫ a).appLE US1.1 Dg.1 hgF').hom) u = (lam2.comp (a.appLE US1.1 Dh.1 hha').hom) u
    induction u using DirectSum.Decomposition.inductionOn (gS.wt US1) with
    | zero => rw [map_zero, map_zero]
    | homogeneous u =>
      obtain ⟨u, hu⟩ := u
      rename_i k
      have h1 : (e ≫ a).appLE US1.1 Dg.1 hgF' u ∈ gX'.wt Dg k := hea.2 US1 hUS1 Dg hDg hgF' k u hu
      have h2 : a.appLE US1.1 Dh.1 hha' u ∈ gX.wt Dh k := ha.2 US1 hUS1 Dh hDh hha' k u hu
      show lam1 ((e ≫ a).appLE US1.1 Dg.1 hgF' u) = lam2 (a.appLE US1.1 Dh.1 hha' u)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.awayLift_of_mem_of_isInternal (B' := Γ(X', X'.basicOpen g)) (gX'.wt V') (gX'.wt Dg) (hgX'.2.2.1 Dg hDg).1 (hgX'.2.2.1 Dg hDg).2 g hgr1 E (θ.comp C) hν1 hμ1 h1,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.awayLift_of_mem_of_isInternal (B' := Γ(X, X.basicOpen h)) (gX.wt U) (gX.wt Dh) (hgX.2.2.1 Dh hDh).1 (hgX.2.2.1 Dh hDh).2 h hgr2 E ((j.comp κ).comp φf.hom) hν2 hμ2 h2]
      exact congrArg (fun c => E (AddMonoidAlgebra.single k c))
        (congrArg (fun φ : Γ(S, US1.1) ⟶ CommRingCat.of (Localization.Away d) => φ.hom u) hκ)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact L1.trans ((congrArg (fun φ => Spec.map φ ≫ US1.2.fromSpec) R).trans L2.symm)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.HomogeneousUnitsAtPrimes
