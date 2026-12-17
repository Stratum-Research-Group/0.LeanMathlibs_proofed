import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.Coaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LaurentReducedness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LocalSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.ReducedSpectra
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousPartPoints
open AlgebraicGeometry CategoryTheory Opposite

universe u

section

variable {n : ℕ} {X X' S : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gX' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X') (gS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading S) (e : X' ⟶ X) (a : X ⟶ S)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.homogeneousPartPoint {A : CommRingCat.{u}} (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜] (P : Spec A) : Spec A :=
  (⟨(P.asIdeal.homogeneousCore 𝒜).toIdeal, Ideal.IsPrime.homogeneousCore (𝒜 := 𝒜) P.2⟩ : PrimeSpectrum A)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_prime_over_homogeneousPart {A : Type u} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜] (P : Ideal A) [P.IsPrime] :
    ∃ Q0 : Ideal (AddMonoidAlgebra A ℤ), Q0.IsPrime ∧ Q0.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction 𝒜) = (P.homogeneousCore 𝒜).toIdeal ∧
      Q0.comap AddMonoidAlgebra.singleZeroRingHom = P := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitDomain_isDomain P
  let θ : AddMonoidAlgebra A ℤ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P :=
    (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P)).comp (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk P))
  refine ⟨RingHom.ker θ, RingHom.ker_isPrime θ, ?_, ?_⟩
  · ext x
    rw [Ideal.mem_comap, RingHom.mem_ker, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.orbitMap_eq_zero_iff 𝒜 P x]
    rfl
  · ext x
    rw [Ideal.mem_comap, RingHom.mem_ker]
    show algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P) (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk P)
      (AddMonoidAlgebra.single 0 x)) = 0 ↔ _
    rw [AddMonoidAlgebra.mapRingHom_single, ← map_zero (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P)),
      (IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitDomain P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.OrbitField P)).eq_iff, AddMonoidAlgebra.single_eq_zero,
      Ideal.Quotient.eq_zero_iff_mem]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.image_mem_of_homogeneousPart_mem (hgX : gX.IsGradedCover) (hgX' : gX'.IsGradedCover) (hgS : gS.IsGradedCover) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX a)
    (hea : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX' (e ≫ a)) [IsReduced X'] (hn : ∀ x : X', ((n : ℕ) : X'.presheaf.stalk x) ≠ 0)
    (hmono : ∀ (Z : Scheme.{u}) (b1 b2 : Z ⟶ X), IsReduced Z → (∀ z : Z, ((n : ℕ) : Z.presheaf.stalk z) ≠ 0) →
      b1 ≫ a = b2 ≫ a → b1 = b2)
    {W : X.affineOpens} (hW : W ∈ gX.St) {US : S.affineOpens} (hUS : US ∈ gS.St) (hWa : W.1 ≤ a ⁻¹ᵁ US.1)
    {V' : X'.affineOpens} (hV' : V' ∈ gX'.St) (hV'a : V'.1 ≤ (e ≫ a) ⁻¹ᵁ US.1) (P : Spec Γ(X', V'.1))
    (hP : e (V'.2.fromSpec (@_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.homogeneousPartPoint _ (gX'.wt V')
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gX'.wt V') (hgX'.2.2.1 V' hV').1 (hgX'.2.2.1 V' hV').2) P)) ∈ W.1) :
    e (V'.2.fromSpec P) ∈ W.1 := by
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gX'.wt V') (hgX'.2.2.1 V' hV').1 (hgX'.2.2.1 V' hV').2
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gX.wt W) (hgX.2.2.1 W hW).1 (hgX.2.2.1 W hW).2
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gS.wt US) (hgS.2.2.1 US hUS).1 (hgS.2.2.1 US hUS).2
  let Pc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.homogeneousPartPoint (gX'.wt V') P
  have hmem : V'.2.fromSpec Pc ∈ e ⁻¹ᵁ W.1 := hP
  have hmemV : V'.2.fromSpec Pc ∈ V'.1 := by
    have : V'.2.fromSpec Pc ∈ Set.range V'.2.fromSpec := ⟨_, rfl⟩
    rwa [V'.2.range_fromSpec] at this
  obtain ⟨a0, hba, ha0⟩ := V'.2.exists_basicOpen_le (⟨_, hmem⟩ : (e ⁻¹ᵁ W.1 : X'.Opens)) hmemV
  have ha0P : a0 ∉ Pc.asIdeal := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff V'.2 a0 Pc).mp ha0
  let c' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX'.wt V')
  let R := Localization.Away (c' a0)
  let ιR := algebraMap (AddMonoidAlgebra Γ(X', V'.1) ℤ) R
  have hloc := V'.2.isLocalization_basicOpen a0
  have hunit : IsUnit ((ιR.comp c') a0) := IsLocalization.Away.algebraMap_isUnit (c' a0)
  let lift : Γ(X', X'.basicOpen a0) →+* R := IsLocalization.Away.lift a0 hunit
  have hlift : ∀ x : Γ(X', V'.1), lift (algebraMap Γ(X', V'.1) Γ(X', X'.basicOpen a0) x) = ιR (c' x) :=
    fun x => IsLocalization.lift_eq _ x
  let M1 : Γ(X, W.1) →+* R := lift.comp (e.appLE W.1 (X'.basicOpen a0) hba).hom
  let M3 : Γ(X, W.1) →+* R := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalInverseT ιR).comp ((AddMonoidAlgebra.mapRingHom ℤ M1).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX.wt W)))
  let pr : Γ(X', V'.1) →+* R := ιR.comp AddMonoidAlgebra.singleZeroRingHom
  let aW := (a.appLE US.1 W.1 hWa).hom
  let aE := ((e ≫ a).appLE US.1 V'.1 hV'a).hom
  have gA : ∀ m x, x ∈ gS.wt US m → aW x ∈ gX.wt W m := fun m x hx => ha.2 US hUS W hW hWa m x hx
  have gE : ∀ m x, x ∈ gS.wt US m → aE x ∈ gX'.wt V' m := fun m x hx => hea.2 US hUS V' hV' hV'a m x hx
  have hres : ∀ σ, (e.appLE W.1 (X'.basicOpen a0) hba) (aW σ) =
      algebraMap Γ(X', V'.1) Γ(X', X'.basicOpen a0) (aE σ) := by
    intro σ
    show (a.appLE US.1 W.1 hWa ≫ e.appLE W.1 (X'.basicOpen a0) hba) σ =
      ((e ≫ a).appLE US.1 V'.1 hV'a ≫ X'.presheaf.map (homOfLE (X'.basicOpen_le a0)).op) σ
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_map]
  have key : ∀ σ, M3 (aW σ) = pr (aE σ) := by
    intro σ
    induction σ using DirectSum.Decomposition.inductionOn (gS.wt US) with
    | zero => simp
    | homogeneous x =>
      obtain ⟨x, hx⟩ := x
      rename_i m
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalInverseT ιR (AddMonoidAlgebra.mapRingHom ℤ M1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX.wt W) (aW x))) =
        ιR (AddMonoidAlgebra.single 0 (aE x))
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_of_mem (gX.wt W) (gA m x hx), AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.evalInverseT_single]
      show lift (e.appLE W.1 (X'.basicOpen a0) hba (aW x)) * _ = _
      rw [hres, hlift, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_of_mem (gX'.wt V') (gE m x hx), ← map_mul, AddMonoidAlgebra.single_mul_single,
        add_neg_cancel, mul_one]
    | add x y hx hy => simp only [map_add, hx, hy]
  let b1 : Spec (CommRingCat.of R) ⟶ X := Spec.map (CommRingCat.ofHom M3) ≫ W.2.fromSpec
  let b2 : Spec (CommRingCat.of R) ⟶ X := Spec.map (CommRingCat.ofHom pr) ≫ V'.2.fromSpec ≫ e
  have hb : b1 ≫ a = b2 ≫ a := by
    simp only [b1, b2, Category.assoc]
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec a US.2 W.2 hWa,
      ← IsAffineOpen.SpecMap_appLE_fromSpec (e ≫ a) US.2 V'.2 hV'a, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2
    apply CommRingCat.hom_ext
    exact RingHom.ext key
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.laurent_isReduced (A := Γ(X', V'.1))
  have hnzR : ∀ x : R, (n : R) * x = 0 → x = 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.localization_eq_zero_of_natCast_mul (c' a0) n (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.laurent_eq_zero_of_natCast_mul n (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.eq_zero_of_natCast_mul_eq_zero V'.2 n hn))
  obtain ⟨hred, hnR⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.spec_reduced_and_char_ne_zero (n := n) R hnzR
  have hb12 := hmono _ b1 b2 hred hnR hb
  have hPp : P.asIdeal.IsPrime := P.2
  obtain ⟨Q0, hQ0, hQc, hQs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_prime_over_homogeneousPart (gX'.wt V') P.asIdeal
  have hca0 : c' a0 ∉ Q0 := fun h => ha0P (by
    change a0 ∈ (P.asIdeal.homogeneousCore (gX'.wt V')).toIdeal
    rw [← hQc]; exact h)
  have hd : Disjoint (Submonoid.powers (c' a0) : Set (AddMonoidAlgebra Γ(X', V'.1) ℤ)) Q0 := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hca0 (hQ0.mem_of_pow_mem k hk)
  have hQ : (Q0.map ιR).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ R Q0 hQ0 hd
  have hQQ : (Q0.map ιR).comap ιR = Q0 :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (c' a0)) R hQ0 hd
  let q : Spec (CommRingCat.of R) := (⟨Q0.map ιR, hQ⟩ : PrimeSpectrum R)
  have hq2 : Spec.map (CommRingCat.ofHom pr) q = P := by
    apply PrimeSpectrum.ext
    show (Q0.map ιR).comap pr = P.asIdeal
    rw [show pr = ιR.comp AddMonoidAlgebra.singleZeroRingHom from rfl, ← Ideal.comap_comap, hQQ, hQs]
  have h1 : b1 q ∈ W.1 := by
    have : W.2.fromSpec (Spec.map (CommRingCat.ofHom M3) q) ∈ Set.range W.2.fromSpec := ⟨_, rfl⟩
    rw [W.2.range_fromSpec] at this
    show (Spec.map (CommRingCat.ofHom M3) ≫ W.2.fromSpec) q ∈ W.1
    rw [Scheme.Hom.comp_apply]; exact this
  rw [hb12] at h1
  simpa only [b2, Scheme.Hom.comp_apply, hq2] using h1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousPartPoints
