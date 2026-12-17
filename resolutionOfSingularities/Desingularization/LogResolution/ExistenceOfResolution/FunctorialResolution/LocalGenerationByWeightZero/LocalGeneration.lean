import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealPullbackComparison.WeightZeroGeneration
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.FlatPullbackGeometry
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.HomogeneousSums
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.WeightSubgroups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.WeightZeroNeighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.LocalGeneration

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

private lemma pbRestrict {X Y S T : Scheme.{u}} {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
    (H : IsPullback g iY iX f) {US : S.Opens} {UT : T.Opens} {UX : X.Opens}
    (hUST : UT ≤ f ⁻¹ᵁ US) (hUSX : UX ≤ iX ⁻¹ᵁ US) :
    IsPullback (g.resLE UX (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_left)
      (iY.resLE UT (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_right)
      (iX.resLE US UX hUSX) (f.resLE US UT hUST) := by
  have hw : g.resLE UX (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_left ≫ iX.resLE US UX hUSX =
      iY.resLE UT (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) inf_le_right ≫ f.resLE US UT hUST := by
    rw [← cancel_mono US.ι]
    simp only [Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc, H.w]
  have key : ∀ s : PullbackCone (iX.resLE US UX hUSX) (f.resLE US UT hUST),
      (s.fst ≫ UX.ι) ≫ iX = (s.snd ≫ UT.ι) ≫ f := by
    intro s
    have h := congrArg (· ≫ US.ι) s.condition
    simpa only [Category.assoc, Scheme.Hom.resLE_comp_ι] using h
  have hr : ∀ s : PullbackCone (iX.resLE US UX hUSX) (f.resLE US UT hUST),
      Set.range (H.lift (s.fst ≫ UX.ι) (s.snd ≫ UT.ι) (key s)).base ⊆
        Set.range (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT).ι.base := by
    intro s
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, TopologicalSpace.Opens.mem_inf]
    constructor
    · change g.base ((H.lift (s.fst ≫ UX.ι) (s.snd ≫ UT.ι) (key s)).base y) ∈ UX
      change (H.lift (s.fst ≫ UX.ι) (s.snd ≫ UT.ι) (key s) ≫ g).base y ∈ UX
      rw [H.lift_fst]
      exact (Scheme.Opens.range_ι UX).subset ⟨s.fst.base y, rfl⟩
    · change iY.base ((H.lift (s.fst ≫ UX.ι) (s.snd ≫ UT.ι) (key s)).base y) ∈ UT
      change (H.lift (s.fst ≫ UX.ι) (s.snd ≫ UT.ι) (key s) ≫ iY).base y ∈ UT
      rw [H.lift_snd]
      exact (Scheme.Opens.range_ι UT).subset ⟨s.snd.base y, rfl⟩
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
    (fun s => IsOpenImmersion.lift (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT).ι
      (H.lift (s.fst ≫ UX.ι) (s.snd ≫ UT.ι) (key s)) (hr s)) ?_ ?_ ?_)
  · intro s
    rw [← cancel_mono UX.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      IsOpenImmersion.lift_fac, H.lift_fst]
  · intro s
    rw [← cancel_mono UT.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      IsOpenImmersion.lift_fac, H.lift_snd]
  · intro s m h1 h2
    rw [← cancel_mono (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT).ι, IsOpenImmersion.lift_fac]
    apply H.hom_ext
    · rw [H.lift_fst, ← h1]
      simp only [Category.assoc, Scheme.Hom.resLE_comp_ι]
    · rw [H.lift_snd, ← h2]
      simp only [Category.assoc, Scheme.Hom.resLE_comp_ι]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.exists_affine_neighborhood (X : Scheme.{u}) (x : X) (O : X.Opens) (hx : x ∈ O) :
    ∃ V : X.affineOpens, x ∈ V.1 ∧ V.1 ≤ O := by
  obtain ⟨W, hW, hxW, hWO⟩ := exists_isAffineOpen_mem_and_subset hx
  exact ⟨⟨W, hW⟩, hxW, hWO⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.isAffineOpen_preimage {X Y S T : Scheme.{u}} {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
    (H : IsPullback g iY iX f) {US : S.Opens} {UT : T.Opens} {UX : X.Opens}
    (hUST : UT ≤ f ⁻¹ᵁ US) (hUSX : UX ≤ iX ⁻¹ᵁ US) (hUS : IsAffineOpen US) (hUT : IsAffineOpen UT)
    (hUX : IsAffineOpen UX) : IsAffineOpen (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT) := by
  have : IsAffine US := hUS
  have : IsAffine UT := hUT
  have : IsAffine UX := hUX
  have hpq := pbRestrict H hUST hUSX
  show IsAffine (g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT).toScheme
  exact IsAffine.of_isIso hpq.isoPullback.hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.map_restrict_self {X : Scheme.{u}} {U : X.Opens} (t : Γ(X, U)) :
    X.presheaf.map (homOfLE (le_refl U)).op t = t := by
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.map_map_restrict {X : Scheme.{u}} {U V W : X.Opens} (h1 : W ≤ V) (h2 : V ≤ U) (t : Γ(X, U)) :
    X.presheaf.map (homOfLE h1).op (X.presheaf.map (homOfLE h2).op t) = X.presheaf.map (homOfLE (h1.trans h2)).op t := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl

private lemma inv_mem_wt {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) (h1 : DirectSum.IsInternal 𝒜)
    (h2 : SetLike.GradedMonoid 𝒜) {u v : A} {d : ℤ} (hu : u ∈ 𝒜 d) (huv : u * v = 1) : v ∈ 𝒜 (-d) := by
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal 𝒜 h1 h2
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.unit_inv_mem_neg 𝒜 (Units.mkOfMulEqOne u v huv) hu
  exact this

private lemma loc_surj {Y : Scheme.{u}} {P N : Y.Opens} (hP : IsAffineOpen P) (s0 : Γ(Y, P)) (hNP : N ≤ P)
    (hN : N = Y.basicOpen s0) (c : Γ(Y, N)) :
    ∃ (t : Γ(Y, P)) (m : ℕ) (v : Γ(Y, N)), Y.presheaf.map (homOfLE hNP).op s0 * v = 1 ∧
      c = Y.presheaf.map (homOfLE hNP).op t * v ^ m := by
  subst hN
  have := hP.isLocalization_basicOpen s0
  have hu : IsUnit (Y.presheaf.map (homOfLE hNP).op s0) := IsLocalization.Away.algebraMap_isUnit s0
  obtain ⟨⟨t, _, m, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers s0) c
  have h' : c * Y.presheaf.map (homOfLE hNP).op s0 ^ m = Y.presheaf.map (homOfLE hNP).op t := by
    rw [← map_pow]; exact h
  refine ⟨t, m, (hu.unit⁻¹ : (Γ(Y, Y.basicOpen s0))ˣ), hu.mul_val_inv, ?_⟩
  rw [← h', mul_assoc, ← mul_pow, hu.mul_val_inv, one_pow, mul_one]

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection_eq {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (D0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E0)
    (hD0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E0 D0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D0 = D0.U.Ifff.subschemeι ≫ D0.U.secondTowerToBase ≫ D0.q := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hD0
  show D0.φ ≫ (D0.ν ≫ D0.Er.I.subschemeι) ≫ D0.q = _
  rw [← Category.assoc, h7, Category.assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.local_generation_by_weight_zero (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.NormalizedBlowupUnique.{u}) (hNS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealPullbackComparison.LocallyGeneratedByWeightZero.{u} p := by
  intro Tr _ κ δ E E' f D D' _ _ _ _ hD hD' f' hf' h hh hY hpb _ hHom x
  classical
  have H : IsPullback hY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D) f := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.faithfullyFlat_pullback hU hNS hD hD' f' hf' h hh hY hpb
    rwa [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection_eq D hD, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection_eq D' hD'] at this
  have hgX : D.gY.IsGradedCover := hD.2.2.2.2.2.2.2.2.1
  have hgX' : D'.gY.IsGradedCover := hD'.2.2.2.2.2.2.2.2.1
  obtain ⟨US, hxUS, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.exists_affine_neighborhood E.EE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D (hY x)) ⊤ trivial
  obtain ⟨V1, hV1, hxV1⟩ := hgX.1 (hY x)
  obtain ⟨UX, hUX, hUSX, hxUX, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.exists_stable_weight_zero_neighborhood hD (hY x) V1 hV1 hxV1 US hxUS
  have hfx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' x ∈ f ⁻¹ᵁ US.1 := by
    have h1 : (hY ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D) x ∈ US.1 := hxUS
    rw [H.w] at h1
    exact h1
  obtain ⟨UT, hxUT, hUST⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.exists_affine_neighborhood E'.EE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' x) (f ⁻¹ᵁ US.1) hfx
  have hwT : ∀ y : D'.U.Ifff.subscheme, ∀ V' ∈ D'.gY.St, y ∈ V'.1 → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' y ∈ UT.1 →
      ∃ W' ∈ D'.gY.St, ∃ hW' : W'.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1, y ∈ W'.1 ∧ W'.1 ≤ V'.1 ∧
        ∀ b : Γ(E'.EE, UT.1), ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D').appLE UT.1 W'.1 hW').hom b ∈ D'.gY.wt W' 0 :=
    fun y V' hV' hyV hy0 => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.exists_stable_weight_zero_neighborhood hD' y V' hV' hyV UT hy0
  have hP : IsAffineOpen (hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.isAffineOpen_preimage H hUST hUSX US.2 UT.2 UX.2
  have hcov : ∀ y ∈ hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1, ∃ U ∈ D'.gY.St,
      ∃ _ : U.1 ≤ hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1, y ∈ U.1 := by
    intro y hy
    obtain ⟨V', hV', hyV'⟩ := hgX'.1 y
    obtain ⟨W2, hW2, hW2P, hyW2, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.exists_good_neighborhood hgX hgX' hHom hUX hwT y hy V' hV' hyV'
    exact ⟨W2, hW2, hW2P, hyW2⟩
  have hgen : ∀ t : Γ(D'.U.Ifff.subscheme, hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1), ∃ (n : ℕ)
      (c : Fin n → Γ(D'.U.Ifff.subscheme, hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1)) (d : Fin n → ℤ),
      (∀ k, c k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup D'.gY (hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) (d k)) ∧ t = ∑ k, c k := by
    intro t
    obtain ⟨n, a, b, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.generation_of_pullback H hUST hUSX US.2 UT.2 UX.2 t
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.IsSumOfHomogeneous (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup D'.gY (hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1)) _
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.isSumOfHomogeneous_sum Finset.univ _ fun k _ => ?_
    let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (D.gY.wt UX) (hgX.2.2.1 UX hUX).1 (hgX.2.2.1 UX hUX).2
    rw [← DirectSum.sum_support_decompose (D.gY.wt UX) (a k), map_sum, Finset.sum_mul]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.isSumOfHomogeneous_sum _ _ fun i _ =>
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.isSumOfHomogeneous_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.mul_mem_weightSubgroup hgX hgX' hHom hUX hwT i _ (DirectSum.decompose (D.gY.wt UX) (a k) i).2 (b k))
  have hInt := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup_isInternal hgX' hP hcov hgen
  have hxP : x ∈ hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1 := TopologicalSpace.Opens.mem_inf.mpr ⟨hxUX, hxUT⟩
  obtain ⟨W2, hW2, hW2P, hxW2⟩ := hcov x hxP
  obtain ⟨l, s, hs, hxs, hsW2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.exists_homogeneous_basicOpen_le hgX' hP hInt W2 hW2 hW2P x hxW2
  have hfind : ∃ a ∈ D.gY.wt UX l, hY x ∈ D.U.Ifff.subscheme.basicOpen a := by
    let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup D'.gY (hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1)) hInt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup_gradedMonoid hgX')
    let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (D.gY.wt UX) (hgX.2.2.1 UX hUX).1 (hgX.2.2.1 UX hUX).2
    obtain ⟨n, a, b, hsab⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.generation_of_pullback H hUST hUSX US.2 UT.2 UX.2 s
    have hs' : s = GradedRing.proj (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup D'.gY (hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1)) l s := by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ hs]
    have hsum : s = ∑ k, (hY.appLE UX.1 (hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) inf_le_left).hom
        (GradedRing.proj (D.gY.wt UX) l (a k)) *
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D').appLE UT.1 (hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) inf_le_right).hom (b k) := by
      rw [hs', hsab, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.proj_addMonoidHom_comm (D.gY.wt UX) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup D'.gY (hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1))
        (AddMonoidHom.mk' (fun a' => (hY.appLE UX.1 (hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) inf_le_left).hom a' *
          ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D').appLE UT.1 (hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) inf_le_right).hom (b k))
          (fun a1 a2 => by rw [map_add, add_mul]))
        (fun m a' ha' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.mul_mem_weightSubgroup hgX hgX' hHom hUX hwT m a' ha' (b k)) (a k) l
    have hxs' : x ∈ D'.U.Ifff.subscheme.basicOpen (∑ k, (hY.appLE UX.1 (hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1)
        inf_le_left).hom (GradedRing.proj (D.gY.wt UX) l (a k)) *
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D').appLE UT.1 (hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) inf_le_right).hom (b k)) := by
      rw [← hsum]; exact hxs
    by_contra hno
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.not_mem_basicOpen_sum Finset.univ _ x (fun k _ hk => hno ⟨GradedRing.proj (D.gY.wt UX) l (a k), ?_, ?_⟩) hxs'
    · rw [GradedRing.proj_apply]; exact SetLike.coe_mem _
    · rw [Scheme.basicOpen_mul, Scheme.basicOpen_appLE] at hk
      exact (TopologicalSpace.Opens.mem_inf.mp (TopologicalSpace.Opens.mem_inf.mp hk).1).2
  obtain ⟨a, ha, hxa⟩ := hfind
  have hWSt : D.U.Ifff.subscheme.affineBasicOpen a ∈ D.gY.St := hgX.2.2.2.2 UX hUX l a ha
  have hunit : IsUnit (D.U.Ifff.subscheme.presheaf.map (homOfLE (D.U.Ifff.subscheme.basicOpen_le a)).op a) := by
    exact D.U.Ifff.subscheme.toRingedSpace.isUnit_res_basicOpen a
  obtain ⟨ainv, hainv⟩ : ∃ v, D.U.Ifff.subscheme.presheaf.map
      (homOfLE (D.U.Ifff.subscheme.basicOpen_le a)).op a * v = 1 := ⟨_, hunit.mul_val_inv⟩
  have haW : D.U.Ifff.subscheme.presheaf.map (homOfLE (D.U.Ifff.subscheme.basicOpen_le a)).op a ∈
      D.gY.wt (D.U.Ifff.subscheme.affineBasicOpen a) l :=
    hgX.2.2.2.1 UX hUX _ hWSt (D.U.Ifff.subscheme.basicOpen_le a) l a ha
  have hainvW : ainv ∈ D.gY.wt (D.U.Ifff.subscheme.affineBasicOpen a) (-l) :=
    inv_mem_wt _ (hgX.2.2.1 _ hWSt).1 (hgX.2.2.1 _ hWSt).2 haW hainv
  have hainvU : IsUnit ainv := ⟨(Units.mkOfMulEqOne _ _ hainv)⁻¹, rfl⟩
  have hsW2' := hs W2 hW2 hW2P
  obtain ⟨N0, hN0St, hN0eq⟩ : ∃ N0 : D'.U.Ifff.subscheme.affineOpens, N0 ∈ D'.gY.St ∧
      N0.1 = D'.U.Ifff.subscheme.basicOpen s := by
    refine ⟨_, hgX'.2.2.2.2 W2 hW2 l _ hsW2', ?_⟩
    show D'.U.Ifff.subscheme.basicOpen _ = _
    rw [Scheme.basicOpen_res]
    exact inf_eq_right.mpr hsW2
  have hN0UX : N0.1 ≤ hY ⁻¹ᵁ UX.1 := by rw [hN0eq]; exact hsW2.trans (hW2P.trans inf_le_left)
  have hσ : (hY.appLE UX.1 N0.1 hN0UX).hom a ∈ D'.gY.wt N0 l := hHom.2 UX hUX N0 hN0St hN0UX l a ha
  obtain ⟨N, hNSt, hNeq⟩ : ∃ N : D'.U.Ifff.subscheme.affineOpens, N ∈ D'.gY.St ∧
      N.1 = D'.U.Ifff.subscheme.basicOpen s ⊓ hY ⁻¹ᵁ D.U.Ifff.subscheme.basicOpen a := by
    refine ⟨_, hgX'.2.2.2.2 N0 hN0St l _ hσ, ?_⟩
    show D'.U.Ifff.subscheme.basicOpen _ = _
    rw [Scheme.basicOpen_appLE, hN0eq]
  have hNW : N.1 ≤ hY ⁻¹ᵁ (D.U.Ifff.subscheme.affineBasicOpen a).1 := by rw [hNeq]; exact inf_le_right
  have hxN : x ∈ N.1 := by rw [hNeq]; exact TopologicalSpace.Opens.mem_inf.mpr ⟨hxs, hxa⟩
  refine ⟨N, hNSt, _, hWSt, hNW, hxN, fun c => ?_⟩
  have hUSW : (D.U.Ifff.subscheme.affineBasicOpen a).1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D ⁻¹ᵁ US.1 :=
    (D.U.Ifff.subscheme.basicOpen_le a).trans hUSX
  have hP' : IsAffineOpen (hY ⁻¹ᵁ (D.U.Ifff.subscheme.affineBasicOpen a).1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.isAffineOpen_preimage H hUST hUSW US.2 UT.2 (D.U.Ifff.subscheme.affineBasicOpen a).2
  have hP'P : hY ⁻¹ᵁ (D.U.Ifff.subscheme.affineBasicOpen a).1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1 ≤
      hY ⁻¹ᵁ UX.1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1 :=
    inf_le_inf_right _ (fun z hz => D.U.Ifff.subscheme.basicOpen_le a hz)
  have hNP' : N.1 ≤ hY ⁻¹ᵁ (D.U.Ifff.subscheme.affineBasicOpen a).1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1 := by
    rw [hNeq]
    exact le_inf inf_le_right (inf_le_left.trans (hsW2.trans (hW2P.trans inf_le_right)))
  have hsP' : D'.U.Ifff.subscheme.presheaf.map (homOfLE hP'P).op s ∈
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup D'.gY (hY ⁻¹ᵁ (D.U.Ifff.subscheme.affineBasicOpen a).1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) l := by
    intro U hU hUP'
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.map_map_restrict]
    exact hs U hU (hUP'.trans hP'P)
  have hiP' : (hY.appLE (D.U.Ifff.subscheme.affineBasicOpen a).1
      (hY ⁻¹ᵁ (D.U.Ifff.subscheme.affineBasicOpen a).1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) inf_le_left).hom ainv ∈
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup D'.gY (hY ⁻¹ᵁ (D.U.Ifff.subscheme.affineBasicOpen a).1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) (-l) := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.mul_mem_weightSubgroup hgX hgX' hHom hWSt hwT (-l) ainv hainvW 1
    rwa [map_one, mul_one] at this
  have hs0 : D'.U.Ifff.subscheme.presheaf.map (homOfLE hP'P).op s *
      (hY.appLE (D.U.Ifff.subscheme.affineBasicOpen a).1
        (hY ⁻¹ᵁ (D.U.Ifff.subscheme.affineBasicOpen a).1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) inf_le_left).hom ainv ∈
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup D'.gY (hY ⁻¹ᵁ (D.U.Ifff.subscheme.affineBasicOpen a).1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) 0 := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup_gradedMonoid (P := hY ⁻¹ᵁ (D.U.Ifff.subscheme.affineBasicOpen a).1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) hgX'
    have h2 := SetLike.mul_mem_graded hsP' hiP'
    rwa [add_neg_cancel] at h2
  have hNs0 : N.1 = D'.U.Ifff.subscheme.basicOpen (D'.U.Ifff.subscheme.presheaf.map (homOfLE hP'P).op s *
      (hY.appLE (D.U.Ifff.subscheme.affineBasicOpen a).1
        (hY ⁻¹ᵁ (D.U.Ifff.subscheme.affineBasicOpen a).1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) inf_le_left).hom ainv) := by
    have hb : D'.U.Ifff.subscheme.basicOpen ((hY.appLE (D.U.Ifff.subscheme.affineBasicOpen a).1
        (hY ⁻¹ᵁ (D.U.Ifff.subscheme.affineBasicOpen a).1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) inf_le_left).hom ainv) =
        (hY ⁻¹ᵁ (D.U.Ifff.subscheme.affineBasicOpen a).1 ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1) ⊓
          hY ⁻¹ᵁ D.U.Ifff.subscheme.basicOpen ainv := Scheme.basicOpen_appLE _ _ _ _ _
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_res, hb, Scheme.basicOpen_of_isUnit _ hainvU]
    refine le_antisymm (le_inf (le_inf hNP' ?_) (le_inf hNP' hNW)) ?_
    · rw [hNeq]; exact inf_le_left
    · rw [hNeq]; exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  obtain ⟨t, m, v, hrv, hct⟩ := loc_surj hP' _ hNP' hNs0 c
  have hr0 := hs0 N hNSt hNP'
  have hv0 : v ∈ D'.gY.wt N 0 := by
    have := inv_mem_wt _ (hgX'.2.2.1 N hNSt).1 (hgX'.2.2.1 N hNSt).2 hr0 hrv
    rwa [neg_zero] at this
  obtain ⟨n, A, B, htAB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.generation_of_pullback H hUST hUSW US.2 UT.2 (D.U.Ifff.subscheme.affineBasicOpen a).2 t
  have hNT : N.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D' ⁻¹ᵁ UT.1 := hNP'.trans inf_le_right
  refine ⟨n, A, fun k => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.descentProjection D').appLE UT.1 N.1 hNT).hom (B k) * v ^ m, fun k => ?_, ?_⟩
  · have := (hgX'.2.2.1 N hNSt).2
    have h2 := SetLike.mul_mem_graded (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.appLE_mem_weight_zero hgX' hwT N hNSt hNT (B k)) (SetLike.pow_mem_graded m hv0)
    rwa [smul_zero, add_zero] at h2
  · rw [hct, htAB, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map,
      mul_assoc]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.LocalGeneration
