import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_ideal_eq_map {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).comap f = Scheme.IdealSheafData.ofIdealTop (J.map f.appTop.hom) := by
  let ι := {V : X.affineOpens // ∃ U : Y.affineOpens, V.1 ≤ f ⁻¹ᵁ U.1}
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (ι := ι) (fun i => i.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨U, hU, hxU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
      (show f.base x ∈ (⊤ : Y.Opens) from trivial)
    obtain ⟨V, hV, hxV, hVU⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
      (show x ∈ f ⁻¹ᵁ U from hxU)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVU⟩, hxV⟩
  · rintro ⟨V, U, e⟩
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ f U V e, Scheme.IdealSheafData.ofIdealTop_ideal,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp,
      ← CommRingCat.hom_comp, Scheme.Hom.map_appLE]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.exists_pow_mul_one_sub_mem {R : Type*} [CommRing R] (I : Ideal R) (t' w f a b i : R) (hw : IsUnit w) (r0 m : ℕ)
    (h1 : (t' ^ r0 * w) ^ m = f * a) (h2 : f = i + b * (t' ^ r0 * w) ^ m) (hi : i ∈ I) :
    ∃ k, t' ^ k * (1 - a * b) ∈ I := by
  obtain ⟨v, hv⟩ := hw.pow m
  refine ⟨r0 * m, ?_⟩
  have key : t' ^ (r0 * m) * (1 - a * b) = (↑v⁻¹ : R) * (i * a) := by
    have e1 : (↑v⁻¹ : R) * (v : R) = 1 := Units.inv_mul v
    have e2 : (t' ^ r0 * w) ^ m = t' ^ (r0 * m) * (v : R) := by rw [mul_pow, ← pow_mul, hv]
    calc t' ^ (r0 * m) * (1 - a * b) = (↑v⁻¹ : R) * ((t' ^ r0 * w) ^ m * (1 - a * b)) := by
          rw [e2]; linear_combination (t' ^ (r0 * m) * (1 - a * b)) * (-e1)
      _ = (↑v⁻¹ : R) * (i * a) := by
          congr 1; linear_combination h1 + a * h2
  rw [key]
  exact I.mul_mem_left _ (I.mul_mem_right _ hi)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_span_singleton_ideal {X Y : Scheme.{u}} (f : X ⟶ Y) (t : Γ(Y, ⊤)) (V : X.affineOpens) :
    ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).comap f).ideal V =
      Ideal.span {X.presheaf.map (homOfLE le_top).op (f.appTop t)} := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_ideal_eq_map, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.closure_image_subset_range (p : ℕ) [Fact p.Prime] (hInv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerComapIsEffectiveCartier.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImageInRange.{u} p := by
  intro Tr κ Er U hb
  obtain ⟨hR, hκ, -, -, -, hπ, -, hX0r, -, hT1, -, -, hrange, -, -, hIf⟩ := hb
  have hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((Er.idealSupParamPow κ.N).comap U.firstTowerToBase) := by
    have h := hInv Tr hR 1 U.X0 ((Er.idealSupParamPow κ.N).comap U.e0) (κ.N - 1) ?_ κ.L κ.Θ1 κ.D1 U.T1 U.J1 U.K1 hT1 ?_
    · rw [← Scheme.IdealSheafData.comap_comp] at h
      exact h
    · intro V
      rw [hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_span_singleton_ideal, Ideal.span_singleton_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.idealSupParamPow, Scheme.IdealSheafData.comap_sup,
        Scheme.IdealSheafData.ideal_sup, Pi.sup_apply]
      apply le_sup_of_le_right
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_span_singleton_ideal, map_pow, map_pow]
    · rw [hX0r]; exact hκ.2.2.2.1
  intro x hx
  obtain ⟨W0, f, hxW0, -, hW0⟩ := hEC x
  set tT : Γ((U.T1.level κ.L).2.V, W0.1) := (U.T1.level κ.L).2.V.presheaf.map (homOfLE le_top).op (U.firstTowerToBase.appTop Er.T') with htT
  set ww : Γ((U.T1.level κ.L).2.V, W0.1) := (U.T1.level κ.L).2.V.presheaf.map (homOfLE le_top).op (U.firstTowerToBase.appTop Er.w) with hww
  set IR := (Er.I.comap U.firstTowerToBase).ideal W0 with hIR
  have hwu : IsUnit ww := (Er.w_unit.map _).map _
  have hsplit : ((Er.idealSupParamPow κ.N).comap U.firstTowerToBase).ideal W0 = IR ⊔ Ideal.span {(tT ^ Er.r0 * ww) ^ (κ.N - 1)} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.idealSupParamPow, Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_span_singleton_ideal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow]
  rw [hsplit] at hW0
  have htm : (tT ^ Er.r0 * ww) ^ (κ.N - 1) ∈ Ideal.span {f} := by
    rw [← hW0]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp htm
  have hf : f ∈ IR ⊔ Ideal.span {(tT ^ Er.r0 * ww) ^ (κ.N - 1)} := by
    rw [hW0]; exact Ideal.subset_span rfl
  obtain ⟨i, hi, c, hc, hic⟩ := Submodule.mem_sup.mp hf
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hc
  obtain ⟨k, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.exists_pow_mul_one_sub_mem IR tT ww f a b i hwu Er.r0 (κ.N - 1) (by rw [← ha, mul_comm])
    (by rw [← hic]) hi
  set C : Set (U.T1.level κ.L).2.V := {y | ∀ g : Γ((U.T1.level κ.L).2.V, W0.1), (∃ k, tT ^ k * g ∈ IR) →
    y ∉ (U.T1.level κ.L).2.V.basicOpen g} with hC
  have hCc : IsClosed C := by
    have : C = ⋂ (g : Γ((U.T1.level κ.L).2.V, W0.1)) (_ : ∃ k, tT ^ k * g ∈ IR),
        ((U.T1.level κ.L).2.V.basicOpen g : Set (U.T1.level κ.L).2.V)ᶜ := by
      ext y; simp [hC]
    rw [this]
    exact isClosed_iInter fun g => isClosed_iInter fun _ => ((U.T1.level κ.L).2.V.basicOpen g).isOpen.isClosed_compl
  have hRC : Set.range (U.Ifff.subschemeι ≫ U.T2.toBase κ.L' ≫ U.ι).base ⊆ C := by
    rintro _ ⟨z, rfl⟩ g ⟨k, hk⟩ hy
    set φ := U.T2.toBase κ.L' ≫ U.ι with hφ
    have hy' : U.Ifff.subschemeι.base z ∈ φ ⁻¹ᵁ (U.T1.level κ.L).2.V.basicOpen g := by
      exact hy
    have hz2W0 : U.Ifff.subschemeι.base z ∈ φ ⁻¹ᵁ W0.1 := ((U.T1.level κ.L).2.V.basicOpen_le g) hy'
    rw [Scheme.preimage_basicOpen] at hy'
    obtain ⟨V, hV, hz2V, hVle⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (U.T2.level κ.L').2.V.isBasis_affineOpens) hz2W0
    have hmem := _root_.AlgebraicGeometry.Scheme.IdealSheafData.appLE_mem_comap_ideal (Er.I.comap U.firstTowerToBase) φ W0 ⟨V, hV⟩ hVle hk
    rw [← Scheme.IdealSheafData.comap_comp] at hmem
    have hρ2 : φ ≫ U.firstTowerToBase = U.secondTowerToBase := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, hφ, Category.assoc]
    rw [hρ2, map_mul, map_pow] at hmem
    have htT' : (φ.appLE W0.1 V hVle).hom tT =
        (U.T2.level κ.L').2.V.presheaf.map (homOfLE le_top).op (U.secondTowerToBase.appTop Er.T') := by
      rw [← hρ2, htT, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
      simp [Scheme.Hom.appLE]
      rfl
    rw [htT'] at hmem
    have hg2 := (hIf ⟨V, hV⟩ _).mpr ⟨k, hmem⟩
    have hsupp : U.Ifff.subschemeι.base z ∈ (U.Ifff.support : Set (U.T2.level κ.L').2.V) := by
      rw [← U.Ifff.range_subschemeι]; exact ⟨z, rfl⟩
    have hsupp' := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hz2V).mp hsupp
    rw [Scheme.mem_zeroLocus_iff] at hsupp'
    apply hsupp' _ hg2
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res]
    exact ⟨hz2V, hy'⟩
  have hxC : x ∈ C := closure_minimal hRC hCc hx
  have hxa : x ∈ (U.T1.level κ.L).2.V.basicOpen a := by
    by_contra hxa
    apply hxC (1 - a * b) ⟨_, hk⟩
    rw [Scheme.mem_basicOpen _ _ _ hxW0] at hxa ⊢
    rw [map_sub, map_one]
    apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
    rw [mem_nonunits_iff, map_mul]
    exact fun h => hxa (isUnit_of_mul_isUnit_left h)
  rw [hrange]
  have hle : (U.T1.level κ.L).2.V.affineBasicOpen a ≤ W0 := (U.T1.level κ.L).2.V.affineBasicOpen_le a
  refine ⟨(U.T1.level κ.L).2.V.affineBasicOpen a, hxa, ?_⟩
  rw [← Scheme.IdealSheafData.map_ideal ((Er.idealSupParamPow κ.N).comap U.firstTowerToBase) hle, hsplit, hW0,
    ← Scheme.IdealSheafData.map_ideal ((Er.paramPowIdeal κ.N).comap U.firstTowerToBase) hle, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.paramPowIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_span_singleton_ideal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction,
    map_pow, map_pow, map_mul, map_mul, map_pow, map_pow, ← ha, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    Set.image_singleton, map_mul]
  have hu : IsUnit (((U.T1.level κ.L).2.V.presheaf.map (homOfLE hle).op).hom a) :=
    (U.T1.level κ.L).2.V.toRingedSpace.isUnit_res_basicOpen a
  exact (Ideal.span_singleton_mul_left_unit hu _).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
