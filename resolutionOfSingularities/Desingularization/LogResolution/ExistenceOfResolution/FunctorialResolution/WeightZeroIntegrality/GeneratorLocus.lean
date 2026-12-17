import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.LocalPrincipality
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GeneratorLocus
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_comp {Y B Z : Scheme.{u}} (b : Y ⟶ B) (ι : B ⟶ Z) (I : Z.IdealSheafData) (U : Z.Opens)
    (f : Γ(Z, U)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus (b ≫ ι) I U f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus b (I.comap ι) (ι ⁻¹ᵁ U) (ι.app U f) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨W, hW, hyW, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mp hy
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mpr ⟨W, hW, hyW, ?_⟩
    rw [← Scheme.IdealSheafData.comap_comp, he, Scheme.Hom.comp_appLE]
    rfl
  · intro y hy
    obtain ⟨W, hW, hyW, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mp hy
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mpr ⟨W, hW, hyW, ?_⟩
    rw [Scheme.IdealSheafData.comap_comp, he]
    congr 2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.preimage_generatorLocus_le_comp {Y B Z : Scheme.{u}} (g : Y ⟶ B) (m : B ⟶ Z) (I : Z.IdealSheafData) (U : Z.Opens)
    (f : Γ(Z, U)) : g ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus m I U f ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus (g ≫ m) I U f := by
  intro y hy
  obtain ⟨W1, hW1, hyW1, he1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mp hy
  obtain ⟨W2, hW2, hyW2⟩ : ∃ W2 : Y.affineOpens, W2.1 ≤ g ⁻¹ᵁ W1.1 ∧ y ∈ W2.1 := by
    obtain ⟨_, ⟨W2, hW2a, rfl⟩, hyW2, hle⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hyW1 (g ⁻¹ᵁ W1.1).isOpen
    exact ⟨⟨W2, hW2a⟩, hle, hyW2⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mpr ⟨W2, fun z hz => hW1 (hW2 hz), hyW2, ?_⟩
  rw [Scheme.IdealSheafData.comap_comp, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ g W1 W2 hW2, he1,
    Ideal.map_span, Set.image_singleton]
  congr 2
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_appLE_eq_appLE_comp g m hW1 hW2 _ f

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_comp_le_preimage {Y B Z : Scheme.{u}} (g : Y ⟶ B) (m : B ⟶ Z) (I : Z.IdealSheafData) (U : Z.affineOpens)
    (f : Γ(Z, U.1)) (hf : f ∈ I.ideal U) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap m))
    (hY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap (g ≫ m))) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus (g ≫ m) I U.1 f ≤ g ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus m I U.1 f := by
  intro y hy
  obtain ⟨W', hW', hyW', he'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mp hy
  have hgy : g.base y ∈ m ⁻¹ᵁ U.1 := hW' hyW'
  obtain ⟨W1, hW1U, hgyW1, j, -, hj⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_affineOpen_principal_of_isEffectiveCartier hB hgy
  obtain ⟨W2, hW2O, hyW2, k, hknz, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_affineOpen_principal_of_isEffectiveCartier hY (O := W'.1 ⊓ g ⁻¹ᵁ W1.1) ⟨hyW', hgyW1⟩
  have hW2W' : W2 ≤ W' := fun z hz => (hW2O hz).1
  have hW2g : W2.1 ≤ g ⁻¹ᵁ W1.1 := fun z hz => (hW2O hz).2
  have hK2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ideal_comap_eq_span_appLE_of_le hW' hW2W' he'
  have hFnz := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_nonZeroDivisors_of_span_eq hknz (hK2.symm.trans hk)
  have hL2 : (I.comap (g ≫ m)).ideal W2 = Ideal.span {g.appLE W1.1 W2.1 hW2g j} := by
    rw [Scheme.IdealSheafData.comap_comp, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ g W1 W2 hW2g, hj,
      Ideal.map_span, Set.image_singleton]
  have hfb : m.appLE U.1 W1.1 hW1U f ∈ Ideal.span {j} := by
    rw [← hj, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ m U W1 hW1U]
    exact Ideal.mem_map_of_mem _ hf
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hfb
  have hpf : g.appLE W1.1 W2.1 hW2g (m.appLE U.1 W1.1 hW1U f) =
      (g ≫ m).appLE U.1 W2.1 ((show W2.1 ≤ W'.1 from hW2W').trans hW') f :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_appLE_eq_appLE_comp g m hW1U hW2g _ f
  have hjq : g.appLE W1.1 W2.1 hW2g j ∈
      Ideal.span {(g ≫ m).appLE U.1 W2.1 ((show W2.1 ≤ W'.1 from hW2W').trans hW') f} := by
    rw [← hK2, hL2]
    exact Ideal.mem_span_singleton_self _
  have hunit : IsUnit (g.appLE W1.1 W2.1 hW2g t) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isUnit_of_mul_eq_of_mem_span (v := 1) hFnz isUnit_one hjq ?_
    rw [mul_one, ← hpf, ← ht, map_mul, mul_comm]
  have hxt : g.base y ∈ B.basicOpen t := by
    have h1 : y ∈ Y.basicOpen (g.appLE W1.1 W2.1 hW2g t) := by
      rw [Y.basicOpen_of_isUnit hunit]
      exact hyW2
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res, ← Scheme.preimage_basicOpen] at h1
    exact h1.2
  have hW3 : B.affineBasicOpen t ≤ W1 := B.affineBasicOpen_le t
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mpr ⟨B.affineBasicOpen t, (B.basicOpen_le t).trans hW1U, hxt, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ideal_eq_span_map_of_le _ hW3 hj]
  have hr : m.appLE U.1 (B.basicOpen t) ((B.basicOpen_le t).trans hW1U) f =
      B.presheaf.map (homOfLE (show (B.affineBasicOpen t).1 ≤ W1.1 from hW3)).op t *
        B.presheaf.map (homOfLE (show (B.affineBasicOpen t).1 ≤ W1.1 from hW3)).op j := by
    rw [← map_mul, ht]
    have e1 := congrArg (fun φ => (ConcreteCategory.hom φ) f)
      (Scheme.Hom.appLE_map m hW1U (homOfLE (show B.basicOpen t ≤ W1.1 from hW3)).op)
    exact e1.symm
  have key := (Ideal.span_singleton_mul_left_unit (B.toRingedSpace.isUnit_res_basicOpen t)
    (B.presheaf.map (homOfLE (show (B.affineBasicOpen t).1 ≤ W1.1 from hW3)).op j)).symm
  refine key.trans ?_
  congr 2
  exact hr.symm

section
variable {S B : Scheme.{u}} {b : B ⟶ S} {K : S.IdealSheafData} {U : S.affineOpens}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ideal_comap_blowupChart_eq_span (DB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b K U) {a : Γ(S, U.1)} (ha : a ∈ K.ideal U) :
    (K.comap b).ideal ⟨DB.Bc a, DB.aff a ha⟩ = Ideal.span {b.appLE U.1 (DB.Bc a) (DB.le a) a} := by
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE K b U ⟨DB.Bc a, DB.aff a ha⟩ (DB.le a)]
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr fun k hk => ?_
    obtain ⟨t, ht⟩ := DB.dvd a ha k hk
    rw [Ideal.mem_comap, ← ht]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_eq_blowupChart (DB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b K U) {a : Γ(S, U.1)} (ha : a ∈ K.ideal U) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus b K U.1 a = DB.Bc a := by
  apply le_antisymm
  · intro y hy
    obtain ⟨W, hW, hyW, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mp hy
    obtain ⟨a', ha', hya'⟩ := DB.cov (K.ideal U) (Ideal.span_eq _) y (hW hyW)
    obtain ⟨t, ht⟩ := DB.dvd a' ha' a ha
    apply DB.bo2 a ha a' ha' t ht
    obtain ⟨s, hsle, hys⟩ := (DB.aff a' ha').exists_basicOpen_le (V := DB.Bc a' ⊓ W.1) ⟨y, hya', hyW⟩ hya'
    let W3 : B.affineOpens := ⟨B.basicOpen s, (DB.aff a' ha').basicOpen s⟩
    have h3a : W3 ≤ ⟨DB.Bc a', DB.aff a' ha'⟩ := B.basicOpen_le s
    have h3W : W3 ≤ W := fun z hz => (hsle hz).2
    have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ideal_eq_span_map_of_le _ h3a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ideal_comap_blowupChart_eq_span DB ha')
    have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ideal_comap_eq_span_appLE_of_le hW h3W he
    have hnz : B.presheaf.map (homOfLE (show W3.1 ≤ DB.Bc a' from h3a)).op
        (b.appLE U.1 (DB.Bc a') (DB.le a') a') ∈ nonZeroDivisors Γ(B, W3.1) := by
      have := (DB.aff a' ha').isLocalization_basicOpen s
      exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) Γ(B, B.basicOpen s) (DB.nzd a' ha')
    have hA : b.appLE U.1 W3.1 ((show W3.1 ≤ W.1 from h3W).trans hW) a =
        B.presheaf.map (homOfLE (show W3.1 ≤ DB.Bc a' from h3a)).op (b.appLE U.1 (DB.Bc a') (DB.le a') a') *
          B.presheaf.map (homOfLE (show W3.1 ≤ DB.Bc a' from h3a)).op t := by
      rw [← map_mul, ht]
      have e3 := congrArg (fun φ => (ConcreteCategory.hom φ) a)
        (Scheme.Hom.appLE_map b (DB.le a') (homOfLE (show W3.1 ≤ DB.Bc a' from h3a)).op)
      exact e3.symm
    have hA' : B.presheaf.map (homOfLE (show W3.1 ≤ DB.Bc a' from h3a)).op (b.appLE U.1 (DB.Bc a') (DB.le a') a') ∈
        Ideal.span {b.appLE U.1 W3.1 ((show W3.1 ≤ W.1 from h3W).trans hW) a} := by
      rw [← e2, e1]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hA'
    have hunit : IsUnit (B.presheaf.map (homOfLE (show W3.1 ≤ DB.Bc a' from h3a)).op t) := by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isUnit_of_mul_eq_of_mem_span (v := 1) hnz isUnit_one (Ideal.mul_mem_left _ c (Ideal.mem_span_singleton_self _)) ?_
      rw [mul_one, mul_assoc, ← hA, hc]
    have h1 : y ∈ B.basicOpen (B.presheaf.map (homOfLE (show W3.1 ≤ DB.Bc a' from h3a)).op t) := by
      rw [B.basicOpen_of_isUnit hunit]
      exact hys
    rw [Scheme.basicOpen_res] at h1
    exact h1.2
  · intro y hy
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_generatorLocus_iff.mpr ⟨⟨DB.Bc a, DB.aff a ha⟩, DB.le a, hy, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ideal_comap_blowupChart_eq_span DB ha⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GeneratorLocus
