import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.TorsionFreeness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.TwistCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.SubschemeRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.SmallOpens
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_comp_eq {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U0 : Z.Opens) (W : X.Opens)
    (h : W ≤ f ⁻¹ᵁ (g ⁻¹ᵁ U0)) (z : Γ(Z, U0)) :
    (f ≫ g).appLE U0 W h z = X.presheaf.map (homOfLE h).op (f.app _ (g.app U0 z)) := by
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_eq_of_eq {X Y : Scheme.{u}} {f f' : X ⟶ Y} (e : f = f') (U0 : Y.Opens) (W : X.Opens)
    (h : W ≤ f ⁻¹ᵁ U0) : f.appLE U0 W h = f'.appLE U0 W (e ▸ h) := by
  subst e; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_top_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (W : X.Opens) (z : Γ(Y, ⊤)) :
    f.appLE ⊤ W le_top z = X.presheaf.map (homOfLE le_top).op (f.appTop z) := rfl

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.weights_of_isUp {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE}
    {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))} (hT : Er.T' = t.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0))
    (hw : Er.w = t.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1)) {Z : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Z) (f : Z ⟶ Er.EE)
    (hc : c.IsWeightedOver Er q f) (U0 : E.EE.affineOpens) (W : Z.affineOpens) (hW : W ∈ c.charts)
    (h : W.1 ≤ f ⁻¹ᵁ (q ⁻¹ᵁ U0.1)) :
    (∀ g : Γ(E.EE, U0.1), (f ≫ q).appLE U0.1 W.1 h g ∈ c.weight W 0) ∧
    (f ≫ t).appLE ⊤ W.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) ∈ c.weight W 1 ∧
    (f ≫ t).appLE ⊤ W.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) ∈ c.weight W (-(Er.r0 : ℤ)) := by
  obtain ⟨h0, h1, h2⟩ := hc.2 U0 W hW h
  refine ⟨fun g => ?_, ?_, ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_comp_eq]; exact h0 g
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_top_eq, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← hT]; exact h1
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_top_eq, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← hw]; exact h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.coaction_compat_on_small_opens {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE}
    {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))}
    (hP : IsPullback q t (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0)) (hT : Er.T' = t.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0))
    (hw : Er.w = t.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1))
    {Nu Y : Scheme.{u}} (ν : Nu ⟶ Er.I.subscheme) (φ : Y ⟶ Nu) (fY : Y ⟶ Er.EE)
    (hφ : φ ≫ ν ≫ Er.I.subschemeι = fY)
    [IsIso (ν ∣_ Er.I.subscheme.basicOpen (Er.I.subschemeι.appTop Er.T'))]
    (cN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Nu) (hcN : cN.IsAdmissible) (hNu : cN.IsWeightedOver Er q (ν ≫ Er.I.subschemeι))
    (cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y) (hcY : cY.IsAdmissible) (hYu : cY.IsWeightedOver Er q fY)
    (htf : ∀ (V : Y.Opens) (a : Γ(Y, V)), Y.presheaf.map (homOfLE le_top).op (fY.appTop Er.T') * a = 0 → a = 0)
    (U0 : E.EE.affineOpens) (W : Nu.affineOpens) (hW : W ∈ cN.charts)
    (hW0 : W.1 ≤ (ν ≫ Er.I.subschemeι) ⁻¹ᵁ (q ⁻¹ᵁ U0.1))
    (V : Y.affineOpens) (hV : V ∈ cY.charts) (hVW : V.1 ≤ φ ⁻¹ᵁ W.1) (x : Γ(Nu, W.1)) (l : ℤ) :
    (cY.coaction V (φ.appLE W.1 V.1 hVW x)).coeff l = φ.appLE W.1 V.1 hVW ((cN.coaction W x).coeff l) := by
  let τW : Γ(Nu, W.1) := Nu.presheaf.map (homOfLE le_top).op ((ν ≫ Er.I.subschemeι).appTop Er.T')
  have hV0 : V.1 ≤ fY ⁻¹ᵁ (q ⁻¹ᵁ U0.1) := by
    intro y hy
    have := hW0 (hVW hy)
    rw [← hφ]; exact this
  let τV : Γ(Y, V.1) := Y.presheaf.map (homOfLE le_top).op (fY.appTop Er.T')
  have hτWw : τW ∈ cN.weight W 1 := (hNu.2 U0 W hW hW0).2.1
  have hτVw : τV ∈ cY.weight V 1 := (hYu.2 U0 V hV hV0).2.1
  have hψτ : φ.appLE W.1 V.1 hVW τW = τV := by
    change φ.appLE W.1 V.1 hVW (Nu.presheaf.map (homOfLE le_top).op ((ν ≫ Er.I.subschemeι).appTop Er.T')) =
      Y.presheaf.map (homOfLE le_top).op (fY.appTop Er.T')
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE, ← hφ]
    rfl
  let W' : Nu.affineOpens := Nu.affineBasicOpen τW
  have hW' : W' ∈ cN.charts := hcN.2.2.2.2.2 W hW 1 τW hτWw
  let V' : Y.affineOpens := Y.affineBasicOpen τV
  have hV' : V' ∈ cY.charts := hcY.2.2.2.2.2 V hV 1 τV hτVw
  have hW'W : W'.1 ≤ W.1 := Nu.basicOpen_le τW
  have hV'V : V'.1 ≤ V.1 := Y.basicOpen_le τV
  have hV'W' : V'.1 ≤ φ ⁻¹ᵁ W'.1 := by
    intro y hy
    change y ∈ φ ⁻¹ᵁ Nu.basicOpen τW
    rw [Scheme.preimage_basicOpen]
    have : y ∈ Y.basicOpen (Y.presheaf.map (homOfLE hVW).op (φ.app W.1 τW)) := by
      have hy' : y ∈ Y.basicOpen τV := hy
      rw [← hψτ] at hy'; exact hy'
    rw [Scheme.basicOpen_res] at this
    exact this.2
  have hUO : W'.1 ≤ ν ⁻¹ᵁ Er.I.subscheme.basicOpen (Er.I.subschemeι.appTop Er.T') := by
    intro x hx
    rw [Scheme.preimage_basicOpen_top]
    have hx' : x ∈ Nu.basicOpen τW := hx
    rw [Scheme.basicOpen_res] at hx'
    exact hx'.2
  have hU0' : W'.1 ≤ (ν ≫ Er.I.subschemeι) ⁻¹ᵁ (q ⁻¹ᵁ U0.1) := hW'W.trans hW0
  obtain ⟨hN0, hN1, hN2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.weights_of_isUp hT hw cN _ hNu U0 W' hW' hU0'
  obtain ⟨hY0, hY1, hY2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.weights_of_isUp hT hw cY fY hYu U0 V' hV' (hV'V.trans hV0)
  have eq : (ν ≫ Er.I.subschemeι) ≫ q = ν ≫ Er.I.subschemeι ≫ q := Category.assoc _ _ _
  have et : (ν ≫ Er.I.subschemeι) ≫ t = ν ≫ Er.I.subschemeι ≫ t := Category.assoc _ _ _
  have eYq : fY ≫ q = φ ≫ ν ≫ Er.I.subschemeι ≫ q := by rw [← hφ]; simp only [Category.assoc]
  have eYt : fY ≫ t = φ ≫ ν ≫ Er.I.subschemeι ≫ t := by rw [← hφ]; simp only [Category.assoc]
  have hcore := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.coaction_eq_of_pullback hP ν φ _ cN cY U0 W' hUO hU0' V' hV'W'
    (fun g => by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_eq_of_eq eq]; exact hN0 g)
    (by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_eq_of_eq et]; exact hN1) (by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_eq_of_eq et]; exact hN2)
    (fun g => by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_eq_of_eq eYq]; exact hY0 g)
    (by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_eq_of_eq eYt]; exact hY1) (by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_eq_of_eq eYt]; exact hY2)
  have key : Y.presheaf.map (homOfLE hV'V).op ((cY.coaction V (φ.appLE W.1 V.1 hVW x)).coeff l -
      φ.appLE W.1 V.1 hVW ((cN.coaction W x).coeff l)) = 0 := by
    rw [map_sub, sub_eq_zero, ← hcY.2.2.2.2.1 V hV V' hV' hV'V, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_appLE_of_le φ hW'W hV'V hVW hV'W',
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_appLE_of_le φ hW'W hV'V hVW hV'W']
    have := congrArg (fun g => (g (Nu.presheaf.map (homOfLE hW'W).op x)).coeff l) hcore
    simp only [RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom] at this
    rw [this, hcN.2.2.2.2.1 W hW W' hW' hW'W x l]
  obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact Y V.2.isCompact _ τV key
  rw [← sub_eq_zero]
  induction n with
  | zero => simpa using hn
  | succ n ih => exact ih (htf V.1 _ (by rw [← mul_assoc, ← pow_succ']; exact hn))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.SmallOpens
