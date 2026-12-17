import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.BlowupGluing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.SmoothLinkInvariants
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.hom_to_spec_zmod_ext {p : ℕ} [Fact p.Prime] {X : Scheme.{u}} (a b : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p))) : a = b := by
  apply ext_to_Spec
  ext x
  have key : x = ((x.down.val : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) := by
    obtain ⟨y⟩ := x
    apply ULift.ext
    show y = (((y.val : ℕ) : ULift.{u} (ZMod p))).down
    rw [ULift.down_natCast]
    simp
  rw [key, map_natCast, map_natCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isNormalizedBlowup_iso_comp {S W W' : Scheme.{u}} {π : W ⟶ S} {I : S.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I) (e : W' ≅ W) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (e.hom ≫ π) I := by
  obtain ⟨B, b, ν, hb, hc, hf, hn, U, hd, hi, hp⟩ := h
  refine ⟨B, b, e.hom ≫ ν, hb, by rw [Category.assoc, hc], ?_, ?_, U, hd, ?_, ?_⟩
  · have := hf
    infer_instance
  · intro x
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.normal_stalk_iff_of_isIso_stalkMap e.hom x).1 (hn (e.hom x))
  · rw [morphismRestrict_comp]
    have h1 : IsIso (e.hom ∣_ ν ⁻¹ᵁ U) := inferInstance
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 hi
  · have hi1 : ∀ z, e.hom.base (e.inv.base z) = z := fun z => by
      rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl
    have hi2 : ∀ z, e.inv.base (e.hom.base z) = z := fun z => by
      rw [← Scheme.Hom.comp_apply, e.hom_inv_id]; rfl
    show Dense (e.hom.base ⁻¹' (ν.base ⁻¹' (U : Set B)))
    have : e.hom.base ⁻¹' (ν.base ⁻¹' (U : Set B)) = e.inv.base '' (ν.base ⁻¹' (U : Set B)) := by
      ext y
      constructor
      · intro hy
        exact ⟨e.hom.base y, hy, hi2 y⟩
      · rintro ⟨z, hz, rfl⟩
        show ν.base (e.hom.base (e.inv.base z)) ∈ (U : Set B)
        rw [hi1]
        exact hz
    rw [this]
    have hsurj : Function.Surjective e.inv.base := fun z => ⟨e.hom.base z, hi2 z⟩
    exact hsurj.denseRange.dense_image e.inv.base.hom.continuous hp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isNormalizedBlowup_of_isPullback {X X' W W' : Scheme.{u}} {ν : W ⟶ X} {ν' : W' ⟶ X'} {g : W' ⟶ W} {f : X' ⟶ X}
    [Smooth f] [IsLocallyNoetherian X] {K : X.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K) (hsq : IsPullback g ν' ν f) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν' (K.comap f) := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.normalized_blowup_smooth_base_change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change X X' W ν K f h
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isNormalizedBlowup_iso_comp h1 hsq.isoPullback
  rwa [IsPullback.isoPullback_hom_snd] at h2

section
variable {p : ℕ} [Fact p.Prime] {s : ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tower_comap_of_smooth (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T) {V V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)} (h : V'.X ⟶ V.X) (hh : Smooth h)
    {B : Fin s → Set V.X} {I : V.X.IdealSheafData} (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B I)
    {B' : Fin s → Set V'.X} {I' : V'.X.IdealSheafData} (hB : ∀ n, B' n = h ⁻¹' B n) (hI' : I' = I.comap h) :
    ∃ g : ∀ i, (T V' B' I').Y i ⟶ (T V B I).Y i, ∀ i,
      IsPullback (g i) ((T V' B' I').p i) ((T V B I).p i) h ∧ (T V' B' I').c i = ((T V B I).c i).comap (g i) ∧
      ∀ n, (T V' B' I').B i n = g i ⁻¹' (T V B I).B i n := by
  obtain rfl : B' = fun n => h ⁻¹' B n := funext hB
  subst hI'
  obtain ⟨g, hg⟩ := hT.2 V V' h hh (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.hom_to_spec_zmod_ext _ _) B I hI
  exact ⟨g, fun i => ⟨(hg i).1, (hg i).2.2.2.1, (hg i).2.2.2.2⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.centerNorm_comap_of_smooth (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T) {V V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)} (h : V'.X ⟶ V.X) (hh : Smooth h)
    {B : Fin s → Set V.X} {I : V.X.IdealSheafData} (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B I)
    {B' : Fin s → Set V'.X} {I' : V'.X.IdealSheafData} (hB : ∀ n, B' n = h ⁻¹' B n) (hI' : I' = I.comap h)
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (ρ : Spec (CommRingCat.of O) ⟶ V'.X) (i : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T V' B' I') i ρ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T V B I) i (ρ ≫ h) := by
  obtain rfl : B' = fun n => h ⁻¹' B n := funext hB
  subst hI'
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.center_norm_smooth_pullback p s T hT V V' h hh (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.hom_to_spec_zmod_ext _ _) B I hI O Vp ρ i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.IsSmoothLink.symm {O : Type u} [CommRing O] {V V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)}
    {B : Fin s → Set V.X} {Jb : V.X.IdealSheafData} {B' : Fin s → Set V'.X} {Jb' : V'.X.IdealSheafData}
    {ρb : Spec (CommRingCat.of O) ⟶ V.X} {ρb' : Spec (CommRingCat.of O) ⟶ V'.X}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.IsSmoothLink B Jb B' Jb' ρb ρb') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.IsSmoothLink B' Jb' B Jb ρb' ρb := by
  obtain ⟨h1, h2, R, a, b, ρ, ha, hb, hc, hJ, hρa, hρb⟩ := hL
  exact ⟨h2, h1, R, b, a, ρ, hb, ha, fun m => (hc m).symm, hJ.symm, hρb, hρa⟩

variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.centerNorm_eq_of_isSmoothLink (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)}
    {B : Fin s → Set V.X} {Jb : V.X.IdealSheafData} {B' : Fin s → Set V'.X} {Jb' : V'.X.IdealSheafData}
    {ρb : Spec (CommRingCat.of O) ⟶ V.X} {ρb' : Spec (CommRingCat.of O) ⟶ V'.X}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.IsSmoothLink B Jb B' Jb' ρb ρb') (i : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T V B Jb) i ρb = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerCenterNorm Vp (T V' B' Jb') i ρb' := by
  obtain ⟨h1, h2, R, a, b, ρ, ha, hb, hc, hJ, rfl, rfl⟩ := hL
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.centerNorm_comap_of_smooth hT a ha h1 (B' := fun n => a ⁻¹' B n) (I' := Jb.comap a) (fun n => rfl) rfl,
    ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.centerNorm_comap_of_smooth hT b hb h2 (B' := fun n => a ⁻¹' B n) (I' := Jb.comap a) (fun n => hc n) hJ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tower_gauge_eq_of_isSmoothLink (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    {S S' : Type u} [CommRing S] [CommRing S'] {n n' : ℕ} {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'}
    {L : Fin s → Finset (Fin n)} {L' : Fin s → Finset (Fin n')} {tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S} {tb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S'}
    {Jb : tb.Vb.X.IdealSheafData} {Jb' : tb'.Vb.X.IdealSheafData}
    {ρb : Spec (CommRingCat.of O) ⟶ tb.Vb.X} {ρb' : Spec (CommRingCat.of O) ⟶ tb'.Vb.X}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.IsSmoothLink (tb.colour C L) Jb (tb'.colour C' L') Jb' ρb ρb') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltWindowNorm T Θ C L tb Jb Vp ρb = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltWindowNorm T Θ C' L' tb' Jb' Vp ρb' := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltWindowNorm
  exact Finset.prod_congr rfl (fun i _ => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.centerNorm_eq_of_isSmoothLink hT Vp hL i])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.color_eq_of_isSmoothLink (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T) {V V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p)}
    {B : Fin s → Set V.X} {Jb : V.X.IdealSheafData} {B' : Fin s → Set V'.X} {Jb' : V'.X.IdealSheafData}
    {ρb : Spec (CommRingCat.of O) ⟶ V.X} {ρb' : Spec (CommRingCat.of O) ⟶ V'.X}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.IsSmoothLink B Jb B' Jb' ρb ρb') (m c : ℕ)
    (hρ : ∃ ρm : Spec (CommRingCat.of O) ⟶ (T V B Jb).Y m, ρm ≫ (T V B Jb).p m = ρb ∧
      ∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of O))) → ρm.base x ∈ (T V B Jb).B m c) :
    ∃ ρm : Spec (CommRingCat.of O) ⟶ (T V' B' Jb').Y m, ρm ≫ (T V' B' Jb').p m = ρb' ∧
      ∀ x, IsClosed ({x} : Set (Spec (CommRingCat.of O))) → ρm.base x ∈ (T V' B' Jb').B m c := by
  obtain ⟨ρm, hρm, hcl⟩ := hρ
  obtain ⟨h1, h2, R, a, b, ρ, ha, hb, hc, hJ, rfl, rfl⟩ := hL
  obtain ⟨g1, hg1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tower_comap_of_smooth hT a ha h1 (B' := fun n => a ⁻¹' B n) (I' := Jb.comap a) (fun n => rfl) rfl
  obtain ⟨g2, hg2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tower_comap_of_smooth hT b hb h2 (B' := fun n => a ⁻¹' B n) (I' := Jb.comap a) (fun n => hc n) hJ
  let ρR := (hg1 m).1.lift ρm ρ hρm
  refine ⟨ρR ≫ g2 m, ?_, ?_⟩
  · rw [Category.assoc, (hg2 m).1.w, ← Category.assoc, IsPullback.lift_snd]
  · intro x hx
    have hx1 : ρR.base x ∈ (T R (fun n => a ⁻¹' B n) (Jb.comap a)).B m c := by
      rw [(hg1 m).2.2 c]
      show (g1 m).base (ρR.base x) ∈ (T V B Jb).B m c
      rw [← Scheme.Hom.comp_apply, IsPullback.lift_fst]
      exact hcl x hx
    rw [(hg2 m).2.2 c] at hx1
    rw [Scheme.Hom.comp_apply]
    exact hx1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.SmoothLinkInvariants
