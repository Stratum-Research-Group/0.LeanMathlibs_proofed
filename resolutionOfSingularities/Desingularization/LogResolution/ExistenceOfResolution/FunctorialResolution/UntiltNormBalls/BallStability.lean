import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistenceOfLogResolutionTower
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.TiltNormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.BallStability
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.exists_residue_hom_of_point {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {S : Type u} [CommRing S] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (f : Spec (CommRingCat.of O) ⟶ tb.Vb.X) :
    ∃ τ : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O, f = tb.point τ := by
  refine ⟨(Spec.preimage (f ≫ tb.e.hom)).hom, ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.point
  have h : Spec.map (CommRingCat.ofHom (Spec.preimage (f ≫ tb.e.hom)).hom) = f ≫ tb.e.hom := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  rw [h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.varietyOfAffineOpen {k : Type u} [Field k] (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k) (W : R.X.affineOpens) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k where
  X := W.1
  s := W.1.ι ≫ R.s
  reduced := by
    have := R.reduced
    exact isReduced_of_isOpenImmersion W.1.ι
  separated := by
    have := R.separated
    infer_instance
  lft := by
    have := R.lft
    infer_instance
  qc := by
    have : IsAffine W.1 := W.2
    exact quasiCompact_of_compactSpace _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.comap_opens_ι_eq_of_affine_eq {X : Scheme.{u}} (I I' : X.IdealSheafData) (U : X.Opens)
    (h : ∀ W : X.affineOpens, W.1 ≤ U → I.ideal W = I'.ideal W) (W : X.Opens) (hW : W ≤ U) :
    I.comap W.ι = I'.comap W.ι := by
  ext V : 2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  rw [h ⟨_, V.2.image_of_isOpenImmersion W.ι⟩ (le_trans (W.ι_image_le V.1) hW)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.range_subset_of_closed_points_mem {O : Type u} [CommRing O] {X : Scheme.{u}} (ρ : Spec (CommRingCat.of O) ⟶ X) (W : X.Opens)
    (h : ∀ x : Spec (CommRingCat.of O), IsClosed ({x} : Set (Spec (CommRingCat.of O))) → ρ.base x ∈ W) :
    Set.range ρ.base ⊆ Set.range W.ι.base := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  obtain ⟨M, hM, hxM⟩ := Ideal.exists_le_maximal x.asIdeal (x.isPrime.ne_top)
  let m : Spec (CommRingCat.of O) := ⟨M, hM.isPrime⟩
  have hm : IsClosed ({m} : Set (Spec (CommRingCat.of O))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal m).mpr hM
  have hsp : x ⤳ m := (PrimeSpectrum.le_iff_specializes x m).mp hxM
  exact (hsp.map ρ.base.hom.continuous).mem_open W.2 (h m hm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.ball_stable_of_tilt_pair_of_tilt_norm (p : ℕ) [Fact p.Prime] (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.TiltPairThroughVariety.{u} p) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.IdealsEqOfTiltNormsEq.{u} p) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.IntegrallyClosedSmoothPullback.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerNormsConstantOnBalls.{u} p := by
  intro s T hT n S _ C hdom γ hγ tb L hL Jb hJin hJicl _ hball O _ _ _ Vp hac hsf τb τb' h1 h2 h3 h4 i
  obtain ⟨R, a, b, ρ, ζ, Z, ha, hb, hsa, hsb, hcol, hρa, hρb, hζ, hZc, hZn, hbp⟩ :=
    hP s n S C hdom γ hγ tb L hL O Vp hac hsf τb τb' h1 h2 h3 h4
  obtain ⟨U, hζU, hU⟩ := hV R (Jb.comap a) (Jb.comap b) (hI tb.Vb R a ha Jb hJicl) (hI tb.Vb R b hb Jb hJicl)
    ζ Z hZc hZn (by
      intro O₁ _ _ _ V₁ hac₁ hsf₁ σ hσ hZ
      obtain ⟨τ₁, e₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.exists_residue_hom_of_point tb (σ ≫ a)
      obtain ⟨τ₂, e₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.exists_residue_hom_of_point tb (σ ≫ b)
      obtain ⟨t1, t2, t3, t4⟩ := hbp O₁ V₁ hac₁ hsf₁ σ hσ hZ τ₁ τ₂ e₁ e₂
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap, e₁, e₂]
      exact hball O₁ V₁ hac₁ hsf₁ τ₁ τ₂ t1 t2 t3 t4)
  obtain ⟨W, hW, hζW, hWU⟩ : ∃ W : R.X.Opens, W ∈ R.X.affineOpens ∧ ζ ∈ W ∧ W ≤ U :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp R.X.isBasis_affineOpens) hζU
  let R'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.varietyOfAffineOpen R ⟨W, hW⟩
  have ha' : Smooth (W.ι ≫ a) := inferInstance
  have hb' : Smooth (W.ι ≫ b) := inferInstance
  have hsa' : (W.ι ≫ a) ≫ tb.Vb.s = R''.s := by rw [Category.assoc, hsa]; rfl
  have hsb' : (W.ι ≫ b) ≫ tb.Vb.s = R''.s := by rw [Category.assoc, hsb]; rfl
  have hcol' : ∀ m, (W.ι ≫ a) ⁻¹' tb.colour C L m = (W.ι ≫ b) ⁻¹' tb.colour C L m := by
    intro m
    ext x
    exact Set.ext_iff.mp (hcol m) (W.ι x)
  have hid' : Jb.comap (W.ι ≫ a) = Jb.comap (W.ι ≫ b) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.comap_opens_ι_eq_of_affine_eq (Jb.comap a) (Jb.comap b) U hU W hWU
  have hWo : IsOpenImmersion W.ι := inferInstance
  let ρ'' : Spec (CommRingCat.of O) ⟶ W :=
    IsOpenImmersion.lift W.ι ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.range_subset_of_closed_points_mem ρ W (fun x hx => (hζ x hx) ▸ hζW))
  have hfac : ρ'' ≫ W.ι = ρ := IsOpenImmersion.lift_fac _ _ _
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.centerNormEqOfSamePullback_of_smoothPullback p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.center_norm_smooth_pullback p) s T hT tb.Vb R'' (W.ι ≫ a) (W.ι ≫ b) ha' hb' hsa' hsb'
    (tb.colour C L) Jb hJin hcol' hid' O Vp ρ'' i
  have e1 : ρ'' ≫ W.ι ≫ a = tb.point τb := (Category.assoc ρ'' W.ι a).symm.trans (by rw [hfac, hρa])
  have e2 : ρ'' ≫ W.ι ≫ b = tb.point τb' := (Category.assoc ρ'' W.ι b).symm.trans (by rw [hfac, hρb])
  exact e1 ▸ e2 ▸ key

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.BallStability
