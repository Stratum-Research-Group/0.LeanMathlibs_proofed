import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ImagePointConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ValuationIdeals
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section
variable {A : Type u} [CommRing A]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.valuationLeIdeal (w : Valuation A ℝ≥0) (hw : ∀ a, w a ≤ 1) (r : ℝ≥0) : Ideal A where
  carrier := {a | w a ≤ r}
  add_mem' := fun {a b} ha hb => (w.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun c a ha => by
    show w (c * a) ≤ r
    rw [map_mul]
    exact (mul_le_of_le_one_left bot_le (hw c)).trans ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.valuation_le_pow_of_mem_pow (w : Valuation A ℝ≥0) (hw : ∀ a, w a ≤ 1) (I : Ideal A) (r : ℝ≥0)
    (hI : ∀ a ∈ I, w a ≤ r) (k : ℕ) : ∀ a ∈ I ^ k, w a ≤ r ^ k := by
  induction k with
  | zero => intro a _; simpa using hw a
  | succ k ih =>
    intro a ha
    rw [pow_succ] at ha
    have hle : I ^ k * I ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.valuationLeIdeal w hw (r ^ (k + 1)) := by
      refine Ideal.mul_le.2 fun x hx y hy => ?_
      show w (x * y) ≤ r ^ (k + 1)
      rw [map_mul, pow_succ]
      exact mul_le_mul' (ih x hx) (hI y hy)
    exact hle ha

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.comap_span_singleton_le_span_image {X Y : Scheme.{u}} [IsAffine X] (f : X ⟶ Y) (g : Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).comap f ≤
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {f.appTop g}) := by
  set K := Scheme.IdealSheafData.ofIdealTop (Ideal.span {f.appTop g}) with hK
  rw [← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map, Scheme.Hom.ker,
    Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap, Ideal.span_le,
    Set.singleton_subset_iff]
  show ((K.subschemeι ≫ f).app U).hom ((Y.presheaf.map (homOfLE le_top).op).hom g) = 0
  have hmem : f.appTop g ∈ K.ideal ⟨⊤, isAffineOpen_top X⟩ := by
    rw [hK, Scheme.IdealSheafData.ofIdealTop_ideal]
    have e : X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ := by
      rw [show homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤) = 𝟙 _ from Subsingleton.elim _ _]
      exact X.presheaf.map_id _
    change _ ∈ Ideal.map (X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op).hom _
    rw [e, Ideal.map_span, Set.image_singleton]
    exact Ideal.subset_span rfl
  have hker : (K.subschemeι.app ⊤).hom (f.appTop g) = 0 := by
    have := Scheme.Hom.ideal_ker_le K.subschemeι ⟨⊤, isAffineOpen_top X⟩
    rw [Scheme.IdealSheafData.ker_subschemeι] at this
    exact this hmem
  have nat := congrArg (fun φ => φ.hom g) ((K.subschemeι ≫ f).naturality (homOfLE (le_top : U.1 ≤ ⊤)).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at nat
  have h2 : ((K.subschemeι ≫ f).appTop).hom g = 0 := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    exact hker
  rw [nat]
  erw [h2]
  exact map_zero _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.subschemeι_global_section_eq_zero {Y : Scheme.{u}} (g : Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})).subschemeι.appTop g = 0 := by
  set I := Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})
  refine TopCat.Presheaf.section_ext I.subscheme.sheaf ⊤ _ _ fun x _ => ?_
  obtain ⟨_, ⟨V0, hV0, rfl⟩, hxV, -⟩ := (Y.isBasis_affineOpens).exists_subset_of_mem_open
    (Set.mem_univ (I.subschemeι.base x)) isOpen_univ
  let V : Y.affineOpens := ⟨V0, hV0⟩
  have hV : (V : Y.Opens) ≤ ⊤ := le_top
  have hmem : (Y.presheaf.map (homOfLE hV).op).hom g ∈ I.ideal V := by
    show _ ∈ (Ideal.span {g}).map (Y.presheaf.map (homOfLE le_top).op).hom
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  have h0 : (I.subschemeι.app V).hom ((Y.presheaf.map (homOfLE hV).op).hom g) = 0 := by
    have := Scheme.Hom.ideal_ker_le I.subschemeι V
    rw [Scheme.IdealSheafData.ker_subschemeι] at this
    exact this hmem
  have nat := congrArg (fun φ => φ.hom g) (I.subschemeι.naturality (homOfLE hV).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at nat
  rw [nat] at h0
  have hx' : x ∈ I.subschemeι ⁻¹ᵁ (V : Y.Opens) := hxV
  have := congrArg (I.subscheme.presheaf.germ _ x hx').hom h0
  rw [map_zero] at this
  erw [TopCat.Presheaf.germ_res_apply] at this
  exact this.trans (map_zero _).symm

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltNorm_lift_le_functionNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (g : Γ(V, ⊤))
    {Tl : χ.S} (hT : χ.IsLiftOfSection g Tl) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j g :=
  le_csSup ⟨1, by rintro r ⟨T, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one Vp _ _⟩ ⟨Tl, hT, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltIdealNorm_span_le (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (g : Γ(V, ⊤)) {Tl : χ.S} (hT : χ.IsLiftOfSection g Tl) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})) ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) : ℝ) := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_le Vp χ j _ (s₀ := 0) (by rw [map_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.zero_mem_idealOfSpec _) ?_
  intro s hs
  obtain ⟨y, hy, hys⟩ := hs
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.comap_span_singleton_le_span_image χ.c g
  have hy' := hle (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _) hy
  have e : (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.map
      (homOfLE (le_top : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen (χ.S ⧸ Ideal.span {χ.C.equation p})).1 ≤ ⊤)).op = 𝟙 _ := by
    rw [show homOfLE (le_top : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen (χ.S ⧸ Ideal.span {χ.C.equation p})).1 ≤ ⊤) = 𝟙 _ from Subsingleton.elim _ _]
    exact (Spec _).presheaf.map_id _
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, e, Ideal.map_span, Set.image_singleton] at hy'
  erw [CommRingCat.hom_id, RingHom.id_apply] at hy'
  obtain ⟨a0, ha0⟩ := Ideal.mem_span_singleton'.mp hy'
  have hs' : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) Tl} := by
    rw [← hys, ← ha0, ← hT]
    have hmul := map_mul (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom a0
      (χ.c.appTop g)
    have key := Ideal.mul_mem_left (Ideal.span {((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom
      (χ.c.appTop g))}) ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom a0)
      (Ideal.subset_span rfl)
    exact (congrArg (fun z => z ∈ Ideal.span {((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom.hom
      (χ.c.appTop g))}) hmul).mpr key
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hs'
  obtain ⟨a1, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul, Ideal.Quotient.eq] at ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
  have hm : j s - j a1 * j Tl ∈ Ideal.span {j (χ.C.equation p)} := by
    rw [Ideal.mem_span_singleton']
    refine ⟨-(j c), ?_⟩
    have e := congrArg j hc
    rw [map_mul, map_sub, map_mul] at e
    linear_combination -e
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_mod Vp _ hm]
  exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le Vp _ _ _

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ValuationIdeals
