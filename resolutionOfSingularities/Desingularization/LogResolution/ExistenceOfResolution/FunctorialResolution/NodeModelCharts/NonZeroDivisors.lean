import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceSubschemes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.PieceMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.NonZeroDivisors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.eq_zero_of_mul_algebraMap_eq_zero_of_isLocalization {A L : Type u} [CommRing A] [CommRing L] [Algebra A L] (M : Submonoid A) [IsLocalization M L]
    {t : A} (ht : ∀ x : A, x * t = 0 → x = 0) (x : L) (hx : x * algebraMap A L t = 0) : x = 0 := by
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
  rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨c, hc⟩ := hx
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨c, ht _ ?_⟩
  rw [mul_assoc, mul_comm a t]
  exact hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.eq_zero_of_germ_mul_eq_zero {Y : Scheme.{u}} [IsAffine Y] {g : Γ(Y, ⊤)} (hg : ∀ x : Γ(Y, ⊤), x * g = 0 → x = 0) (z : Y)
    (s : Y.presheaf.stalk z) (hs : Y.presheaf.germ ⊤ z trivial g * s = 0) : s = 0 := by
  have hV : IsAffineOpen (⊤ : Y.Opens) := isAffineOpen_top Y
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨z, trivial⟩ : (⊤ : Y.Opens))
  have := hV.isLocalization_stalk ⟨z, trivial⟩
  have hs' : s * algebraMap Γ(Y, ⊤) (Y.presheaf.stalk z) g = 0 := by
    rw [mul_comm]
    exact hs
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.eq_zero_of_mul_algebraMap_eq_zero_of_isLocalization (hV.primeIdealOf ⟨z, trivial⟩).asIdeal.primeCompl hg s hs'

variable (p : ℕ) [Fact p.Prime] {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) {m : ℕ} (U : Fin m → X.affineOpens) {R : ℕ}
  (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i).1))) (e : Fin m → Fin R)
  (he : ∀ i, φ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl (e i)))) = Pi.single i 1) (S : Finset (Fin m))
  (hφ : Function.Surjective φ) (t : ∀ i, Γ(X, (U i).1))
  (hT : φ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr 0))) = fun i => algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i).1)) (t i))
  (htn : ∀ i, t i ∈ nonZeroDivisors Γ(X, (U i).1))

include hT htn hφ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.eq_zero_of_mul_coord_zero_eq_zero (x : Γ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subscheme, ⊤))
    (hx : x * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subschemeι.appTop ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0)) = 0) : x = 0 := by
  set θ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φ e he S hφ
  have hθ : θ.hom.appTop ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subschemeι.appTop ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0))) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso_hom_subschemeι_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen_comp_ι]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartPiece_globalSections_coord_zero p U φ S t hT] at hθ
  have hh : ∀ y, (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S))).hom ((Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S))).inv y) = y :=
    fun y => by rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  have hh' : ∀ y, (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S))).inv ((Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S))).hom y) = y :=
    fun y => by rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  have h1 : (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S))).hom (θ.hom.appTop (x *
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subschemeι.appTop ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0)))) = 0 := by
    rw [hx, map_zero, map_zero]
  rw [map_mul, map_mul, hθ, hh] at h1
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S))).hom (θ.hom.appTop x) = 0 := by
    funext i
    have := congrFun h1 i
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.eq_zero_of_mul_algebraMap_eq_zero_of_isLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p _) (fun y hy => (mem_nonZeroDivisors_iff.1 (htn i.1)).2 y hy) _ this
  have h3 : θ.hom.appTop x = 0 := by
    have := congrArg (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S))).inv h2
    rwa [hh', map_zero] at this
  have h4 : θ.inv.appTop (θ.hom.appTop x) = x := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop, CommRingCat.id_apply]
  rw [← h4, h3, map_zero]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.NonZeroDivisors
