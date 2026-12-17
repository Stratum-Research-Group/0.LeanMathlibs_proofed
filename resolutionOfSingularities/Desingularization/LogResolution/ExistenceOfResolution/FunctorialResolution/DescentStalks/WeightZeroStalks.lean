import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.LaurentCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.WeightZeroStalks
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.exists_graded_decomposition {M : Type u} [AddCommGroup M] (A : ℤ → AddSubgroup M) (h : DirectSum.IsInternal A) (a : M) :
    ∃ (F : Finset ℤ) (g : ℤ → M), (∀ l, g l ∈ A l) ∧ (∀ l ∉ F, g l = 0) ∧ a = ∑ l ∈ F, g l := by
  classical
  obtain ⟨d, rfl⟩ := h.2 a
  refine ⟨d.support, fun l => (d l : M), fun l => (d l).2, fun l hl => ?_, ?_⟩
  · simp [DFinsupp.notMem_support_iff.1 hl]
  · rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.exists_graded_decomposition_pair {M : Type u} [AddCommGroup M] (A : ℤ → AddSubgroup M) (h : DirectSum.IsInternal A) (a b : M) :
    ∃ (F : Finset ℤ) (ga gb : ℤ → M), (∀ l, ga l ∈ A l) ∧ (∀ l, gb l ∈ A l) ∧ (∀ l ∉ F, ga l = 0) ∧
      (∀ l ∉ F, gb l = 0) ∧ a = ∑ l ∈ F, ga l ∧ b = ∑ l ∈ F, gb l := by
  classical
  obtain ⟨Fa, ga, ha, ha0, hae⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.exists_graded_decomposition A h a
  obtain ⟨Fb, gb, hb, hb0, hbe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.exists_graded_decomposition A h b
  refine ⟨Fa ∪ Fb, ga, gb, ha, hb, fun l hl => ha0 l (fun h' => hl (Finset.mem_union_left _ h')),
    fun l hl => hb0 l (fun h' => hl (Finset.mem_union_right _ h')), ?_, ?_⟩
  · rw [hae]
    exact Finset.sum_subset Finset.subset_union_left (fun l _ hl => ha0 l hl)
  · rw [hbe]
    exact Finset.sum_subset Finset.subset_union_right (fun l _ hl => hb0 l hl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.mem_weightZeroStalk_iff {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E) (hOK : X.D.gY.IsGradedCover)
    (x : X.FS) (U : X.D.U.Ifff.subscheme.affineOpens) (hU : U ∈ X.D.gY.St) (hx : x ∈ X.σ ⁻¹ᵁ U.1)
    (hfr : ∀ s : X.FS.presheaf.stalk x, ∃ a b : Γ(X.D.U.Ifff.subscheme, U.1),
      X.FS.presheaf.germ (X.σ ⁻¹ᵁ U.1) x hx (X.σ.app U.1 b) ≠ 0 ∧
        s * X.FS.presheaf.germ (X.σ ⁻¹ᵁ U.1) x hx (X.σ.app U.1 b) =
          X.FS.presheaf.germ (X.σ ⁻¹ᵁ U.1) x hx (X.σ.app U.1 a))
    {K' K'' : Type u} [Field K'] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'] [Field K''] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'']
    [Algebra K' K''] [IsScalarTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K' K''] {T'' : K''} {E' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K''}
    {c f : K'} {R R'' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K''} {e : X.FS.presheaf.stalk x ≃+* R''}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsToroidalCoverData X x T'' E' c f R R'' e) (s : X.FS.presheaf.stalk x) :
    s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.weightZeroStalk X x ↔ ∃ y : K', ((e s : R'') : K'') = algebraMap K' K'' y := by
  obtain ⟨hT, -, -, -, hw, -⟩ := hD
  have htr : Transcendental K' T'' := hT.tr
  have hT0 : T'' ≠ 0 := by
    rintro rfl
    exact htr isAlgebraic_zero
  have hcoe : ∀ t : X.FS.presheaf.stalk x, t ≠ 0 → ((e t : R'') : K'') ≠ 0 := by
    intro t ht h0
    apply ht
    have : e t = 0 := Subtype.ext h0
    simpa using this
  constructor
  · rintro ⟨V, hV, hxV, l, g₁, g₂, h₁, h₂, hne, hs⟩
    obtain ⟨γ₁, hγ₁⟩ := hw V hV hxV l g₁ h₁
    obtain ⟨γ₂, hγ₂⟩ := hw V hV hxV l g₂ h₂
    have he := congrArg (fun t => ((e t : R'') : K'')) hs
    simp only [map_mul, Subalgebra.coe_mul] at he
    rw [hγ₁, hγ₂] at he
    have hγ₂0 : γ₂ ≠ 0 := by
      rintro rfl
      exact hcoe _ hne (by rw [hγ₂]; simp)
    have hTl : T'' ^ l ≠ 0 := zpow_ne_zero l hT0
    refine ⟨γ₁ / γ₂, ?_⟩
    have h3 : ((e s : R'') : K'') * algebraMap K' K'' γ₂ = algebraMap K' K'' γ₁ := by
      apply mul_right_cancel₀ hTl
      rw [mul_assoc, he]
    rw [map_div₀, eq_div_iff ((map_ne_zero _).2 hγ₂0), h3]
  · rintro ⟨y, hy⟩
    obtain ⟨a, b, hb, hs⟩ := hfr s
    obtain ⟨F, ga, gb, hga, hgb, hga0, hgb0, rfl, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.exists_graded_decomposition_pair _ (hOK.2.2.1 U hU).1 a b
    let φ : Γ(X.D.U.Ifff.subscheme, U.1) →+* X.FS.presheaf.stalk x :=
      (X.FS.presheaf.germ (X.σ ⁻¹ᵁ U.1) x hx).hom.comp (X.σ.app U.1).hom
    have hφ : ∀ t, X.FS.presheaf.germ (X.σ ⁻¹ᵁ U.1) x hx (X.σ.app U.1 t) = φ t := fun t => rfl
    simp only [hφ, map_sum] at hb hs
    have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.weight_components_eq_of_sum_eq htr y (fun l => ((e (φ (ga l)) : R'') : K'')) (fun l => ((e (φ (gb l)) : R'') : K'')) F
      (fun l => hw U hU hx l (ga l) (hga l)) (fun l => hw U hU hx l (gb l) (hgb l))
      (fun l hl => by simp [hga0 l hl]) (fun l hl => by simp [hgb0 l hl]) (by
        have he := congrArg (fun t => ((e t : R'') : K'')) hs
        have hsum : ∀ g : ℤ → R'', ((∑ l ∈ F, g l : R'') : K'') = ∑ l ∈ F, (g l : K'') :=
          fun g => map_sum R''.val g F
        simp only [map_mul, Subalgebra.coe_mul, map_sum, hsum] at he
        rw [← hy]
        exact he)
    obtain ⟨l, -, hl⟩ : ∃ l ∈ F, φ (gb l) ≠ 0 := by
      by_contra hcon
      exact hb (Finset.sum_eq_zero (fun l hl => by_contra fun h' => hcon ⟨l, hl, h'⟩))
    refine ⟨U, hU, hx, l, ga l, gb l, hga l, hgb l, hl, ?_⟩
    simp only [hφ]
    apply e.injective
    apply Subtype.ext
    simp only [map_mul, Subalgebra.coe_mul]
    rw [hy]
    exact key l

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.WeightZeroStalks
