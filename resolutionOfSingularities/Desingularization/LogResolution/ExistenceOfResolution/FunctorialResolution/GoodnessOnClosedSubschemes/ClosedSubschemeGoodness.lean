import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.Generizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.RegularParameters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ClosedSubschemeStalkMap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.CotangentImage
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.ClosedSubschemeGoodness
open AlgebraicGeometry CategoryTheory IsLocalRing Scheme.IdealSheafData

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.germ_not_mem_of_generizations {V : Scheme.{u}} {ι : Type} (B : ι → Set V) (π : V.IdealSheafData) (x : V)
    (hB : ∀ n, IsClosed (B n)) (J : Ideal (V.presheaf.stalk x)) [J.IsPrime]
    (σ : {n : ι // x ∈ B n} → V.presheaf.stalk x)
    (hcol : ∀ (n : {n : ι // x ∈ B n}) (x' : V) (h : x' ⤳ x),
      x' ∈ B n.1 ↔ ¬ IsUnit (V.presheaf.stalkSpecializes h (σ n)))
    (hσJ : ∀ n, σ n ∉ J)
    (hzero : ∀ x' : V, x' ⤳ x → x' ∈ (π.support : Set V) → ∃ n, x' ∈ B n)
    (U : V.affineOpens) (f : Γ(V, U.1)) (hxU : x ∈ U.1) (hπU : π.ideal U = Ideal.span {f}) :
    V.presheaf.germ U.1 x hxU f ∉ J := by
  intro hg
  obtain ⟨x', h, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.exists_generization_of_prime x J
  have hx'U : x' ∈ U.1 := h.mem_open U.1.isOpen hxU
  have hsupp : x' ∈ (π.support : Set V) := by
    rw [SetLike.mem_coe, mem_support_iff_of_mem hx'U, hπU, Scheme.zeroLocus_span,
      Scheme.zeroLocus_singleton]
    intro hb
    rw [SetLike.mem_coe, Scheme.mem_basicOpen _ _ x' hx'U] at hb
    have e : V.presheaf.germ U.1 x' hx'U f =
        V.presheaf.stalkSpecializes h (V.presheaf.germ U.1 x hxU f) := by
      rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
    rw [e] at hb
    exact (hu _).1 hb hg
  obtain ⟨n, hn⟩ := hzero x' h hsupp
  have hxn : x ∈ B n := h.mem_closed (hB n) hn
  have hnu := (hcol ⟨n, hxn⟩ x' h).1 hn
  exact hσJ ⟨n, hxn⟩ (by_contra fun hc => hnu ((hu _).2 hc))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.mem_support_comap_iff {X Y : Scheme.{u}} (J : Y.IdealSheafData) (f : X ⟶ Y) (x : X) :
    x ∈ (J.comap f).support ↔ f x ∈ J.support := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.exists_principal_nonZeroDivisor_on_subscheme {V : Scheme.{u}} [IsLocallyNoetherian V] (π I : V.IdealSheafData) (y : I.subscheme)
    (U : V.affineOpens) (f : Γ(V, U.1)) (hxU : I.subschemeι y ∈ U.1) (hπU : π.ideal U = Ideal.span {f})
    [IsDomain (I.subscheme.presheaf.stalk y)]
    (hf0 : (I.subschemeι.stalkMap y).hom (V.presheaf.germ U.1 _ hxU f) ≠ 0) :
    ∃ (U' : I.subscheme.affineOpens) (g : Γ(I.subscheme, U'.1)), y ∈ U'.1 ∧
      g ∈ nonZeroDivisors Γ(I.subscheme, U'.1) ∧ (π.comap I.subschemeι).ideal U' = Ideal.span {g} := by
  let U₁ : I.subscheme.affineOpens := ⟨I.subschemeι ⁻¹ᵁ U.1, U.2.preimage I.subschemeι⟩
  have hyU₁ : y ∈ U₁.1 := hxU
  have hC : IsNoetherianRing Γ(I.subscheme, U₁.1) := by
    have := IsLocallyNoetherian.component_noetherian U
    exact isNoetherianRing_of_surjective _ _ (I.subschemeι.app U.1).hom (I.subschemeι_app_surjective U)
  have hgerm : I.subscheme.presheaf.germ U₁.1 y hyU₁ ((I.subschemeι.app U.1).hom f) ≠ 0 := by
    rw [Scheme.Hom.germ_stalkMap_apply I.subschemeι U.1 y hxU f] at hf0
    exact hf0
  obtain ⟨h, hhP, hk⟩ : ∃ h, h ∉ (U₁.2.primeIdealOf ⟨y, hyU₁⟩).asIdeal ∧
      ∀ b, b * (I.subschemeι.app U.1).hom f = 0 → h * b = 0 := by
    let _ := (I.subscheme.presheaf.germ U₁.1 y hyU₁).hom.toAlgebra
    have := U₁.2.isLocalization_stalk ⟨y, hyU₁⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.exists_annihilator_not_mem_prime (L := I.subscheme.presheaf.stalk y) _ _ hgerm
  have hyh : y ∈ I.subscheme.basicOpen h := by
    rw [Scheme.mem_basicOpen _ _ y hyU₁]
    let _ := (I.subscheme.presheaf.germ U₁.1 y hyU₁).hom.toAlgebra
    have := U₁.2.isLocalization_stalk ⟨y, hyU₁⟩
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ _ h).2 hhP
  have hle : I.subscheme.basicOpen h ≤ I.subschemeι ⁻¹ᵁ U.1 := I.subscheme.basicOpen_le h
  refine ⟨⟨I.subscheme.basicOpen h, U₁.2.basicOpen h⟩, (I.subschemeι.appLE U.1 _ hle).hom f, hyh, ?_, ?_⟩
  · have e : (I.subschemeι.appLE U.1 _ hle).hom f =
        algebraMap Γ(I.subscheme, U₁.1) Γ(I.subscheme, I.subscheme.basicOpen h)
          ((I.subschemeι.app U.1).hom f) := by
      rw [Scheme.Hom.app_eq_appLE, ← Scheme.Hom.appLE_map _ le_rfl (homOfLE hle).op]
      rfl
    rw [e]
    have := U₁.2.isLocalization_basicOpen h
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.algebraMap_mem_nonZeroDivisors_away h _ hk
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ideal_comap_of_le π I.subschemeι U _ hle, hπU, Ideal.map_span, Set.image_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.isGoodAt_subscheme (V : Scheme.{u}) [IsLocallyNoetherian V] {ι : Type} (B : ι → Set V)
    (π I : V.IdealSheafData) (x : V) (hB : ∀ n, IsClosed (B n)) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt V B π x)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.HasAdaptedRegularParameters V B I x) (y : I.subscheme) (hy : I.subschemeι.base y = x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt I.subscheme (fun n => I.subschemeι.base ⁻¹' B n) (π.comap I.subschemeι) y := by
  subst hy
  obtain ⟨m, c, z, σ, τ, hz, hd, hσ, hτ, hστ, hcol, W, e, hxW, hIW, hez⟩ := hL
  obtain ⟨hreg, -, -, -, -, -, ⟨U, f, hxU, -, hπU⟩, hzero⟩ := hG
  have hφ : Function.Surjective (I.subschemeι.stalkMap y).hom := I.subschemeι.stalkMap_surjective y
  have hker : RingHom.ker (I.subschemeι.stalkMap y).hom = Ideal.span (Set.range fun i => z (τ i)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel.ker_subschemeι_stalkMap_eq_map_germ I y W hxW, hIW, Ideal.map_span, ← Set.range_comp]
    simp only [Function.comp_def, hez]
  have hcard : Fintype.card {j : Fin m // j ∉ Set.range τ} = m - c := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1
    convert (Set.card_range_of_injective hτ).trans (Fintype.card_fin c)
  let e' : Fin (m - c) ≃ {j : Fin m // j ∉ Set.range τ} := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨hSreg, hSd, hSspan, hS0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.quotient_by_regular_parameters (I.subschemeι.stalkMap y).hom hφ z hz hd τ hτ hker e'
  have hnτ : ∀ n : {n : ι // I.subschemeι.base y ∈ B n}, σ n ∉ Set.range τ :=
    fun n ⟨i, hi⟩ => hστ n i hi.symm
  let σ' : {n : ι // y ∈ I.subschemeι.base ⁻¹' B n} → Fin (m - c) :=
    fun n => e'.symm ⟨σ ⟨n.1, n.2⟩, hnτ ⟨n.1, n.2⟩⟩
  have hσ' : ∀ n, ((e' (σ' n)) : Fin m) = σ ⟨n.1, n.2⟩ := fun n => by simp [σ']
  refine ⟨hSreg, m - c, fun k => (I.subschemeι.stalkMap y).hom (z (e' k)), hSspan, hSd,
    ⟨σ', ?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    have h1 := congrArg Subtype.val (e'.symm.injective hab)
    have h2 := hσ h1
    exact Subtype.ext (congrArg Subtype.val h2)
  · intro n y' h
    show I.subschemeι.base y' ∈ B n.1 ↔ _
    beta_reduce
    rw [hσ' n, ← Scheme.Hom.stalkSpecializes_stalkMap_apply, isUnit_map_iff]
    exact hcol ⟨n.1, n.2⟩ _ _
  · have : IsDomain (I.subscheme.presheaf.stalk y) := inferInstance
    have hJ : (RingHom.ker (I.subschemeι.stalkMap y).hom).IsPrime := RingHom.ker_isPrime _
    have hg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.germ_not_mem_of_generizations B π (I.subschemeι.base y) hB (RingHom.ker (I.subschemeι.stalkMap y).hom)
      (fun n => z (σ n)) hcol (fun n hn => hS0 (σ n) (hnτ n) (RingHom.mem_ker.1 hn)) hzero U f hxU hπU
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.exists_principal_nonZeroDivisor_on_subscheme π I y U f hxU hπU (fun h0 => hg (RingHom.mem_ker.2 h0))
  · intro y' h hy'
    rw [SetLike.mem_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.mem_support_comap_iff] at hy'
    obtain ⟨n, hn⟩ := hzero _ (h.map I.subschemeι.continuous) hy'
    exact ⟨n, hn⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.ClosedSubschemeGoodness
