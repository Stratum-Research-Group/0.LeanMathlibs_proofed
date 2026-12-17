import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.BaseChangeOfCharts
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.JetBasisBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.SmoothPairIndependence.CoactionStableIdeals
import Desingularization.FunctorialResolution.SmoothPairIndependence.IdealsUnderFlatMaps
namespace Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.SmoothMaps
universe u

open TensorProduct

section

noncomputable section

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.chartMap_flat {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [CommRing B] [CommRing KB] [Algebra B KB] [Algebra A B] [Module.Flat A B]
    (φK : K →+* KB) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (hbc : _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φK Q QB)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    (h₁B : φK m₁ ∈ QB.piece (n + 1, 0)) (h₂B : φK m₂ ∈ QB.piece (0, n' + 1))
    (ψ : Q.Chart h₁ h₂ →+* QB.Chart h₁B h₂B)
    (hψel : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (hxB : φK x ∈ QB.piece ν),
      ψ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx)) = algebraMap QB.bigradedAlgebra (QB.Chart h₁B h₂B) (QB.generator hxB))
    (hψA : ∀ a : A, ψ (algebraMap A (Q.Chart h₁ h₂) a) = algebraMap B (QB.Chart h₁B h₂B) (algebraMap A B a)) :
    ψ.Flat ∧ ψ (Q.chartParameter h₁ h₂) = QB.chartParameter h₁B h₂B := by
  obtain ⟨Φ, hΦ⟩ := hbc.2.2
  have hM : ∀ {ν : ℕ × ℕ} {x : K}, x ∈ Q.piece ν → φK x ∈ QB.piece ν := fun hx =>
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.map_mem_gradedPiece_baseChange hΦ hx
  let g : Q.bigradedAlgebra →+* QB.bigradedAlgebra := Φ.toRingHom.comp
    (Algebra.TensorProduct.includeRight : Q.bigradedAlgebra →ₐ[A] TensorProduct A B Q.bigradedAlgebra).toRingHom
  have hg_el : ∀ {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν), g (Q.generator hx) = QB.generator (hM hx) := by
    intro ν x hx
    apply Subtype.ext
    have := hΦ ν x hx 1
    rw [map_one, one_mul] at this
    exact this
  have hgA : ∀ a : A, g (algebraMap A Q.bigradedAlgebra a) = algebraMap B QB.bigradedAlgebra (algebraMap A B a) := by
    intro a
    show Φ (Algebra.TensorProduct.includeRight (algebraMap A Q.bigradedAlgebra a)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A B (TensorProduct A B Q.bigradedAlgebra), AlgEquiv.commutes]
  set ChA := Q.Chart h₁ h₂ with hChA
  set ChB := QB.Chart h₁B h₂B with hChB
  have key : ∀ s : Q.bigradedAlgebra, ψ (algebraMap Q.bigradedAlgebra ChA s) = algebraMap QB.bigradedAlgebra ChB (g s) := by
    have H : ∀ (s : AddMonoidAlgebra K (ℕ × ℕ))
        (hs : s ∈ Algebra.adjoin A {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ f = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x}),
        ψ (algebraMap Q.bigradedAlgebra ChA ⟨s, hs⟩) = algebraMap QB.bigradedAlgebra ChB (g ⟨s, hs⟩) := by
      intro s hs
      induction hs using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨ν, x, hx, rfl⟩ := hy
        have e1 : (⟨_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x, Algebra.subset_adjoin ⟨ν, x, hx, rfl⟩⟩ : Q.bigradedAlgebra) = Q.generator hx := rfl
        rw [e1, hψel ν x hx (hM hx), hg_el]
      | algebraMap a =>
        have e1 : (⟨algebraMap A _ a, Subalgebra.algebraMap_mem _ a⟩ : Q.bigradedAlgebra) = algebraMap A Q.bigradedAlgebra a := rfl
        rw [e1, hgA, ← IsScalarTower.algebraMap_apply A Q.bigradedAlgebra ChA, hψA,
          ← IsScalarTower.algebraMap_apply B QB.bigradedAlgebra ChB]
      | add x y hx hy ihx ihy =>
        have e1 : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ : Q.bigradedAlgebra) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [e1, RingHom.map_add, RingHom.map_add, RingHom.map_add, RingHom.map_add, ihx, ihy]
      | mul x y hx hy ihx ihy =>
        have e1 : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ : Q.bigradedAlgebra) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [e1, map_mul, map_mul, map_mul, map_mul, ihx, ihy]
    rintro ⟨s, hs⟩
    exact H s hs
  have hgf : g (Q.generator h₁ * Q.generator h₂) = QB.generator h₁B * QB.generator h₂B := by
    rw [map_mul, hg_el, hg_el]
  have hψT : ψ (Q.chartParameter h₁ h₂) = QB.chartParameter h₁B h₂B := by
    have hinvA := IsLocalization.Away.mul_invSelf (S := ChA) (Q.generator h₁ * Q.generator h₂)
    have hinvB := IsLocalization.Away.mul_invSelf (S := ChB) (QB.generator h₁B * QB.generator h₂B)
    have hψinv : ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) =
        IsLocalization.Away.invSelf (S := ChB) (QB.generator h₁B * QB.generator h₂B) := by
      have h1 := congrArg ψ hinvA
      rw [map_mul, map_one, key, hgf] at h1
      calc ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂))
          = ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) *
              (algebraMap QB.bigradedAlgebra ChB (QB.generator h₁B * QB.generator h₂B) *
                IsLocalization.Away.invSelf (S := ChB) (QB.generator h₁B * QB.generator h₂B)) := by rw [hinvB, mul_one]
        _ = (algebraMap QB.bigradedAlgebra ChB (QB.generator h₁B * QB.generator h₂B) * ψ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂))) *
              IsLocalization.Away.invSelf (S := ChB) (QB.generator h₁B * QB.generator h₂B) := by ring
        _ = _ := by rw [h1, one_mul]
    simp only [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.chartParameter]
    rw [map_mul, hψinv, key, map_mul, hg_el, hg_el]
  refine ⟨?_, hψT⟩
  letI iSS : Algebra Q.bigradedAlgebra QB.bigradedAlgebra := g.toAlgebra
  letI iASB : Algebra A QB.bigradedAlgebra := ((algebraMap B QB.bigradedAlgebra).comp (algebraMap A B)).toAlgebra
  letI iCh : Algebra ChA ChB := ψ.toAlgebra
  letI sCh : SMul ChA ChB := iCh.toSMul
  letI mCh : Module ChA ChB := iCh.toModule
  haveI t1 : IsScalarTower A B QB.bigradedAlgebra := IsScalarTower.of_algebraMap_eq fun a => rfl
  haveI t2 : IsScalarTower A Q.bigradedAlgebra QB.bigradedAlgebra := IsScalarTower.of_algebraMap_eq fun a => (hgA a).symm
  have hPB : Algebra.IsPushout A B Q.bigradedAlgebra QB.bigradedAlgebra := by
    rw [Algebra.isPushout_iff]
    exact IsBaseChange.of_equiv Φ.toLinearEquiv (fun x => rfl)
  haveI hPB' : Algebra.IsPushout A Q.bigradedAlgebra B QB.bigradedAlgebra := hPB.symm
  haveI t3 : IsScalarTower Q.bigradedAlgebra ChA ChB := IsScalarTower.of_algebraMap_eq fun s => by
    rw [IsScalarTower.algebraMap_apply Q.bigradedAlgebra QB.bigradedAlgebra ChB]
    exact (key s).symm
  haveI t4 : IsScalarTower A B ChB := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A QB.bigradedAlgebra ChB, IsScalarTower.algebraMap_apply B QB.bigradedAlgebra ChB]
    rfl
  haveI t5 : IsScalarTower A ChA ChB := IsScalarTower.of_algebraMap_eq fun a => by
    show _ = ψ _
    rw [hψA, ← IsScalarTower.algebraMap_apply A B ChB]
  have hsub : Algebra.algebraMapSubmonoid QB.bigradedAlgebra (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) =
      Submonoid.powers (QB.generator h₁B * QB.generator h₂B) := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact congrArg Submonoid.powers hgf
  haveI hloc : IsLocalization (Algebra.algebraMapSubmonoid QB.bigradedAlgebra (Submonoid.powers (Q.generator h₁ * Q.generator h₂))) ChB := by
    rw [hsub]
    infer_instance
  haveI hPL : Algebra.IsPushout Q.bigradedAlgebra ChA QB.bigradedAlgebra ChB :=
    (Algebra.isPushout_of_isLocalization (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) ChA QB.bigradedAlgebra ChB).symm
  haveI hP : Algebra.IsPushout A ChA B ChB :=
    (Algebra.IsPushout.comp_iff A Q.bigradedAlgebra B (S' := QB.bigradedAlgebra) (T := ChA) (T' := ChB)).mpr hPL
  show Module.Flat ChA ChB
  exact Module.Flat.isBaseChange A ChA B ChB hP.out

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.map_normalizedChartIdeal_of_smooth (k : Type u) [Field k] [PerfectField k] {A K B KB : Type u} [CommRing A] [CommRing K]
    [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra.FiniteType k A] [Algebra.Smooth A B] (l : ℕ)
    (hfree : Module.Free B (KaehlerDifferential A B)) (hrank : Module.finrank B (KaehlerDifferential A B) = l)
    (φK : K →+* KB) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (hFG : Q.bigradedAlgebra.FG) (hbc : _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φK Q QB)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    (h₁B : φK m₁ ∈ QB.piece (n + 1, 0)) (h₂B : φK m₂ ∈ QB.piece (0, n' + 1))
    (ψ : Q.Chart h₁ h₂ →+* QB.Chart h₁B h₂B)
    (hψel : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (hxB : φK x ∈ QB.piece ν),
      ψ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx)) = algebraMap QB.bigradedAlgebra (QB.Chart h₁B h₂B) (QB.generator hxB))
    (hψA : ∀ a : A, ψ (algebraMap A (Q.Chart h₁ h₂) a) = algebraMap B (QB.Chart h₁B h₂B) (algebraMap A B a)) :
    Ideal.map ψ (_root_.Desingularization.FunctorialResolution.normalizedChartIdeal k Q h₁ h₂) = _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.blowupCenterIdealShift k QB l h₁B h₂B := by
  have hfl := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.chartMap_flat φK Q QB hbc h₁ h₂ h₁B h₂B ψ hψel hψA
  exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.map_blowupCenterIdeal_of_flat k Q QB l h₁ h₂ h₁B h₂B ψ hfl.1 (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.fg_chartFittingIdeal k Q hFG h₁ h₂) hfl.2
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.rees_chart_exceptionalGenerator_mem_nonZeroDivisors h₁B h₂B)
    (_root_.Desingularization.FunctorialResolution.GoodSetups.chart_fitting_ideal_base_change k A K B KB l hfree hrank φK Q QB hFG hbc n n' m₁ m₂ h₁ h₂ h₁B h₂B ψ
      hψel hψA)

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.SmoothMaps
