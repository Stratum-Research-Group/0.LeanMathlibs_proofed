import Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.CentreCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.RelativeIntegralClosure.FlatColon
import Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange.ChartTransport
namespace Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.BaseChange
open scoped nonZeroDivisors TensorProduct

universe u

section

private lemma map_pow_mul_center_of_flat_of_baseChange {R N T : Type u} [CommRing R] [CommRing N] [CommRing T] {r : ℕ} (IS I : Ideal R)
    (ID : Fin r → Ideal R) (m : ℕ) (σ : R →+* N) (hI : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong σ I) (hID : ∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong σ (ID D))
    (ψ : N →+* T) (hψ : ψ.Flat) (g : R) : (Ideal.span {σ g} ^ m * _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong IS ID I σ).map ψ =
      Ideal.span {(ψ.comp σ) g} ^ m * _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong IS ID I (ψ.comp σ) := by
  rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong_map IS I ID σ hI hID ψ hψ]
  rfl

private lemma comap_map_of_tensor_equiv {A B NA NB : Type u} [CommRing A] [CommRing B] [CommRing NA] [CommRing NB] [Algebra A B]
    [Algebra A NA] [Algebra B NB] [Module.Flat A B] {r : ℕ} (IS I : Ideal A) (ID : Fin r → Ideal A) (m : ℕ)
    (Θ : NA ⊗[A] B ≃+* NB) (hΘ : ∀ b : B, Θ (1 ⊗ₜ b) = algebraMap B NB b)
    (hI : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong (algebraMap A NA) I) (hID : ∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.HasRegularElementAlong (algebraMap A NA) (ID D)) (g : A) :
    ((Ideal.span {algebraMap A NA g} ^ m * _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong IS ID I (algebraMap A NA)).comap (algebraMap A NA)).map
        (algebraMap A B) =
      (Ideal.span {algebraMap B NB (algebraMap A B g)} ^ m *
        _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong (IS.map (algebraMap A B)) (fun D => (ID D).map (algebraMap A B)) (I.map (algebraMap A B))
          (algebraMap B NB)).comap (algebraMap B NB) := by
  set L := Ideal.span {algebraMap A NA g} ^ m * _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong IS ID I (algebraMap A NA)
  let incL := (Algebra.TensorProduct.includeLeft : NA →ₐ[A] NA ⊗[A] B)
  let incR := (Algebra.TensorProduct.includeRight : B →ₐ[A] NA ⊗[A] B)
  let ψ : NA →+* NB := (Θ : NA ⊗[A] B →+* NB).comp (algebraMap NA (NA ⊗[A] B))
  have hψf : ψ.Flat := RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
    (RingHom.Flat.of_bijective Θ.bijective)
  have hLL : L.map incL = L.map (algebraMap NA (NA ⊗[A] B)) := by
    change Ideal.span (incL '' L) = Ideal.span (algebraMap NA (NA ⊗[A] B) '' L)
    congr 1
  have h2 : (Θ : NA ⊗[A] B →+* NB).comp (incR : B →+* NA ⊗[A] B) = algebraMap B NB :=
    RingHom.ext fun b => hΘ b
  have h3 : ψ.comp (algebraMap A NA) = (algebraMap B NB).comp (algebraMap A B) := by
    refine RingHom.ext fun a => ?_
    change Θ (algebraMap NA (NA ⊗[A] B) (algebraMap A NA a)) = algebraMap B NB (algebraMap A B a)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one a, Algebra.algebraMap_eq_smul_one a, TensorProduct.smul_tmul, hΘ]
  have hmain : L.map ψ = Ideal.span {algebraMap B NB (algebraMap A B g)} ^ m *
      _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong (IS.map (algebraMap A B)) (fun D => (ID D).map (algebraMap A B)) (I.map (algebraMap A B))
        (algebraMap B NB) := by
    rw [map_pow_mul_center_of_flat_of_baseChange IS I ID m _ hI hID ψ hψf, h3, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceProductCenterAlong_comp]
    rfl
  rw [show Ideal.map (algebraMap A B) (L.comap (algebraMap A NA)) =
      Ideal.span (algebraMap A B '' L.comap (algebraMap A NA)) from rfl, ← _root_.Desingularization.FunctorialResolution.RelativeIntegralClosure.comap_map_includeLeft_of_flat, ← hmain]
  change (L.map incL).comap incR = _
  rw [hLL, ← h2, ← Ideal.comap_comap, ← Ideal.map_map,
    Ideal.comap_map_of_bijective (f := (Θ : NA ⊗[A] B →+* NB)) Θ.bijective]
  rfl

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceCenterChart_map_of_smooth (k : Type u) [Field k] (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [Algebra.FiniteType k A] [IsReduced A] [Algebra.Smooth A B]
    (𝔞 IS I : Ideal A) {r : ℕ} (ID : Fin r → Ideal A) (m : ℕ) (g : A) (hI : I.FG ∧ (I = ⊥ ∨ ∃ x ∈ I, x ∈ A⁰))
    (hID : ∀ D, (ID D).FG ∧ (ID D = ⊥ ∨ ∃ x ∈ ID D, x ∈ A⁰)) :
    (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceCenterChartIdeal 𝔞 IS I ID m g).map (algebraMap A B) = _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.traceCenterChartIdeal (𝔞.map (algebraMap A B)) (IS.map (algebraMap A B))
      (I.map (algebraMap A B)) (fun D => (ID D).map (algebraMap A B)) m (algebraMap A B g) := by
  obtain ⟨Φ, -⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart_smooth_base_change k A (FractionRing A) B (FractionRing B) (_root_.Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange.fractionRingMapOfFlat A B)
    (IsLocalization.map_comp _) 𝔞 g
  refine comap_map_of_tensor_equiv IS I ID m ((Algebra.TensorProduct.comm A _ B).toRingEquiv.trans Φ.toRingEquiv) (fun b => ?_)
    (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.hasRegularElementAlong_chart 𝔞 g hI) (fun D => _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.hasRegularElementAlong_chart 𝔞 g (hID D)) g
  change Φ (Algebra.TensorProduct.comm A _ B (1 ⊗ₜ b)) = _
  rw [Algebra.TensorProduct.comm_tmul]
  have : (b ⊗ₜ[A] (1 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 g)) = algebraMap B (B ⊗[A] _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 g) b := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [this, Φ.commutes]

end

end Desingularization.FunctorialResolution.GoodSetups.TraceCenterBaseChange.BaseChange
