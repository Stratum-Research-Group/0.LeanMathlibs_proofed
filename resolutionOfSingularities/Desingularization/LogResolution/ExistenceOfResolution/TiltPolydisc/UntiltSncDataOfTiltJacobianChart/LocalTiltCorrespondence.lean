import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleMonomialNeighborhoodConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalDataRegular
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.GeneratedSubring
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.GeneratedSubringValuationBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.LocalTiltCorrespondence
section
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localTiltCorrespondence {p : ℕ} {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (R : Subalgebra Λ K)
    [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R] [IsFractionRing R K]
    {n : ℕ} {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (z : Ideal S')
    {B LL : Type u} [CommRing B] [IsDomain B] [IsLocalRing B] [IsRegularLocalRing B] [Field LL] [Algebra B LL]
    [IsFractionRing B LL]
    (ψ : S' →+* B) (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom (C'.equation p) z ψ) (ιK : K →+* LL) (φ : R →+* B)
    (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsCompatibleLocalHom R ιK φ) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsUniquePrimeOver φ ψ) (hDi : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.HasDistinctCoordinateContractions C' φ ψ)
    (hfs : letI := ιK.toAlgebra; FiniteDimensional K LL ∧ Algebra.IsSeparable K LL)
    (hfg : ∃ G : Finset S', ∀ y : S', ψ y ∈ Subring.closure (Set.range φ ∪ ψ '' G))
    (C : Type u) [Field C] [IsAlgClosed C] [Algebra K C] (VC : ValuationSubring C)
    (hVR : ∀ x : R, algebraMap K C x ∈ VC) (hVm : ∀ x ∈ maximalIdeal R, VC.valuation (algebraMap K C x) < 1)
    (hOne : letI := ιK.toAlgebra; ∀ sg₁ sg₂ : LL →ₐ[K] C,
      (∀ b : B, sg₁ (algebraMap B LL b) ∈ VC) → (∀ b ∈ maximalIdeal B, VC.valuation (sg₁ (algebraMap B LL b)) < 1) →
      (∀ b : B, sg₂ (algebraMap B LL b) ∈ VC) → (∀ b ∈ maximalIdeal B, VC.valuation (sg₂ (algebraMap B LL b)) < 1) →
      sg₁ = sg₂)
    (hrsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i : Fin C'.xs.card => ψ (C'.coord (C'.xs.orderEmbOfFin rfl i))))
    (π₀ : R) (hπ₀ : ∃ w : B, IsUnit w ∧ φ π₀ = ψ (∏ l, C'.coord l ^ C'.α l) * w) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasEtaleMonomialNeighborhood R π₀ ∧ (IsRegularLocalRing R ∧ ∃ x0 : Fin C'.xs.card → R, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x0 ∧
      (∀ l, ∃ w : B, IsUnit w ∧ φ (x0 l) = ψ (C'.coord (C'.xs.orderEmbOfFin rfl l)) * w) ∧
      Ideal.span {π₀} = Ideal.span {∏ l, x0 l ^ C'.α (C'.xs.orderEmbOfFin rfl l)}) := by
  classical
  letI iKL : Algebra K LL := ιK.toAlgebra
  letI iRB : Algebra R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.leftToGeneratedSubring φ ψ).toAlgebra
  letI iRL : Algebra R LL := (ιK.comp (algebraMap R K)).toAlgebra
  haveI t1 : IsScalarTower R K LL := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  haveI t2 : IsScalarTower R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) LL := IsScalarTower.of_algebraMap_eq (fun x => (hφ.1 x).symm)
  haveI hfr : IsFractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) LL := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isFractionRing_generatedSubring φ ψ hBz
  haveI hft : Algebra.FiniteType R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.finiteType_generatedSubring φ ψ hfg
  have hφinj : Function.Injective φ := by
    intro x y h
    have : ιK (x : K) = ιK (y : K) := by rw [← hφ.1, ← hφ.1, h]
    exact Subtype.ext (ιK.injective this)
  haveI hfa : FaithfulSMul R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) := (faithfulSMul_iff_algebraMap_injective _ _).2 (fun x y h =>
    hφinj (congrArg Subtype.val h))
  obtain ⟨hfd, hsep⟩ := hfs
  haveI := hfd
  haveI := hsep
  let q := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.maximalIdealComap φ ψ
  let e : Localization.AtPrime q ≃+* B := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizationGeneratedSubringEquiv φ ψ hBz).toRingEquiv
  have he : ∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ, e (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) (Localization.AtPrime q) b) = (b : B) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizationGeneratedSubringEquiv_algebraMap φ ψ hBz
  have heR : ∀ x : R, e (algebraMap R (Localization.AtPrime q) x) = φ x := fun x => by
    rw [IsScalarTower.algebraMap_apply R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) (Localization.AtPrime q), he]; rfl
  let emb := C'.xs.orderEmbOfFin rfl
  let x' : Fin C'.xs.card → Localization.AtPrime q := fun l => e.symm (ψ (C'.coord (emb l)))
  let α' : Fin C'.xs.card → ℕ := fun l => C'.α (emb l)
  have hx'e : ∀ l, e (x' l) = ψ (C'.coord (emb l)) := fun l => e.apply_symm_apply _
  have hspan : ∀ a b : Localization.AtPrime q, Ideal.span {a} = Ideal.span {b} ↔
      Ideal.span {e a} = Ideal.span {e b} := by
    intro a b
    constructor
    · intro h
      have := congrArg (Ideal.map e) h
      simpa [Ideal.map_span] using this
    · intro h
      have := congrArg (Ideal.map e.symm) h
      simpa [Ideal.map_span] using this
  have hmemspan : ∀ (a b : Localization.AtPrime q), a ∈ Ideal.span {b} ↔ e a ∈ Ideal.span {e b} := by
    intro a b
    simp only [Ideal.mem_span_singleton]
    constructor
    · exact fun h => map_dvd e h
    · intro h
      have := map_dvd e.symm h
      simpa using this
  have c1 : ∀ q' : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ), q'.IsPrime → q'.comap (algebraMap R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ)) = maximalIdeal R → q' = q := by
    intro q' hq' hc
    ext b
    refine (hU q' hq' (fun x => ?_) b).trans Iff.rfl
    rw [← hc]; rfl
  have c2 : q.comap (algebraMap R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ)) = maximalIdeal R := by
    ext x
    show φ x ∈ maximalIdeal B ↔ x ∈ maximalIdeal R
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
    exact not_congr ⟨hφ.2 x, fun h => h.map φ⟩
  have c5 : ∀ sg₁ sg₂ : LL →ₐ[K] C,
      (∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ, sg₁ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) LL b) ∈ VC) →
      (∀ b ∈ q, VC.valuation (sg₁ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) LL b)) < 1) →
      (∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ, sg₂ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) LL b) ∈ VC) →
      (∀ b ∈ q, VC.valuation (sg₂ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) LL b)) < 1) → sg₁ = sg₂ := by
    intro sg₁ sg₂ a1 a2 b1 b2
    obtain ⟨a1', a2'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.valuation_le_of_generatedSubring VC hBz hφ hU hVm sg₁ a1 a2
    obtain ⟨b1', b2'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.valuation_le_of_generatedSubring VC hBz hφ hU hVm sg₂ b1 b2
    exact hOne sg₁ sg₂ a1' a2' b1' b2'
  haveI c6 : IsRegularLocalRing (Localization.AtPrime q) := IsRegularLocalRing.of_ringEquiv e.symm
  have c7 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isPartOfRegularSystemOfParameters_map_ringEquiv e.symm hrsp
  have c8 : ∀ l, 1 ≤ α' l := fun l => C'.α_pos _ (Finset.orderEmbOfFin_mem _ rfl l)
  have c9 : Ideal.span {algebraMap R (Localization.AtPrime q) π₀} = Ideal.span {∏ l, x' l ^ α' l} := by
    rw [hspan, heR, map_prod]
    simp only [map_pow, hx'e]
    obtain ⟨w, hw, hπw⟩ := hπ₀
    rw [hπw, Ideal.span_singleton_mul_right_unit hw, map_prod]
    simp only [map_pow]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.prod_pow_eq_prod_orderEmbOfFin C'.xs (fun l => ψ (C'.coord l)) C'.α C'.α_zero]
  have hcomap : ∀ l, (Ideal.span {x' l}).comap (algebraMap R (Localization.AtPrime q)) =
      (Ideal.span {ψ (C'.coord (emb l))}).comap φ := by
    intro l; ext x
    simp only [Ideal.mem_comap]
    rw [hmemspan, heR, hx'e]
  have c10 : ∀ l l', (Ideal.span {x' l}).comap (algebraMap R (Localization.AtPrime q)) =
      (Ideal.span {x' l'}).comap (algebraMap R (Localization.AtPrime q)) → l = l' := by
    intro l l' h
    rw [hcomap, hcomap] at h
    exact emb.injective (hDi _ (Finset.orderEmbOfFin_mem _ rfl l) _ (Finset.orderEmbOfFin_mem _ rfl l') h)
  refine ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ, LL, C, inferInstance, inferInstance,
    iRB, hft, hfa, inferInstance, inferInstance, hfr, iKL, iRL, t1, t2, hfd, hsep, inferInstance, inferInstance,
    inferInstance, VC, q, inferInstance, C'.xs.card, x', α', c1, c2, hVR, hVm, c5, c6, c7, c8, c9, c10⟩, ?_⟩
  have hTR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularMonomialDescendsFromUniquePrime.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.local_data_regular
  obtain ⟨hreg, x0, hx0, hw, hπ⟩ := @hTR R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) K LL C _ _ _ _ _ _ _ iRB hft hfa _ _ _ _ _ hfr iKL iRL t1 t2
    hfd hsep _ _ _ VC q _ C'.xs.card x' α' π₀ c1 c2 hVR hVm c5 c6 c7 c8 c9 c10
  refine ⟨hreg, x0, hx0, fun l => ?_, hπ⟩
  obtain ⟨w, hwu, hwe⟩ := hw l
  refine ⟨e w, hwu.map e, ?_⟩
  rw [← heR, hwe, map_mul, hx'e]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.LocalTiltCorrespondence
