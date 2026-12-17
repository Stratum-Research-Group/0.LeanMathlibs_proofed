import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.ChartComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.LocalRingMaps
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.ModelEquivalence

section
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_toric_chart_model_equiv {p : ℕ} {C : Subalgebra k K} (hFG : C.FG) (hN : IsIntegrallyClosed C) {r : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p C Q e α) (f' : K) (hf : f' ∈ C)
    (hrad : ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec C, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {f'}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α}) :
    ∃ (K₀ : Type u) (_ : Field K₀) (_ : Algebra k K₀) (_ : FaithfulSMul k K₀) (A₀ : Subalgebra k K₀)
      (e₀ : Fin r → K₀ˣ) (_ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A₀ Q e₀ α) (ε : C ≃+* A₀),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₀ ∧ (∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {((ε ⟨f', hf⟩ : A₀) : K₀)}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₀ α}) := by
  let K₀ := FractionRing C
  let j : K₀ →ₐ[k] K := IsFractionRing.liftAlgHom (g := C.val) Subtype.val_injective
  have hj : ∀ c : C, j (algebraMap C K₀ c) = c := fun c => by
    exact IsFractionRing.lift_algebraMap (K := K₀) (g := (C.val : C →+* K)) Subtype.val_injective c
  have hjinj : Function.Injective j := j.toRingHom.injective
  have hfaith : FaithfulSMul k K₀ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro a b hab
    apply (faithfulSMul_iff_algebraMap_injective k K).1 inferInstance
    rw [← j.commutes, ← j.commutes, hab]
  let g := IsScalarTower.toAlgHom k C K₀
  have hginj : Function.Injective g := IsFractionRing.injective C K₀
  let A₀ : Subalgebra k K₀ := g.range
  have hmap : A₀.map j = C := by
    ext x
    constructor
    · rintro ⟨y, ⟨c, rfl⟩, rfl⟩
      change j (algebraMap C K₀ c) ∈ C
      rw [hj]; exact c.2
    · intro hx
      exact ⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hj ⟨x, hx⟩⟩
  have hpre : ∀ x : K, (∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b) → ∃ x₀ : K₀, j x₀ = x := by
    rintro x ⟨a, ha, b, hb, -, rfl⟩
    exact ⟨algebraMap C K₀ ⟨a, ha⟩ / algebraMap C K₀ ⟨b, hb⟩, by rw [map_div₀, hj, hj]⟩
  choose x₀ hx₀ using fun i => hpre _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_coordinate_eq_div T i)
  let e₀ : Fin r → K₀ˣ := fun i => Units.mk0 (x₀ i) (fun h => by
    have := hx₀ i; rw [h, map_zero] at this; exact (e i).ne_zero this.symm)
  have he : ∀ i, j (e₀ i) = e i := fun i => hx₀ i
  let T' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p (A₀.map j) Q e α := hmap.symm ▸ T
  let ε : C ≃ₐ[k] A₀ := AlgEquiv.ofInjective g hginj
  have hε : ∀ c : C, ((ε c : A₀) : K₀) = algebraMap C K₀ c := fun c => rfl
  refine ⟨K₀, inferInstance, inferInstance, hfaith, A₀, e₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.toricChartComap hjinj T' e₀ he, ε.toRingEquiv, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · change g.range.FG
      rw [← Algebra.map_top]
      exact ((Subalgebra.fg_top C).2 hFG).map g
    · intro x
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
      refine ⟨g a, ⟨a, rfl⟩, g b, ⟨b, rfl⟩, ?_, rfl⟩
      exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)
    · intro x hx
      obtain ⟨P, hmon, hP⟩ := hx
      have hIC : IsIntegral C x := by
        refine ⟨P.map (ε.symm : A₀ →+* C), hmon.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have : (algebraMap C K₀).comp (ε.symm : A₀ →+* C) = algebraMap A₀ K₀ := by
          ext a; change ((ε (ε.symm a) : A₀) : K₀) = a; rw [ε.apply_symm_apply]
        rw [this]; exact hP
      obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := C) (K := K₀)).1 hIC
      exact ⟨y, rfl⟩
  · intro R₀ hR₀
    have hR' : R₀.map j ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec C := by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.map_mem_localRings hjinj hR₀
      rwa [hmap] at this
    have hR := hrad _ hR'
    have hf₀ : j ((ε.toRingEquiv ⟨f', hf⟩ : A₀) : K₀) = f' := hj _
    ext x
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.map_mem_radical_map_iff j, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.map_mem_radical_map_iff j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.image_span_map, Set.image_singleton, Set.image_singleton, hf₀,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.map_monomial j e₀ e he]
    exact Set.ext_iff.1 hR (j x)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.ModelEquivalence
