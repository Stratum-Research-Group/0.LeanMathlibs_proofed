import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.GaussValueOne
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint Polynomial
universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']

theorem exists_lift_isCentredAt_radiusTorsorChart (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hp : ValuativePointProperties k) (w : LocalSeminorm k K) {T : K'} (hT : Transcendental K T)
    (hadj : IntermediateField.adjoin K {T} = ⊤) {A : Subalgebra k K} (hA : IsNormalAffineChart A) (hwA : w.R ∈ spec A)
    (hA1 : ∀ a ∈ A, w.v a ≤ 1) {m₁ m₂ : K} {r : ℕ} (hm1A : m₁ ∈ A) (hm2A : m₂ ∈ A)
    (h₁ : IsUnitIn w.R m₁) (h₂ : IsUnitIn w.R m₂) {t : ℝ} (ht : 0 < t) (htr : t ^ r * w.v m₂ = w.v m₁) :
    ∃ w' : LocalSeminorm k K', w'.R ∈ spec (radiusTorsorChart A m₁ m₂ r T) ∧ w'.RestrictsTo w ∧
      (∃ R ∈ spec (radiusTorsorChart A m₁ m₂ r T), w'.IsCentredAt R) ∧ radiusTorsorChart A m₁ m₂ r T ≤ w'.R ∧
      (∀ x ∈ w'.R, x ∈ gaussPointSupport w t ht T hT ∧ w'.v x = gaussValue w t ht T hT x) ∧
      (∀ c ∈ radiusTorsorChart A m₁ m₂ r T, c ∈ gaussPointSupport w t ht T hT ∧ gaussValue w t ht T hT c ≤ 1) := by
  have hAR : A ≤ w.R := (hB.spec_iff.1 hwA).2.1
  set G := gaussPoint w t ht T hT with hG
  have hCG := radiusTorsorChart_le_valuationSubalgebra w ht hT hB hadj hA hAR hA1 hm1A hm2A h₁ h₂ htr
  set C := radiusTorsorChart A m₁ m₂ r T with hC
  have hAC : ∀ {a : K}, a ∈ A → algebraMap K K' a ∈ C := fun ha =>
    RadiusTorsor.le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨_, ha, rfl⟩))
  let v' : C → ℝ := fun c => G.v c
  have hv : IdealNormsSeparatePoints.IsBoundedNonarchAbsValue v' :=
    { one := G.one
      zero := RadiusTorsor.toFun_zero G
      mul := fun a b => G.mul _ (hCG a.2).1 _ (hCG b.2).1
      add := fun a b => G.add _ (hCG a.2).1 _ (hCG b.2).1
      nonneg := fun a => G.nonneg _
      le_one := fun a => (hCG a.2).2 }
  set w' := IdealNormsSeparatePoints.toPoint hv with hw'
  have key : ∀ x ∈ w'.R, x ∈ G.R ∧ w'.v x = G.v x := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (IdealNormsSeparatePoints.mem_localizationAt_ker_iff hv).1 hx
    have hbu : IsUnitIn G.R (b : K') := by
      by_contra hn
      exact hb ((G.supp _ (hCG b.2).1).2 hn)
    have hxG : (a : K') / b ∈ G.R := by
      rw [div_eq_mul_inv]
      exact mul_mem (hCG a.2).1 hbu.2.2
    refine ⟨hxG, ?_⟩
    show IdealNormsSeparatePoints.extendDiv v' ((a : K') / b) = G.v ((a : K') / b)
    rw [IdealNormsSeparatePoints.extendDiv_div hv a b hb]
    have e : G.v (a : K') = G.v ((a : K') / b) * G.v b := by
      rw [← G.mul _ hxG _ (hCG b.2).1, div_mul_cancel₀ _ hbu.2.1]
    show G.v a / G.v b = _
    rw [e, mul_div_cancel_right₀ _ hb]
  have hdown : w.R = comapBase w'.R := by
    ext f
    constructor
    · intro hf
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := (hB.spec_iff.1 hwA).2.2 f hf
      show algebraMap K K' (a / b) ∈ w'.R
      rw [IdealNormsSeparatePoints.toPoint_point, IdealNormsSeparatePoints.mem_localizationAt_ker_iff]
      refine ⟨⟨_, hAC ha⟩, ⟨_, hAC hb⟩, ?_, by simp [map_div₀]⟩
      show G.v (algebraMap K K' b) ≠ 0
      rw [gaussPoint_apply, (gaussValue_algebraMap_coe w ht hT ⟨b, hAR hb⟩).2]
      exact fun h => ((w.supp _ (hAR hb)).1 h) hbu
    · intro hf
      exact mem_point_of_algebraMap_mem_gaussPointSupport w ht hT (key _ hf).1
  refine ⟨w', IdealNormsSeparatePoints.toPoint_point_mem_spec hv, ⟨hdown, fun f => ?_⟩, ?_, RadiusTorsor.le_of_mem_spec (IdealNormsSeparatePoints.toPoint_point_mem_spec hv),
    fun x hx => key x hx, fun c hc => hCG hc⟩
  · by_cases hf : f ∈ w.R
    · have hm : algebraMap K K' f ∈ w'.R := by
        have : f ∈ comapBase w'.R := hdown ▸ hf
        exact this
      rw [(key _ hm).2, gaussPoint_apply, (gaussValue_algebraMap_coe w ht hT ⟨f, hf⟩).2]
    · rw [w.junk f hf, w'.junk]
      intro hm
      exact hf (hdown ▸ (show f ∈ comapBase w'.R from hm))
  · refine hp.cen_ex (RadiusTorsor.le_of_mem_spec (IdealNormsSeparatePoints.toPoint_point_mem_spec hv)) fun c hc => ?_
    rw [show w'.v c = v' ⟨c, hc⟩ from IdealNormsSeparatePoints.toPoint_toFun_coe hv ⟨c, hc⟩]
    exact hv.le_one _

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
