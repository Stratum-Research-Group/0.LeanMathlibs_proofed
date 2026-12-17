import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.PrincipalIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isAdmissibleIdeal_of_subset {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V W : PointSpace k K} {J : IdealSheaf k K} (h : F.IsAdmissibleIdeal W J) (s : V ⊆ W) :
    F.IsAdmissibleIdeal V J :=
  ⟨fun A hA hAV => h.1 A hA (hAV.trans s), fun A hA hi hAV => h.2.1 A hA hi (hAV.trans s),
    fun R hR => h.2.2 R (s hR)⟩

theorem isCentredAt_of_dominates {w : LocalSeminorm k K} {R R0 : Subalgebra k K} (c : w.IsCentredAt R) (d : Dominates R R0) :
    w.IsCentredAt R0 := by
  refine ⟨le_trans d.1 c.1, fun f hf => ⟨(c.2 f (d.1 hf)).1, ?_⟩⟩
  rw [(c.2 f (d.1 hf)).2]
  constructor
  · intro h hu; exact h ⟨d.1 hu.1, hu.2.1, d.1 hu.2.2⟩
  · intro h hu; exact (d.2 ⟨hf, h⟩).2 hu

theorem dominates_trans {R R₁ R₀ : Subalgebra k K} (h₁ : Dominates R R₁) (h₀ : Dominates R₁ R₀) : Dominates R R₀ :=
  ⟨h₀.1.trans h₁.1, h₀.2.trans h₁.2⟩

theorem localSeminorm_toFun_pow (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) : ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by rw [pow_zero, pow_zero, w.one]
  | n+1 => by rw [pow_succ, pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, localSeminorm_toFun_pow w hx n]

variable [FaithfulSMul k K]

theorem isLocalSubalgebra_of_mem_isNormalVariety (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K}
    (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR; exact (hB.spec_iff.mp hRA).1

theorem pullback_eq_span_singleton_of_dominates (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {W W' : PointSpace k K} (hW : IsNormalVariety W)
    (hW' : IsNormalVariety W') {J : IdealSheaf k K} {R S : Subalgebra k K} {g : K} (hR : R ∈ W) (hS : S ∈ W')
    (hd : Dominates S R) (hJ : J R = spanIn R {g}) : pullback W J S = spanIn S {g} := by
  rw [hI.pull_at hW hR (isLocalSubalgebra_of_mem_isNormalVariety hB hV hW' hS) hd, hJ, RatioLevelIdeal.spanIn_spanIn_of_le hd.1]
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CubeBaseChange
