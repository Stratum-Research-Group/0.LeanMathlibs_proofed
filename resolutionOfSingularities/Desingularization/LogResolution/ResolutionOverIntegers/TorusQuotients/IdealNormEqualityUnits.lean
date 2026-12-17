import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TrivialPointValues
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem one_mem_boundaryIdeal_top (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) [FaithfulSMul k L] {j : ℕ} (F : EquivariantBoundaryVariety k L j) :
    (1 : L) ∈ F.π ⊤ := by
  obtain ⟨A, hA, -, hAX⟩ := hV.pt F.var (hV.top F.var)
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := F.idl A hA hAX
  rw [hS ⊤ (hB.top hA.2.1)]
  have hmem : (⟨f⁻¹, trivial⟩ : (⊤ : Subalgebra k L)) • f ∈ Submodule.span (⊤ : Subalgebra k L) S :=
    Submodule.smul_mem _ _ (Submodule.subset_span hfS)
  have e : (⟨f⁻¹, trivial⟩ : (⊤ : Subalgebra k L)) • f = 1 := by
    show f⁻¹ * f = 1
    exact inv_mul_cancel₀ hf0
  rw [e] at hmem
  exact hmem

theorem exists_isUnitIn_mul_eq_of_idealNorm_eq (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hVT : ValuativeCriterion k) (hIc : IntegralClosureProperties k) (hP : ValuativePointProperties k)
    [FaithfulSMul k L] {j : ℕ} (F : EquivariantBoundaryVariety k L j) {l : ℕ} (v : Fin l → L) (Nn Dd : IdealSheaf k L) (a d : ℕ)
    (b : Fin l → ℤ)
    (hn : ∀ w' ∈ F.tube F.X, (idealNorm F.X Nn w' / idealNorm F.X Dd w') ^ d =
      idealNorm F.X F.π w' ^ a * ∏ i, w'.v (v i) ^ b i)
    {Q : Subalgebra k L} (hQ : Q ∈ F.X) {m₁ m₂ g : L} (hm₁ : m₁ ∈ Q) (hm₂ : m₂ ∈ Q) (hg : g ∈ Q)
    (h1 : Nn Q = spanIn Q {m₁}) (h2 : Dd Q = spanIn Q {m₂}) (hgπ : F.π Q = spanIn Q {g})
    (h10 : m₁ ≠ 0) (h20 : m₂ ≠ 0) (hg0 : g ≠ 0) (hv0 : ∀ i, v i ≠ 0) :
    ∃ ε, IsUnitIn Q ε ∧ m₁ ^ d * ∏ i, v i ^ (-b i).toNat = ε * (m₂ ^ d * g ^ a * ∏ i, v i ^ (b i).toNat) := by
  obtain ⟨A, hA, hQA, -⟩ := hV.pt F.var hQ
  refine exists_isUnitIn_eq_mul_of_toFun_eq hB hVT hIc ⟨A, hA, hQA⟩ ?_ ?_ ?_
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h20) (pow_ne_zero _ hg0))
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hv0 i))
  · exact mul_ne_zero (pow_ne_zero _ h10) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hv0 i))
  intro w hw hc
  have htube : w ∈ F.tube F.X := ⟨by rw [hw]; exact hV.top F.var, by rw [hw]; exact one_mem_boundaryIdeal_top hB hV F,
    Q, hQ, hc⟩
  have nrm : ∀ (J : IdealSheaf k L) (m : L), m ∈ Q → J Q = spanIn Q {m} → idealNorm F.X J w = w.v m := by
    intro J m hm hJ
    obtain ⟨g', hg', e⟩ := (hP.norm F.var hQ hc (Set.finite_singleton m) (Set.singleton_nonempty m)
      (Set.singleton_subset_iff.2 hm) hJ).1
    rw [Set.mem_singleton_iff.1 hg'] at e
    exact e
  have key := hn w htube
  rw [nrm Nn m₁ hm₁ h1, nrm Dd m₂ hm₂ h2, nrm F.π g hg hgπ] at key
  have hr := pow_mul_prod_toNat_eq_of_div_pow_eq Finset.univ (fun i => w.v (v i)) b a d (toFun_ne_zero_of_point_eq_top w hw h20)
    (fun i => toFun_ne_zero_of_point_eq_top w hw (hv0 i)) key
  simp only [toFun_mul_of_point_eq_top w hw, toFun_pow_of_point_eq_top w hw, toFun_prod_of_point_eq_top w hw]
  exact hr
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorBlowup
