import Desingularization.SemistableReduction.StableCharts.HenselianValuesInHenselization
import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

def unitBallSubalgebra {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (M : IntermediateField k Ω) : Subalgebra k Ω where
  carrier := {f | f ∈ M ∧ ‖f‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨M.mul_mem ha.1 hb.1, by
    rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  add_mem' {a b} ha hb := ⟨M.add_mem ha.1 hb.1,
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  algebraMap_mem' c := ⟨M.algebraMap_mem c, by
    by_cases hc : c = 0
    · simp [hc]
    · exact (LocalHenselianPoint.normValuation_eq_one_iff.1 (hw c hc)).le⟩

theorem apply_mem_henselization_of_isHenselianFunctionWithResidue {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
    [Algebra k Ω] (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1)
    {A : Type u} [CommRing A] {I : Ideal A} {F : (A →+* Ω) → Ω} {a₀ : A} (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I F a₀)
    (π : A →+* Ω) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (M : IntermediateField k Ω) (hM : ∀ z, π z ∈ M) :
    F π ∈ Desingularization.henselization (normValuation Ω) M := by
  classical
  obtain ⟨p, z, -, hF⟩ := hf
  set S : Subalgebra k Ω := unitBallSubalgebra hw M with hSdef
  have hSR : ∀ f ∈ S, ‖f‖ ≤ 1 := fun f hf => hf.2
  have hSloc : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S := fun f hf h1 =>
    ⟨M.inv_mem hf.1, by rw [norm_inv, h1, inv_one]⟩
  have hmemS : ∀ a, π a ∈ S := fun a => ⟨hM a, hπ.1 a⟩
  let πS : A →+* S := π.codRestrict S hmemS
  have hadm : Desingularization.HenselianFunctions.IsAdmissible I π := hπ
  have hπI := hπ.2
  obtain ⟨y, hy, -⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π hadm
  have hFπ : F π = eval₂ π y z := hF π hadm y hy
  set H : Fin p.m → MvPolynomial (Fin p.m) S := fun i => MvPolynomial.map πS (p.G i) with hHdef
  have hcomp : (algebraMap S Ω).comp πS = π := RingHom.ext fun _ => rfl
  have hev : ∀ (q : MvPolynomial (Fin p.m) A) (t : Fin p.m → Ω),
      eval₂ (algebraMap S Ω) t (MvPolynomial.map πS q) = eval₂ π t q := fun q t => by
    rw [eval₂_map, hcomp]
  have hj : HenselEtaleLift.jacobianDet H = MvPolynomial.map πS (HenselEtaleLift.jacobianDet p.G) := by
    unfold HenselEtaleLift.jacobianDet
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [H, pderiv_map]
  have hyn : ∀ i, ‖y i‖ ≤ 1 := fun i => Desingularization.HenselianFunctions.IsHenselianFunction.norm_le_one_of_isHenselSolution hadm hy i
  set X₀ := π (aeval p.y₀ (HenselEtaleLift.jacobianDet p.G)) with hX₀
  have hX₀n : ‖X₀‖ = 1 := by
    obtain ⟨u, hu⟩ := p.hJ
    have h1 := hπI _ hu
    rw [← HenselEtaleLift.aeval_jacobianDet, map_sub, map_mul, map_one] at h1
    have h2 : ‖π u * X₀‖ = 1 := LocalHenselianPoint.norm_eq_one_of_norm_sub_lt_one norm_one h1
    refine le_antisymm (hadm.1 _) ?_
    by_contra hc
    push Not at hc
    rw [norm_mul] at h2
    have : ‖π u‖ * ‖X₀‖ < 1 := lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hadm.1 u)) hc
    rw [h2] at this
    exact lt_irrefl _ this
  have hX₀e : eval₂ π (fun i => π (p.y₀ i)) (HenselEtaleLift.jacobianDet p.G) = X₀ := Desingularization.HenselianFunctions.IsHenselianFunction.eval₂_map_eq_aeval π p.y₀ _
  have hdet : ‖eval₂ (algebraMap S Ω) y (HenselEtaleLift.jacobianDet H)‖ = 1 := by
    rw [hj, hev]
    obtain ⟨-, h2⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.norm_eval₂_le_one_and_sub_lt_one π hadm.1 y (fun i => π (p.y₀ i)) hyn (fun i => hadm.1 _) hy.2 (HenselEtaleLift.jacobianDet p.G)
    rw [hX₀e] at h2
    exact LocalHenselianPoint.norm_eq_one_of_norm_sub_lt_one hX₀n h2
  obtain ⟨Gθ, θ₀, θ, hH, hyθ⟩ := LocalHenselianPoint.exists_isHenselianRoot_of_norm_jacobianDet_eq_one hSR hSloc H (fun i => πS (p.y₀ i)) y
    (fun i => by rw [hev]; exact hy.1 i) hy.2 hdet
  have hθ : θ ∈ Desingularization.henselization (normValuation Ω) M :=
    hH.mem_henselization (fun f hf => LocalHenselianPoint.normValuation_le_one_iff.2 (hSR f hf)) (fun f hf => hf.1)
  let E : IntermediateField k Ω := Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosureDistance.henselization (normValuation Ω) M
  have hME : ∀ f ∈ M, f ∈ E := fun f hf => Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosureDistance.self_subset_henselization (normValuation Ω) M hf
  have hsup : S ⊔ Algebra.adjoin k {θ} ≤ E.toSubalgebra :=
    sup_le (fun f hf => hME f hf.1) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθ))
  have hyE : ∀ i, y i ∈ E := by
    intro i
    obtain ⟨g, hg, h, hh, -, hgh⟩ := hyθ i
    rw [hgh]
    exact E.div_mem (hsup hg) (hsup hh)
  have key : ∀ q : MvPolynomial (Fin p.m) A, eval₂ π y q ∈ E := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => rw [eval₂_C]; exact hME _ (hM a)
    | add q r hq hr => rw [eval₂_add]; exact E.add_mem hq hr
    | mul_X q i hq => rw [eval₂_mul, eval₂_X]; exact E.mul_mem hq (hyE i)
  rw [hFπ]
  exact key z

end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension
