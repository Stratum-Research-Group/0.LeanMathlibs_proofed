import Desingularization.SemistableReduction.PolydiscInvariance.IntegralClosureMonomialPowers
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.StableExponentComponents
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.le_of_dominates_of_le (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    {R R1 S : Subalgebra k K} (hR : R ∈ X) (hR1 : R1 ∈ X) (hS : BirationalAlgebra.IsLocalSubalgebra S) (hRS : R ≤ S) (hd : Desingularization.LogRegularModels.Dominates S R1) :
    R ≤ R1 := by
  obtain ⟨A1, -, hRA1, hA1X⟩ := L.var.pt hX hR
  obtain ⟨R3, ⟨hCentreMem, hd3⟩, -⟩ := L.base.centre hS ((_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.le_of_mem_spec L hRA1).trans hRS)
  have e := L.var.dom_eq hX hR1 (hA1X hCentreMem) hS hd hd3
  subst e
  intro x hx
  obtain ⟨-, hfr⟩ := (L.base.spec_iff.1 hRA1).2
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
  have hbR1 : b ∈ R1 := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.le_of_mem_spec L hCentreMem hb
  have hbU1 : Desingularization.LogRegularModels.IsUnitIn R1 b := by
    by_contra hn
    exact (hd.2 ⟨hbR1, hn⟩).2 ⟨hRS hbU.1, hbU.2.1, hRS hbU.2.2⟩
  rw [div_eq_mul_inv]
  exact R1.mul_mem (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.le_of_mem_spec L hCentreMem ha) hbU1.2.2

variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_eq_mul_monomial_of_isHomogeneous (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {x : B.K} (hx : BirationalAlgebra.IsHomogeneous B.F.G x) :
    ∃ f : A.K, ∃ e : ι → ℤ, x = i f * ∏ t, v t ^ e t := by
  obtain ⟨σ, hσ⟩ := hc.wt
  obtain ⟨w, hw⟩ := hx
  have h1 := (hCubeGradingDetermined i ι v N A.F.G B.F.G σ ⟨hc.pos, hc.indep, hc.gen⟩ hσ).1 (fun a => w (σ.symm (Sum.inl a)))
    (fun t => w (σ.symm (Sum.inr t)))
  have hw' : (fun b => Sum.elim (fun a => w (σ.symm (Sum.inl a))) (fun t => w (σ.symm (Sum.inr t))) (σ b)) = w := by
    funext b
    rcases h : σ b with a | t
    · simp only [Sum.elim_inl]
      rw [← h, Equiv.symm_apply_apply]
    · simp only [Sum.elim_inr]
      rw [← h, Equiv.symm_apply_apply]
  rw [hw'] at h1
  have : x ∈ (B.F.G.pc w : Set B.K) := hw
  rw [h1] at this
  obtain ⟨f, -, rfl⟩ := this
  exact ⟨f, _, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.cubeCoordinate_ne_zero (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) (a : ι) : v a ≠ 0 :=
  (((Fm.cubeProperties A B i ι v N hc).2.2.2.2.2.1 a).2 ⊤ (L.var.top B.F.var)).2.1

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.integralClosureMulMonomialPow (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {ι : Type} [Fintype ι] (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K) (v : ι → B.K) (n : ℕ) : Desingularization.LogRegularModels.IdealSheaf k B.K :=
  BirationalAlgebra.integralClosureIdeal (mulIdeal Ξ (principalIdeal ((∏ t, v t) ^ n)))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isCoherentIdeal_integralClosureMulMonomialPow (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K}
    (hΞ : B.IsStable Ξ) (n : ℕ) : Desingularization.LogRegularModels.IsCoherentIdeal B.space (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.integralClosureMulMonomialPow B Ξ v n) ∧ B.F.G.IsInvariantIdeal B.space (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.integralClosureMulMonomialPow B Ξ v n) ∧
      ∀ R'' ∈ B.space, ∀ p', _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember B.c R'' p' → BallFamilies.PreservesCoeffs p'.τ (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.integralClosureMulMonomialPow B Ξ v n R'') := by
  have hP : B.IsStable (principalIdeal ((∏ t, v t) ^ n)) := by
    rw [← Finset.prod_pow]
    exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isStable_principalIdeal_prod_pow Fm C hc (fun _ => n)
  have hM : B.IsStable (mulIdeal Ξ (principalIdeal ((∏ t, v t) ^ n))) := ((C.see.st B).2.2 _ _ hΞ hP).1
  have hInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable B.c B.space (mulIdeal Ξ (principalIdeal ((∏ t, v t) ^ n))) := ⟨hM.1.1, hM.1.2.1, hM.2⟩
  have hEqv := (FC.chainProperties.eqv_of_inv_blowup B.c B.F.var B.F.inv hInv).1
  have hS := (FC.stability.icl_rad B.c B.F.var B.F.inv hEqv hInv).1
  exact ⟨hS.1, L.iclInv hM.1.1 hM.1.2.1, hS.2⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_pow_mul_mem_integralClosureMulMonomialPow (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K} (hΞ : B.IsStable Ξ) (n : ℕ) :
    ∃ K : ℕ, ∀ R ∈ A.space, ∀ p ∈ A.F.π R, ∀ R'' ∈ B.space, R.map i ≤ R'' → ∀ d : ι → ℕ,
      i (p ^ K) * ∏ t, v t ^ d t ∈ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.integralClosureMulMonomialPow B Ξ v n R'' := by
  have hπB : Desingularization.LogRegularModels.IsCoherentIdeal B.space B.uniformizerIdeal := (L.model.var (L.model.self B.F).1).2.2.2.1.1
  obtain ⟨M₀, hM₀⟩ := L.idls.pow_le B.F.var hΞ.1.1 hπB hΞ.1.2.2
  refine ⟨M₀ + n * ∑ a, N a, ?_⟩
  intro R hR p hp R'' hR'' hle d
  have h'' : R'' ∈ B.F.X := hR''
  rw [hc.X_eq] at h''
  obtain ⟨R1, hR1, hd1, hspec⟩ := h''
  have hl := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isLocalSubalgebra_of_mem L B.F.var hR''
  have hRR1 : R ≤ R1 :=
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.le_of_dominates_of_le L A.F.var hR hR1 (isLocalSubalgebra_comap i hl) (fun x hx => hle ⟨x, hx, rfl⟩) (dominates_comap i hd1)
  have hpR1 : p ∈ A.F.π R1 := by
    rw [L.idls.gen A.F.var A.F.idl hR hR1 hRR1]
    exact mem_spanIn_of_mem hp
  have hR''le := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.le_of_mem_spec L hspec
  have hv0 : ∀ a, v a ≠ 0 := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.cubeCoordinate_ne_zero L Fm hc
  have hv : ∀ a, v a ∈ R'' := fun a =>
    hR''le (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))))
  have hq : ∀ a, i p ^ N a / v a ∈ R'' := by
    intro a
    apply hR''le
    apply le_normalization
    apply Algebra.subset_adjoin
    refine Or.inr (Set.mem_iUnion.2 ⟨a, p ^ N a, ?_, by show i (p ^ N a) / v a = _; rw [map_pow]⟩)
    show p ^ N a ∈ ((Submodule.span R1 (A.F.π R1) ^ N a : Submodule R1 A.K) : Set A.K)
    exact Submodule.pow_mem_pow _ (subset_span hpR1) _
  have hip : i p ∈ B.uniformizerIdeal R'' := by
    show i p ∈ Desingularization.LogRegularModels.pullback B.F.X B.F.π R''
    rw [L.idls.pull_self B.F.var B.F.idl hR'', hc.π_eq R'' hR'', pullAlong_apply_eq_spanIn_image i L.var A.F.var hR1 hl hd1]
    exact mem_spanIn_of_mem ⟨p, hpR1, rfl⟩
  have hpow : i p ^ M₀ ∈ Ξ R'' := by
    apply hM₀ M₀ le_rfl R'' hR''
    show i p ^ M₀ ∈ ((Submodule.span R'' (B.uniformizerIdeal R'') ^ M₀ : Submodule R'' B.K) : Set B.K)
    exact Submodule.pow_mem_pow _ (subset_span hip) _
  set y := ∏ a, (i p ^ N a / v a) ^ n
  have hy : y ∈ R'' := Subalgebra.prod_mem _ (fun a _ => Subalgebra.pow_mem _ (hq a) _)
  have hvd : ∏ t, v t ^ d t ∈ R'' := Subalgebra.prod_mem _ (fun a _ => Subalgebra.pow_mem _ (hv a) _)
  have hy' : y * (∏ t, v t) ^ n = i p ^ (n * ∑ a, N a) := by
    simp only [y]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl (fun a _ => show (i p ^ N a / v a) ^ n * v a ^ n = i p ^ (n * N a) by
      rw [← mul_pow, div_mul_cancel₀ _ (hv0 a), ← pow_mul, mul_comm])]
    rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  have e : i (p ^ (M₀ + n * ∑ a, N a)) * ∏ t, v t ^ d t =
      (i p ^ M₀ * (y * ∏ t, v t ^ d t)) * (∏ t, v t) ^ n := by
    rw [map_pow, pow_add, ← hy']
    ring
  rw [e]
  apply L.icl.span.2.2.1
  apply mem_spanIn_of_mem
  apply mem_spanIn_of_mem
  exact ⟨_, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.mul_mem_of_isCoherentIdeal L hΞ.1.1 hR'' (R''.mul_mem hy hvd) hpow, _, mem_spanIn_singleton_self _ _, by ring⟩

end
end Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
