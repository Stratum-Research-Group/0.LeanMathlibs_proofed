import Desingularization.LogResolution.StableChartRefinement.ShiftedDynamics
import Desingularization.LogResolution.StableChartRefinement.FinerChartLift
import Desingularization.LogResolution.StableChartRefinement.UniformNormBound
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.ScaledParameterNorms
import Desingularization.LogResolution.StableChartRefinement.EvalThroughSecondChart
import Desingularization.LogResolution.AdjoinedVariables.GaussVariablesRatios
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

namespace CenterMembership

theorem norm_mul_div_gaussVariable_le_one (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (hB : IsLargeHahnField k Ω) (c : Fin X.e → Polynomial k)
    (i : Fin X.e) : ‖restrictPoint K.val (centerSubring X.C₂) X.ν₂ * (constantsAtRatio Z j c i / Y.u)‖ ≤ 1 := by
  have hcn : ‖constantsAtRatio Z j c i‖ ≤ 1 := norm_constantsAtRatio_le_one (fun c h0 => hB.triv c h0) Z hj c i
  have h1 : ‖constantsAtRatio Z j c i / Y.u‖₊ ≤ X.ρ := nnnorm_div_le_radius Y _ _ hcn rfl
  have h2 : X.ρ * ‖((X.ν₂ : K) : Ω)‖₊ ≤ 1 := X.ν_le.1
  have h3 : ‖restrictPoint K.val (centerSubring X.C₂) X.ν₂ * (constantsAtRatio Z j c i / Y.u)‖₊ ≤ 1 := by
    rw [nnnorm_mul]
    calc ‖restrictPoint K.val (centerSubring X.C₂) X.ν₂‖₊ * ‖constantsAtRatio Z j c i / Y.u‖₊
        ≤ ‖((X.ν₂ : K) : Ω)‖₊ * X.ρ := mul_le_mul_of_nonneg_left h1 zero_le
      _ ≤ 1 := by rw [mul_comm]; exact h2
  exact_mod_cast h3

theorem norm_map_eq_one_of_norm_eq_one (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (hB : IsLargeHahnField k Ω) [CompleteSpace Ω]
    {c : Fin X.e → Polynomial k} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hT : IsSpecialisationAt Z j c ϑ) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
    (hf : (f : Ω) ∈ X.C₁.R) (h1 : ‖(f : Ω)‖ = 1) : ‖ϑ f‖ = 1 := by
  have hK : (f : Ω) ∈ K := MonomialElements.mem_of_mem_centerRing X.C₁ hf
  let b : centerSubring X.C₁ := ⟨⟨f, hK⟩, hf⟩
  have e := hT.1 (restrictPoint K.val (centerSubring X.C₂)) (fun _ => rfl) b f rfl
  have hfm := (X.h₂ true).hf b (Subring.inclusion ((fun _ hf => GaussStableDynamics.centerRing_firstChart_le_secondChart X hf : centerSubring X.C₁ ≤ centerSubring X.C₂)) b) rfl
  have hadm := PushedPoint.isAdmissible_evalPoint X.C₂ (norm_mul_div_gaussVariable_le_one Z hj hB c)
  have hb := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hfm _ hadm).1
  have ev : Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) (fun i => restrictPoint K.val (centerSubring X.C₂) X.ν₂ * (constantsAtRatio Z j c i / Y.u))
      (MvPolynomial.C (Subring.inclusion ((fun _ hf => GaussStableDynamics.centerRing_firstChart_le_secondChart X hf : centerSubring X.C₁ ≤ centerSubring X.C₂)) b)) = (f : Ω) := by
    simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]; rfl
  rw [ev, ← e] at hb
  have : ϑ f = (f : Ω) + (ϑ f - (f : Ω)) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact hb.ne'), h1]
  exact max_eq_left hb.le

theorem exists_finset_map_mem_center (Z : GaussExtension Y) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)))) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω, (∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖) →
      ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ →
        ϑ f ∈ centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) := by
  classical
  obtain ⟨G, hG⟩ := Z.hA₁.1.exists_finset_eq_adjoin_union
  replace hG := hG.symm
  have memF : ∀ γ ∈ (κg : Set Ω) ∪ (G : Set Ω), γ ∈ X.C₃.R := fun γ hγ => by
    have hA : γ ∈ Z.A₁ := hG ▸ Algebra.subset_adjoin hγ
    have h1 : γ ∈ centerLocalization (normValuation Ω) Z.A₁ := le_centerSubalgebra Z.A₁ hA
    rw [← Z.hA₁.2] at h1
    exact GaussStableDynamics.centerRing_secondChart_le_thirdChart X (GaussStableDynamics.centerRing_firstChart_le_secondChart X h1)
  have key : ∀ γ ∈ (G : Set Ω), ∃ g' h' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, g' ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀) ∧
      h' ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀) ∧ ‖Z.Qb h'‖ = 1 ∧
      ∀ x : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (x : Ω) = γ → x * h' = g' := by
    intro γ hγ
    replace hγ : γ ∈ (κg : Set Ω) ∪ (G : Set Ω) := Or.inr hγ
    have hR := GaussStableDynamics.extendedPoint_mem_centerRing_chart Z (memF γ hγ)
    have hc : Z.Qb ⟨γ, GaussStableDynamics.mem_adjoinTuple_of_mem_thirdChart Z (memF γ hγ)⟩ ∈ centerLocalization (normValuation Ω)
        (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) := by rw [← hH₀]; exact hR
    obtain ⟨g, hg, h, hh, hw, he⟩ := hc
    have e : Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) =
        (Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)).map Z.Qb := (AlgHom.map_adjoin _ _).symm
    rw [e] at hg hh
    obtain ⟨g', hg', rfl⟩ := hg
    obtain ⟨h', hh', rfl⟩ := hh
    have hn : ‖Z.Qb h'‖ = 1 := by
      have h2 : ‖Z.Qb h'‖₊ = 1 := hw
      have h3 := congrArg (fun r : ℝ≥0 => (r : ℝ)) h2
      simpa using h3
    refine ⟨g', h', hg', hh', hn, fun x hx => ?_⟩
    have hx' : x = ⟨γ, GaussStableDynamics.mem_adjoinTuple_of_mem_thirdChart Z (memF γ hγ)⟩ := Subtype.ext hx
    subst hx'
    have h0 : Z.Qb h' ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn
    apply Z.Qb.toRingHom.injective
    show Z.Qb (_ * h') = Z.Qb g'
    rw [map_mul, he]
    exact div_mul_cancel₀ (Z.Qb g') h0
  choose! gf hf hgm hhm hn hrel using key
  refine ⟨G.image hf, fun ϑ hϑ f hfA => ?_⟩
  set B := Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) with hB
  have eB : B = (Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)).map ϑ := (AlgHom.map_adjoin _ _).symm
  have memB : ∀ y ∈ Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀), ϑ y ∈ B := fun y hy => by
    rw [eB]; exact ⟨y, hy, rfl⟩
  have hgen : ∀ x : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (x : Ω) ∈ G → ϑ x ∈ centerSubalgebra (normValuation Ω) B := by
    intro x hx
    have e := hrel _ hx x rfl
    have hn1 : ‖ϑ (hf (x : Ω))‖ = 1 := (hϑ _ (Finset.mem_image_of_mem _ hx)).trans (hn _ hx)
    have h0 : ϑ (hf (x : Ω)) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn1; exact zero_ne_one hn1
    refine ⟨ϑ (gf (x : Ω)), memB _ (hgm _ hx), ϑ (hf (x : Ω)), memB _ (hhm _ hx), ?_, ?_⟩
    · have : ‖ϑ (hf (x : Ω))‖₊ = 1 := NNReal.eq (by simpa using hn1)
      exact this
    · rw [eq_div_iff h0, ← map_mul, e]
  let T : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) := {x | (x : Ω) ∈ (κg : Set Ω) ∪ (G : Set Ω)}
  have hT : (Algebra.adjoin k T).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val = Z.A₁ := by
    rw [AlgHom.map_adjoin, ← hG]
    congr 1
    ext γ
    refine ⟨?_, fun hγ => ⟨⟨γ, GaussStableDynamics.mem_adjoinTuple_of_mem_thirdChart Z (memF γ hγ)⟩, hγ, rfl⟩⟩
    rintro ⟨x, hx, rfl⟩; exact hx
  have hfT : f ∈ Algebra.adjoin k T := by
    rw [← hT] at hfA
    obtain ⟨y, hy, hye⟩ := hfA
    have : y = f := Subtype.ext hye
    exact this ▸ hy
  have hle : (Algebra.adjoin k T).map ϑ ≤ centerSubalgebra (normValuation Ω) B := by
    rw [AlgHom.map_adjoin]
    exact Algebra.adjoin_le (by
      rintro _ ⟨x, hx | hx, rfl⟩
      · exact le_centerSubalgebra B (memB x (Algebra.subset_adjoin (Or.inl hx)))
      · exact hgen x hx)
  exact hle ⟨f, hfT, rfl⟩

theorem div_mem_center_of_norm_eq_one {B : Subalgebra k Ω} {x y : Ω} (hx : x ∈ centerSubalgebra (normValuation Ω) B) (hy : y ∈ centerSubalgebra (normValuation Ω) B)
    (h1 : ‖y‖ = 1) : x / y ∈ centerSubalgebra (normValuation Ω) B := by
  obtain ⟨g₁, hg₁, h₁, hh₁, hw₁, rfl⟩ := hx
  obtain ⟨g₂, hg₂, h₂, hh₂, hw₂, rfl⟩ := hy
  have n1 : ‖h₁‖ = 1 := by
    have h3 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (show ‖h₁‖₊ = 1 from hw₁); simpa using h3
  have n2 : ‖h₂‖ = 1 := by
    have h3 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (show ‖h₂‖₊ = 1 from hw₂); simpa using h3
  have ng : ‖g₂‖ = 1 := by rw [norm_div, n2, div_one] at h1; exact h1
  refine ⟨g₁ * h₂, mul_mem hg₁ hh₂, h₁ * g₂, mul_mem hh₁ hg₂, ?_, div_div_div_eq _ _ _ _⟩
  show ‖h₁ * g₂‖₊ = 1
  exact NNReal.eq (by simp [n1, ng])

end CenterMembership

open Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints.CenterMembership in
theorem henselianFunctionsMapIntoSubalgebra : HenselianFunctionsMapIntoSubalgebra (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hB, hC, -, -, -, -, -, -, hH₀⟩ := hc
  have := hC
  obtain ⟨H, hH⟩ := exists_finset_map_mem_center Z H₀ hH₀
  refine ⟨H, fun c ϑ C' S hG hn f hf => ?_⟩
  obtain ⟨hT, ⟨hCR, hOK⟩, -, -, -, -, -, hS⟩ := hG
  have hgen := hH ϑ hn
  have h1 : (f : Ω) ∈ centerLocalization (normValuation Ω) Z.A₁ := by rw [← Z.hA₁.2]; exact hf
  obtain ⟨g, hg, h, hh, hw, he⟩ := h1
  have hC1 : ∀ y ∈ Z.A₁, y ∈ X.C₁.R := fun y hy => by
    have : y ∈ centerLocalization (normValuation Ω) Z.A₁ := le_centerSubalgebra Z.A₁ hy
    rw [← Z.hA₁.2] at this; exact this
  let g' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨g, GaussStableDynamics.mem_adjoinTuple_of_mem_thirdChart Z (GaussStableDynamics.centerRing_secondChart_le_thirdChart X (GaussStableDynamics.centerRing_firstChart_le_secondChart X (hC1 g hg)))⟩
  let h' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨h, GaussStableDynamics.mem_adjoinTuple_of_mem_thirdChart Z (GaussStableDynamics.centerRing_secondChart_le_thirdChart X (GaussStableDynamics.centerRing_firstChart_le_secondChart X (hC1 h hh)))⟩
  have nh : ‖h‖ = 1 := by
    have h3 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (show ‖h‖₊ = 1 from hw); simpa using h3
  have h0 : h ≠ 0 := fun h0 => by rw [h0, norm_zero] at nh; exact zero_ne_one nh
  have nth : ‖ϑ h'‖ = 1 := norm_map_eq_one_of_norm_eq_one Z hj hB hT h' (hC1 h hh) nh
  have hrel : f * h' = g' := Subtype.ext (by
    show (f : Ω) * h = g
    rw [he, div_mul_cancel₀ _ h0])
  have h0' : h' ≠ 0 := fun e => h0 (congrArg Subtype.val e)
  have ef : ϑ f = ϑ g' / ϑ h' := by
    have h0'' : ϑ h' ≠ 0 := fun e => by rw [e, norm_zero] at nth; exact zero_ne_one nth
    rw [eq_div_iff h0'', ← map_mul, hrel]
  have hm : ϑ f ∈ centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) := by
    rw [ef]; exact div_mem_center_of_norm_eq_one (hgen g' hg) (hgen h' hh) nth
  have hR : ϑ f ∈ C'.R := by
    have : ϑ f ∈ (C'.R : Set Ω) := by rw [hCR]; exact hm
    exact this
  rw [← SetLike.mem_coe, hS]
  exact LocalHenselization.mem_localHenselization (mem_centerRing_of_isCenterOfFiniteType hOK.2.2) hR

end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
