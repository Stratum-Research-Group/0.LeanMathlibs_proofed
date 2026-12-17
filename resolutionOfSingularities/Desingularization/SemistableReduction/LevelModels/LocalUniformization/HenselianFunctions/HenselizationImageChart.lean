import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SpecializationTimesUnit
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.LocalHenselizationPoints
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
namespace MemHenselizationPushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem memHenselizationImageChart_of_inverseAfterExtensionEq (hInverseAfterExtension : InverseAfterExtensionEq (X := X)) : MemHenselizationPushedChart (X := X) (Y := Y) := by
  classical
  intro Z j₀ hj hZ hV hGa A₂ C₂' A₂' hA₂ hC₂ hP hIF hIF0 hH1 hH2 H₀ hG
  obtain ⟨hB, hc, hΩ, hk, hvars⟩ := hZ
  let x3L : Fin X.C₃.r → adjoinParams (adjoinParams K ![Y.u]) Z.b := fun i => ⟨X.C₃.x i, le_adjoinParams Z (mem_of_mem_ring X.C₃ (X.C₃.x_mem i).1)⟩
  let y3L : Fin X.C₃.c → adjoinParams (adjoinParams K ![Y.u]) Z.b := fun j => ⟨X.C₃.y j, le_adjoinParams Z (mem_of_mem_ring X.C₃ (X.C₃.y_mem j).1)⟩
  let x03L : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨X.C₃.x0, le_adjoinParams Z (mem_of_mem_ring X.C₃ X.C₃.x0_mem.1)⟩
  let cxL : Fin C₂'.r → adjoinParams (adjoinParams K ![Y.u]) Z.b := fun i => ⟨C₂'.x i, mem_of_mem_ring C₂' (C₂'.x_mem i).1⟩
  let cx0L : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨C₂'.x0, mem_of_mem_ring C₂' C₂'.x0_mem.1⟩
  let x2L : Fin X.C₂.r → adjoinParams (adjoinParams K ![Y.u]) Z.b := fun j => toAdjoinField Z ⟨X.C₂.x j, secondChart_boundaryCoord_mem j⟩
  have hνL : ((X.ν₃ : K) : Ω) / Y.u ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := div_mem (le_adjoinParams Z (X.ν₃ : K).2) (variables_mem_adjoinParams Z 0)
  let fν : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨_, hνL⟩
  obtain ⟨H1, k1⟩ := exists_finset_map_mem_ring_of_thirdChart hB hc hΩ hk hj hG
  obtain ⟨H2, k2⟩ := exists_finset_isGroundMaximalIdealMultiple_map hG x3L
    (fun i => (Z.above (x3L i) (X.C₃.x_mem i).1).2.1 (norm_lt_one_of_normValuation_lt_one (X.C₃.x_mem i).2))
  obtain ⟨H3, k3⟩ := exists_finset_isGroundMaximalIdealMultiple_map hG y3L
    (fun j => (Z.above (y3L j) (X.C₃.y_mem j).1).2.1 (norm_lt_one_of_normValuation_lt_one (X.C₃.y_mem j).2))
  obtain ⟨H4, k4⟩ := exists_finset_isGroundMaximalIdealMultiple_map hG (varInAdjoin Z) (fun l => by rw [extensionEmbedding_varInAdjoin]; exact hvars l)
  obtain ⟨H5, k5⟩ := exists_finset_isGroundMaximalIdealMultiple_map hG cxL (fun i => hIF i (cxL i) rfl)
  obtain ⟨H6, k6⟩ := exists_finset_isMonomial_map hG x2L
    (fun j => (Z.above (x2L j) ((X.h₃ true).le.1.1 (X.C₂.x_mem j).1)).2.2 ((X.h₃ true).le.2 j))
  obtain ⟨H7, k7⟩ := exists_finset_isMonomial_map hG (varInAdjoin Z) (isMonomial_extensionEmbedding_varInAdjoin Z)
  obtain ⟨H8, k8⟩ := exists_finset_map_mem_ring_and_norm_eq_of_family hG (fun _ : Unit => fν) (fun _ => isGroundMaximalIdealMultiple_mem_ring _ (Z.nu fν rfl))
  obtain ⟨H9, k9⟩ := exists_finset_isGroundMaximalIdealMultiple_map hG (fun _ : Unit => x03L)
    (fun _ => (Z.above x03L X.C₃.x0_mem.1).2.1 (norm_lt_one_of_normValuation_lt_one X.C₃.x0_mem.2))
  obtain ⟨H10, k10⟩ := exists_finset_isGroundMaximalIdealMultiple_map hG (fun _ : Unit => cx0L) (fun _ => hIF0 cx0L rfl)
  refine ⟨H1 ∪ H2 ∪ H3 ∪ H4 ∪ H5 ∪ H6 ∪ H7 ∪ H8 ∪ H9 ∪ H10, fun c ϑ hϑ hK C' hR hX => ?_⟩
  have sub : ∀ H' : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b), H' ⊆ H1 ∪ H2 ∪ H3 ∪ H4 ∪ H5 ∪ H6 ∪ H7 ∪ H8 ∪ H9 ∪ H10 → PreservesNormsOn Z H' ϑ :=
    fun H' hs h hh => hK h (hs hh)
  have K1 := sub H1 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K2 := sub H2 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K3 := sub H3 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K4 := sub H4 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K5 := sub H5 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K6 := sub H6 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K7 := sub H7 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K8 := sub H8 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K9 := sub H9 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  have K10 := sub H10 (fun x hx => by simp only [Finset.mem_union, hx, or_true, true_or])
  obtain ⟨S, hS, hRS, hS1, hSinv⟩ := exists_subalgebra_eq_localHenselization hB hc hΩ hk C'
  have hChartImageMem := k1 c ϑ hϑ K1 C' hR
  have h2 := k2 ϑ K2 C' hR hX
  have h3 := k3 ϑ K3 C' hR hX
  have h4 := k4 ϑ K4 C' hR hX
  have h5 := k5 ϑ K5 C' hR hX
  have h6 := k6 ϑ K6 C' hR hX
  have h7 := k7 ϑ K7 C' hR hX
  have h9 : IsFullIn C'.R (ϑ x03L) := k9 ϑ K9 C' hR hX ()
  have h10 : C'.IsGroundMaximalIdealMultiple (ϑ cx0L) := k10 ϑ K10 C' hR hX ()
  have hνC : ϑ fν ∈ C'.R := (k8 ϑ K8 C' hR ()).1
  have hϑv : ∀ l, ϑ (varInAdjoin Z l) = allVars Z l := fun l => hϑ.2.2.2 l (varInAdjoin Z l) rfl
  have hmono : ∀ l, C'.IsMonomial (allVars Z l) := fun l => by
    obtain ⟨γ, ε, e, hγ, hε, hε1, hϑx⟩ := h7 l
    refine ⟨γ, hγ, ε, hε, ?_, e, by rw [← hϑv l]; exact hϑx⟩
    rw [Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.normValuation_apply]; exact NNReal.eq (by simpa using hε1)
  have hbu : ‖allVars Z j₀.succ‖ = ‖allVars Z 0‖ := by
    have h1 : ‖Z.b j₀‖₊ = Y.ru := (Z.gauss.1 j₀).trans hj
    simp only [allVars, Fin.cons_succ, Fin.cons_zero]
    have h0 := Y.gauss.1 (Fin.castAdd (X.e + X.e) 0)
    simp only [Fin.append_left] at h0
    have h0' : ‖Y.u‖₊ = Y.ru := h0
    rw [← coe_nnnorm, ← coe_nnnorm Y.u, h1, h0']
  have hom : Z.b j₀ / Y.u ∈ C'.R := by
    have := (Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.div_mem_ring_and_valuation_eq_one_of_isMonomial C' (hmono j₀.succ) (hmono 0) (by
      rw [Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.normValuation_apply, Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.normValuation_apply]; exact NNReal.eq (by simpa using hbu))).1
    simpa [allVars] using this
  have hcA : ∀ i, evalConstantsAtRatio Z j₀ c i ∈ C'.R := fun i => by
    show Polynomial.aeval (Z.b j₀ / Y.u) (c i) ∈ C'.R
    exact Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.aeval_mem_of_norm_coeff_le_one C'.R hom (c i) (hϑ.1 i)
  have hNu : ∀ i, ϑ (toAdjoinField Z (X.ν₃ : K)) * paramDivUOfVec Y (evalConstantsAtRatio Z j₀ c) i ∈ C'.R := by
    intro i
    have e1 : toAdjoinField Z (X.ν₃ : K) = fν * varInAdjoin Z 0 := Subtype.ext (by
      show ((X.ν₃ : K) : Ω) = ((X.ν₃ : K) : Ω) / Y.u * allVars Z 0
      simp only [allVars, Fin.cons_zero]; rw [div_mul_cancel₀ _ (distinguishedVar_ne_zero Y)])
    rw [e1, map_mul, hϑv 0]
    have e3 : ϑ fν * allVars Z 0 * paramDivUOfVec Y (evalConstantsAtRatio Z j₀ c) i = evalConstantsAtRatio Z j₀ c i * ϑ fν := by
      simp only [paramDivUOfVec, allVars, Fin.cons_zero]; field_simp [distinguishedVar_ne_zero Y]
    rw [e3]; exact mul_mem (hcA i) hνC
  have hM : ∀ b : chartSubring X.C₃, ‖((b : K) : Ω)‖ < 1 → C'.IsGroundMaximalIdealMultiple (ϑ (toAdjoinField Z (b : K))) := by
    intro b hb
    obtain ⟨ϖ, a₀, a', a₁, b₁, hϖ, ha₀, ha', ha, hb', heq⟩ := X.C₃.max_eq _ b.2 (by rw [normValuation_apply]; exact_mod_cast hb)
    let a0L : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨a₀, le_adjoinParams Z (mem_of_mem_ring X.C₃ ha₀)⟩
    let a'L : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨a', le_adjoinParams Z (mem_of_mem_ring X.C₃ ha')⟩
    let aL : Fin X.C₃.r → adjoinParams (adjoinParams K ![Y.u]) Z.b := fun i => ⟨a₁ i, le_adjoinParams Z (mem_of_mem_ring X.C₃ (ha i))⟩
    let bL : Fin X.C₃.c → adjoinParams (adjoinParams K ![Y.u]) Z.b := fun j => ⟨b₁ j, le_adjoinParams Z (mem_of_mem_ring X.C₃ (hb' j))⟩
    have eL : toAdjoinField Z (b : K) = algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) ϖ * a0L + a'L * x03L + ∑ i, aL i * x3L i +
        ∑ j, bL j * y3L j := by
      apply Subtype.ext
      show ((b : K) : Ω) = (adjoinParams (adjoinParams K ![Y.u]) Z.b).val (algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) ϖ * a0L + a'L * x03L +
        ∑ i, aL i * x3L i + ∑ j, bL j * y3L j)
      rw [map_add, map_add, map_add, map_sum, map_sum]; simp only [map_mul, AlgHom.commutes]; exact heq
    show IsFullIn C'.R (ϑ (toAdjoinField Z (b : K)))
    rw [eL, map_add, map_add, map_add, map_sum, map_sum]
    refine ((IsFullIn.add ?_ ?_).add (IsFullIn.sum _ _ fun i _ => ?_)).add (IsFullIn.sum _ _ fun j _ => ?_)
    · exact ⟨ϖ, hϖ, ϑ a0L, hChartImageMem ⟨⟨a₀, mem_of_mem_ring X.C₃ ha₀⟩, ha₀⟩ a0L rfl, by rw [map_mul, AlgHom.commutes]⟩
    · rw [map_mul]
      exact IsFullIn.mul_left (hChartImageMem ⟨⟨a', mem_of_mem_ring X.C₃ ha'⟩, ha'⟩ a'L rfl) h9
    · rw [map_mul]
      exact IsFullIn.mul_left (hChartImageMem ⟨⟨a₁ i, mem_of_mem_ring X.C₃ (ha i)⟩, ha i⟩ (aL i) rfl) (h2 i)
    · rw [map_mul]
      exact IsFullIn.mul_left (hChartImageMem ⟨⟨b₁ j, mem_of_mem_ring X.C₃ (hb' j)⟩, hb' j⟩ (bL j) rfl) (h3 j)
  obtain ⟨T1, T2, T3⟩ := secondChart_localHenselization_of_isSpecialization hB hc hΩ hk hInverseAfterExtension hV hGa hj hϑ hChartImageMem hNu
  have T3' := T3 hM
  have toS : ∀ x, x ∈ localHenselization (normValuation Ω) C'.R → x ∈ S := fun x hx => by rw [← SetLike.mem_coe, hS]; exact hx
  have hR2S : ∀ x ∈ X.C₂.R, x ∈ S := fun x hx => toS _ (T1 ⟨⟨x, mem_of_mem_ring X.C₂ hx⟩, hx⟩)
  have hA2R : ∀ x ∈ A₂, x ∈ X.C₂.R := fun x hx => by
    rw [← SetLike.mem_coe, hC₂]; exact ⟨x, hx, 1, one_mem _, map_one _, (div_one x).symm⟩
  have hA2K : ∀ x ∈ A₂, x ∈ K := fun x hx => mem_of_mem_ring X.C₂ (hA2R x hx)
  have hA2m : ∀ x ∈ A₂, ‖x‖ < 1 → IsFullIn S x := by
    intro x hx hx1
    have hxR := hA2R x hx
    obtain ⟨ϖ, h1, g, hg, e0⟩ := T3' ⟨⟨x, mem_of_mem_ring X.C₂ hxR⟩, hxR⟩
    have t : IsFullIn S (x - ϑ (toAdjoinField Z ⟨x, mem_of_mem_ring X.C₂ hxR⟩)) := ⟨ϖ, h1, g, toS _ hg, e0⟩
    have m := IsFullIn.of_isGroundMaximalIdealMultiple hRS (hM ⟨⟨x, mem_of_mem_ring X.C₂ hxR⟩, (X.h₃ true).le.1.1 hxR⟩ hx1)
    have e : x = (x - ϑ (toAdjoinField Z ⟨x, mem_of_mem_ring X.C₂ hxR⟩)) + ϑ (toAdjoinField Z ⟨x, mem_of_mem_ring X.C₂ hxR⟩) := by ring
    rw [e]; exact t.add m
  have hvar : ∀ l, IsFullIn S (allVars Z l) := by
    intro l
    have h := h4 l; rw [hϑv l] at h
    exact IsFullIn.of_isGroundMaximalIdealMultiple hRS h
  have hx2MU : ∀ j, IsUnitTimesMonomial C' S (X.C₂.x j) := by
    intro j
    obtain ⟨y, hy, hy1, hxy⟩ := T2 ⟨⟨X.C₂.x j, secondChart_boundaryCoord_mem j⟩, (X.C₂.x_mem j).1⟩ (isMonomial_boundaryCoord X.C₂ j)
    obtain ⟨γ, ε, e, hγ, hε, hε1, hϑx⟩ := h6 j
    refine ⟨γ, hγ, ε * y, mul_mem (hRS hε) (toS _ hy), by rw [norm_mul, hε1, hy1, one_mul], e, ?_⟩
    have : ϑ (toAdjoinField Z ⟨X.C₂.x j, secondChart_boundaryCoord_mem j⟩) = algebraMap k Ω γ * ε * ∏ l, C'.x l ^ e l := hϑx
    have hxy' : X.C₂.x j = ϑ (toAdjoinField Z ⟨X.C₂.x j, secondChart_boundaryCoord_mem j⟩) * y := hxy
    show X.C₂.x j = _
    rw [hxy', this]; ring
  have hvMU : ∀ l, IsUnitTimesMonomial C' S (allVars Z l) := by
    intro l
    obtain ⟨γ, ε, e, hγ, hε, hε1, hϑx⟩ := h7 l
    exact ⟨γ, hγ, ε, hRS hε, hε1, e, by rw [← hϑv l]; exact hϑx⟩
  have gCx : ∀ i, IsSpecializationTimesUnit ϑ S (cxL i) := by
    intro i
    obtain ⟨γ, e, α, β, hγ, heR, he1, hx⟩ := hH1 i
    have heK : e ∈ K := mem_of_mem_ring X.C₂ heR
    have gE : IsSpecializationTimesUnit ϑ S (toAdjoinField Z ⟨e, heK⟩) := by
      have eth := specialization_apply_eq_fourthExtension hB hc hΩ hk hj hϑ ⟨⟨e, heK⟩, (X.h₃ true).le.1.1 heR⟩ (toAdjoinField Z ⟨e, heK⟩) rfl
      have hcl := (norm_fourthExtension_evalConstantsAtRatio_sub_lt_one (Y := Y) hc hΩ hj c hϑ.1 ⟨⟨e, heK⟩, (X.h₃ true).le.1.1 heR⟩).1
      rw [← eth] at hcl
      have hn : ‖ϑ (toAdjoinField Z ⟨e, heK⟩)‖ = 1 := norm_eq_one_of_norm_sub_lt_one he1 hcl
      have hmem : ϑ (toAdjoinField Z ⟨e, heK⟩) ∈ C'.R := hChartImageMem ⟨⟨e, heK⟩, (X.h₃ true).le.1.1 heR⟩ _ rfl
      have hne : ϑ (toAdjoinField Z ⟨e, heK⟩) ≠ 0 := by intro h0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
      refine ⟨e * (ϑ (toAdjoinField Z ⟨e, heK⟩))⁻¹, mul_mem (hR2S e heR) (hSinv _ (hRS hmem) hn), ?_, ?_⟩
      · rw [norm_mul, norm_inv, hn, he1]; simp
      · show e = _; field_simp
    have gX : ∀ j, IsSpecializationTimesUnit ϑ S (x2L j) := by
      intro j
      obtain ⟨y, hy, hy1, hxy⟩ := T2 ⟨⟨X.C₂.x j, secondChart_boundaryCoord_mem j⟩, (X.C₂.x_mem j).1⟩ (isMonomial_boundaryCoord X.C₂ j)
      exact ⟨y, toS _ hy, hy1, hxy⟩
    have gV : ∀ l, IsSpecializationTimesUnit ϑ S (varInAdjoin Z l) := fun l => ⟨1, one_mem _, norm_one, by rw [mul_one, hϑv l]; rfl⟩
    have eL : cxL i = algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) γ * toAdjoinField Z ⟨e, heK⟩ * (∏ j, x2L j ^ α j) *
        ∏ l, varInAdjoin Z l ^ β l := by
      apply Subtype.ext
      show C₂'.x i = (adjoinParams (adjoinParams K ![Y.u]) Z.b).val (algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) γ * toAdjoinField Z ⟨e, heK⟩ *
        (∏ j, x2L j ^ α j) * ∏ l, varInAdjoin Z l ^ β l)
      rw [map_mul, map_mul, map_mul, map_prod, map_prod, AlgHom.commutes]; simp only [map_zpow₀]; exact hx
    rw [eL]
    exact IsSpecializationTimesUnit.mul ϑ S (IsSpecializationTimesUnit.mul ϑ S (IsSpecializationTimesUnit.mul ϑ S (IsSpecializationTimesUnit.algebraMap ϑ S γ) gE) (IsSpecializationTimesUnit.prod ϑ S _ _ fun j _ => IsSpecializationTimesUnit.zpow ϑ S hSinv (gX j) (α j)))
      (IsSpecializationTimesUnit.prod ϑ S _ _ fun l _ => IsSpecializationTimesUnit.zpow ϑ S hSinv (gV l) (β l))
  have hC2x : ∀ i, IsFullIn S (C₂'.x i) := by
    intro i
    obtain ⟨W, hW, -, hcx⟩ := gCx i
    have hcx' : C₂'.x i = ϑ (cxL i) * W := hcx
    rw [hcx']; exact (IsFullIn.of_isGroundMaximalIdealMultiple hRS (h5 i)).mul_right hW
  have hC2x0 : IsFullIn S C₂'.x0 := by
    have hne : ∏ i, C₂'.x i ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => C₂'.valIndep.1 i)
    have eL0 : cx0L = algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) C₂'.π * (∏ i, cxL i) ^ (-1 : ℤ) := by
      apply Subtype.ext
      show C₂'.x0 = (adjoinParams (adjoinParams K ![Y.u]) Z.b).val (algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) C₂'.π * (∏ i, cxL i) ^ (-1 : ℤ))
      rw [map_mul, map_zpow₀, map_prod, AlgHom.commutes]
      show C₂'.x0 = algebraMap k Ω C₂'.π * (∏ i, C₂'.x i) ^ (-1 : ℤ)
      rw [← C₂'.prod_eq, zpow_neg_one, mul_inv_cancel_right₀ hne]
    have g0 : IsSpecializationTimesUnit ϑ S cx0L := by
      rw [eL0]
      exact IsSpecializationTimesUnit.mul ϑ S (IsSpecializationTimesUnit.algebraMap ϑ S _) (IsSpecializationTimesUnit.zpow ϑ S hSinv (IsSpecializationTimesUnit.prod ϑ S _ _ fun i _ => gCx i) (-1))
    obtain ⟨W, hW, -, hcx⟩ := g0
    have hcx' : C₂'.x0 = ϑ cx0L * W := hcx
    rw [hcx']; exact (IsFullIn.of_isGroundMaximalIdealMultiple hRS h10).mul_right hW
  obtain ⟨c1, c2, c3⟩ := localHenselization_conditions_of_isProductChart hS hS1 hSinv (fun x hx => hR2S x (hA2R x hx)) hA2m hA2K hvar hx2MU hvMU
    (fun e he _ => hR2S e he) hC2x0 hC2x hP hH1 hH2
  have fullL : ∀ x, IsFullIn S x → ∃ ϖ : k, normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ ∃ g ∈ localHenselization (normValuation Ω) C'.R,
      x = algebraMap k Ω ϖ * g := fun x ⟨ϖ, h1, g, hg, e⟩ => ⟨ϖ, h1, g, by rw [← hS]; exact hg, e⟩
  exact ⟨c1, fullL _ (c2 _ C₂'.x0_mem.1 (norm_lt_one_of_normValuation_lt_one C₂'.x0_mem.2)),
    fun i => fullL _ (c2 _ (C₂'.x_mem i).1 (norm_lt_one_of_normValuation_lt_one (C₂'.x_mem i).2)),
    fun j => fullL _ (c2 _ (C₂'.y_mem j).1 (norm_lt_one_of_normValuation_lt_one (C₂'.y_mem j).2)), c3⟩

end MemHenselizationPushedChart
end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
