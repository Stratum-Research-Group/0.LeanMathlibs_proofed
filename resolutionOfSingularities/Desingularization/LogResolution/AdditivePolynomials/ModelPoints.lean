import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.JoinCoordinates
import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.UniformizationStates.OrthoPBasis
import Desingularization.LogResolution.AdditivePolynomials.SeparatingPBasis
import Desingularization.LogResolution.AdditivePolynomials.IsometriesPermuteFibers
import Desingularization.LogResolution.AdditivePolynomials.TangentModelTriangularAutomorphism
import Desingularization.LogResolution.UniformizationStates.NormComparisonWindow
import Desingularization.LogResolution.AdditivePolynomials.ResidueFieldCardinality
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ThickFinitePBasis
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.JoinedCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

section
variable {k : Type u} [Field k] {p : ℕ}
  {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

structure ModelPointsCondition (S : TangentModelData p η t j) : Prop where
  uniq : ∀ b c : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → (∀ h : S.M, Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h) = Desingularization.NonarchimedeanAnalysis.evalTsum c (S.Φ h)) → b = c
  ex : ∀ Q : S.M →ₐ[k] P, Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : S.M => η h) Q → ∃ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b ∧ ∀ h, Q h = Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)
  near : ∀ a : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : S.M => η h) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h))

variable [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p]

theorem modelPointsCondition_of_existsVirtualCoordinatesPolydisc (hD0 : ExistsVirtualCoordinatesPolydisc k p) (hTS : ThickOfPowMem k p) {v : Valuation K ℝ≥0} (G : GroundField p K v)
    (hV : ∃ x : K, v x ≠ 0 ∧ v x ≠ 1) (hT : Desingularization.LogResolution.ThickLocalUniformization.IsThick p v) (hiso : ∀ g, ‖η g‖ = v g)
    (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hj : j ≤ n) (ht : IsSeparatingBasis k t) (S : TangentModelData p η t j) :
    ModelPointsCondition S := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨x, hx, -⟩ := Desingularization.LogResolution.AnalyticFrames.FrobeniusPBasis.exists_isPBasis_intermediateField_of_pow_mem (p := p) hj ht S.M S.a S.pow_mem
    (fun m => S.base_mem ⟨Fin.castLE hj m, m.2⟩)
  have hFK : HasFinitePBasis K := ⟨n, t, ht⟩
  set w : Valuation S.M ℝ≥0 := v.comap (algebraMap S.M K) with hw
  have hVM : IsPFiniteValued k w := by
    refine ⟨fun c hc => ?_, ⟨n, x, hx⟩, ?_⟩
    · rw [hw, Valuation.comap_apply, ← IsScalarTower.algebraMap_apply]
      apply NNReal.coe_injective
      rw [← hiso, η.commutes]; exact hP.triv c hc
    · obtain ⟨x0, h0, h1⟩ := hV
      refine ⟨⟨x0 ^ p ^ S.a, S.pow_mem x0⟩, ?_, ?_⟩
      · rw [hw, Valuation.comap_apply]
        show v (x0 ^ p ^ S.a) ≠ 0
        rw [map_pow]; exact pow_ne_zero _ h0
      · rw [hw, Valuation.comap_apply]
        show v (x0 ^ p ^ S.a) ≠ 1
        rw [map_pow]; intro h2; apply h1
        have hn : p ^ S.a ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
        have h3 : ((v x0 : ℝ)) ^ p ^ S.a = 1 := by exact_mod_cast h2
        have h4 := (pow_eq_one_iff_of_nonneg (v x0).2 hn).1 h3
        exact NNReal.coe_eq_one.1 h4
  have hTk : HasBoundedDerivations k v := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExpCharPBasis.thick_of_finitePBasis k K p v hFK hT
  have hTM : HasBoundedDerivations k w := hTS K v hFK hTk S.M S.a S.pow_mem
  have hisoM : ∀ g : S.M, ‖(η.comp S.M.val) g‖ = w g := fun g => hiso g
  obtain ⟨-, hall⟩ := hD0 S.M w hVM hTM n x hx P hP (η.comp S.M.val) hisoM
  obtain ⟨hQ, hrc⟩ := hall S.Φ S.vc
  refine ⟨fun b c hb hc heq => ?_, fun Q hN => ?_, fun a ha => ?_⟩
  · obtain ⟨Q, -, hQb, hN, -⟩ := hrc b hb
    exact (hQ Q hN).unique ⟨hb, hQb⟩ ⟨hc, fun h => (hQb h).trans (heq h)⟩
  · obtain ⟨b, ⟨hb, hQb⟩, -⟩ := hQ Q hN
    exact ⟨b, hb, hQb⟩
  · obtain ⟨Q, -, hQa, hN, -⟩ := hrc a ha
    have : (fun h : S.M => Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) = ⇑Q := funext fun h => (hQa h).symm
    rw [this]; exact hN

end

section
variable {k : Type u} [Field k] {p : ℕ}
  {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

noncomputable def mapAlgHom (g : P ≃ₐ[k] P) (σ : Type) : MvPowerSeries σ P →ₐ[k] MvPowerSeries σ P :=
  { MvPowerSeries.map (g : P →+* P) with
    commutes' := fun c => by simp [MvPowerSeries.algebraMap_apply] }

lemma mapAlgHom_apply (g : P ≃ₐ[k] P) {σ : Type} (f : MvPowerSeries σ P) :
    mapAlgHom g σ f = map (g : P →+* P) f := rfl

noncomputable def mapIsometry (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) (S : TangentModelData p η t j) :
    TangentModelData p ((g : P →ₐ[k] P).comp η) t j where
  M := S.M
  a := S.a
  pow_mem := S.pow_mem
  base_mem := S.base_mem
  Φ := (mapAlgHom g (Fin n)).comp S.Φ
  vc :=
    { const := fun h => by
        show constantCoeff (map (g : P →+* P) (S.Φ h)) = g (η h)
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
          S.vc.const h]; rfl
      contr := fun h I => by
        show ‖coeff I (map (g : P →+* P) (S.Φ h))‖ ≤ ‖g (η h)‖
        rw [coeff_map]
        show ‖g (coeff I (S.Φ h))‖ ≤ ‖g (η h)‖
        rw [hg, hg]; exact S.vc.contr h I
      gen := fun N m c hc => by
        obtain ⟨r, h, a, ha, hco⟩ := S.vc.gen N m c hc
        refine ⟨r, h, fun s => g (a s), fun s => ?_, fun I hI => ?_⟩
        · show ‖g (a s)‖ * ‖g (η (h s))‖ ≤ c
          rw [hg, hg]; exact ha s
        · have e1 := hco I hI
          show coeff I (∑ s, g (a s) • map (g : P →+* P) (S.Φ (h s))) = coeff I (X m)
          have e2 : coeff I (∑ s, g (a s) • map (g : P →+* P) (S.Φ (h s))) =
              g (coeff I (∑ s, a s • S.Φ (h s))) := by
            simp only [map_sum, coeff_smul, coeff_map, map_mul]; rfl
          rw [e2, e1, coeff_X]
          split_ifs <;> simp }
  base := fun m I hI => S.base m I (by
    intro h0; apply hI
    show coeff I (map (g : P →+* P) (S.Φ _)) = 0
    rw [coeff_map, h0, map_zero])

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

theorem exists_isPolydiscAutomorphism_map_seriesMap (hTC : TangentModelsDifferByTriangularAut k p) {v : Valuation K ℝ≥0} (G : GroundField p K v)
    (hV : ∃ x : K, v x ≠ 0 ∧ v x ≠ 1) (hT : Desingularization.LogResolution.ThickLocalUniformization.IsThick p v) (hiso : ∀ g, ‖η g‖ = v g)
    (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hj : j ≤ n) (ht : IsSeparatingBasis k t) (S : TangentModelData p η t j)
    (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) (a : Fin n → P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (hga : ∀ h : S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) :
    ∃ (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τu ∧
      (∀ m, constantCoeff (τ m) = 0) ∧ (∀ m, τ (Fin.castLE hj m) = baseToAll hj (τu m)) ∧
      ∀ h : S.M, map (g : P →+* P) (S.Φ h) = subst τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (S.Φ h)) := by
  obtain ⟨-, h2⟩ := hTC K P v G η hV hT hiso hsm n t j hj hP ht
  obtain ⟨Q, S1, hM, -, hQ, hΦ1⟩ := h2 S a ha
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hQg : Q = (g : P →ₐ[k] P).comp η := by
    apply AlgHom.ext; intro x
    have e1 : Q (x ^ p ^ S.a) = g (η (x ^ p ^ S.a)) := by
      have := hQ ⟨x ^ p ^ S.a, S.pow_mem x⟩
      rw [hga ⟨x ^ p ^ S.a, S.pow_mem x⟩]; exact this
    rw [map_pow, map_pow, map_pow, ← sub_eq_zero, ← sub_pow_char_pow] at e1
    rw [AlgHom.comp_apply]
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.1 e1)
  subst hQg
  have hiso' : ∀ x, ‖((g : P →ₐ[k] P).comp η) x‖ = v x := fun x => by
    rw [AlgHom.comp_apply]; exact (hg _).trans (hiso x)
  obtain ⟨h1, -⟩ := hTC K P v G ((g : P →ₐ[k] P).comp η) hV hT hiso'
    (Desingularization.LogResolution.AnalyticFrames.IsometryResidueCardinal.cardLtResidueField_range_comp_of_isometry η (g : P →ₐ[k] P) hg hsm) n t j hj hP ht
  obtain ⟨τ, τu, hτ, hτu, h0, htri, hfor⟩ := h1 S1 (mapIsometry g hg S) hM.symm
  refine ⟨τ, τu, hτ, hτu, h0, htri, fun h => ?_⟩
  have hmem : (h : K) ∈ S1.M := by rw [hM]; exact h.2
  have e2 := hfor ⟨h, hmem⟩ h rfl
  rw [hΦ1 h ⟨h, hmem⟩ rfl] at e2
  exact e2

variable [CompleteSpace P]

theorem map_evalTsum_of_map_eq_subst_comp {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) (h0 : ∀ m, constantCoeff (τ m) = 0)
    {a : Fin n → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F)
    (hform : map (g : P →+* P) F = subst τ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) F)) {b : Fin n → P} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) :
    g (Desingularization.NonarchimedeanAnalysis.evalTsum b F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => a m + Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (b i)) (τ m)) F := by
  have hgb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g (b i) := fun i => by rw [hg]; exact hb i
  rw [map_evalTsum g hg hb hF, hform, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0,
    evalTsum_comp hτ hgb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst ha hF), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha (inOpenUnitPolydisc_evalTsum_of_isPolydiscAutomorphism hτ hgb) hF]

end
end Desingularization.LogResolution.AnalyticFrames.JoinedCoordinates
