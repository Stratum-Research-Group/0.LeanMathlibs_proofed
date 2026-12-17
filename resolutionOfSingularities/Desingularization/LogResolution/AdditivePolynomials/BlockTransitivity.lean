import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.UniformizationStates.OrthoPBasis
import Desingularization.LogResolution.AdditivePolynomials.BlockJacobian
import Desingularization.LogResolution.AdditivePolynomials.IsometriesPermuteFibers
import Desingularization.LogResolution.AdditivePolynomials.TangentModelTriangularAutomorphism
import Desingularization.LogResolution.AdditivePolynomials.ExtensionByZero
import Desingularization.LogResolution.AdditivePolynomials.ResidueFieldCardinality
open MvPowerSeries
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

noncomputable def mapAlgHom (g : P ≃ₐ[k] P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P :=
  { MvPowerSeries.map (g : P →+* P) with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
      simp }

lemma mapAlgHom_apply (g : P ≃ₐ[k] P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : mapAlgHom g f = map (g : P →+* P) f := rfl

lemma smul_eq_C_mul (c : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : c • f = C c * f := by
  ext I
  simp [coeff_C_mul]

noncomputable def mapIsometry (S : TangentModelData p η t j) (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) :
    TangentModelData p ((g : P →ₐ[k] P).comp η) t j where
  M := S.M
  a := S.a
  pow_mem := S.pow_mem
  base_mem := S.base_mem
  Φ := (mapAlgHom g).comp S.Φ
  vc :=
    { const := fun h => by
        simp only [AlgHom.comp_apply, mapAlgHom_apply, MvPowerSeries.constantCoeff_map, S.vc.const h]
        rfl
      contr := fun h I => by
        simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
        rw [show ∀ x, ‖(g : P →+* P) x‖ = ‖x‖ from hg]
        exact (S.vc.contr h I).trans (le_of_eq (hg _).symm)
      gen := fun N m c hc => by
        obtain ⟨r, h, a, hb, hco⟩ := S.vc.gen N m c hc
        refine ⟨r, h, fun s => g (a s), fun s => ?_, fun I hI => ?_⟩
        · show ‖g (a s)‖ * ‖g (η ((h s : K)))‖ ≤ c
          rw [hg, hg]; exact hb s
        · have e : ∑ s, g (a s) • (mapAlgHom g).comp S.Φ (h s) = map (g : P →+* P) (∑ s, a s • S.Φ (h s)) := by
            rw [map_sum]; congr 1; funext s
            rw [AlgHom.comp_apply, mapAlgHom_apply, smul_eq_C_mul, smul_eq_C_mul, map_mul, MvPowerSeries.map_C]; rfl
          rw [e, coeff_map, hco I hI]
          classical
          rw [coeff_X]; split_ifs <;> simp }
  base := fun m I hI => S.base m I (by
    intro h0; apply hI
    simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map, h0, map_zero])

end

section
variable {k : Type u} [Field k] {p : ℕ}

lemma hasIntegralCoeffs_C_add {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {c : P} (hc : ‖c‖ ≤ 1)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c + f) := fun I => by
  classical
  rw [map_add, coeff_C]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hf I))
  split_ifs <;> simp [hc]

lemma jacobian_C_add {m : ℕ} {P : Type u} [NormedField P] (c : Fin m → P) (F : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun l => C (c l) + F l) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
  ext I
  show ((I b + 1 : ℕ) : P) * coeff _ (C (c a) + F a) = ((I b + 1 : ℕ) : P) * coeff _ (F a)
  rw [map_add, coeff_C, if_neg (by simp), zero_add]

theorem isometriesTransitiveOnBlocks_of_isometriesPermuteFibers [Desingularization.PerfectBaseField k] [hp : Fact p.Prime] [CharP k p] (hT : TangentModelsDifferByTriangularAut k p) (hP : IsometriesPermuteFibersOfSeparatingBasis k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (η : K →ₐ[k] P) (hvff : ∃ x : K, v x ≠ 0 ∧ v x ≠ 1)
    (hth : Desingularization.LogResolution.ThickLocalUniformization.IsThick p v) (hv : ∀ g, ‖η g‖ = v g) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) {n : ℕ} (t : Fin n → K) {j : ℕ} (hj : j ≤ n) (S : TangentModelData p η t j) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (ht : IsSeparatingBasis k t) : IsometriesTransitiveOnBlocks S hj := by
  intro g a hgiso ha hga
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hBig.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hgiso' : ∀ x, ‖(g : P →+* P) x‖ = ‖x‖ := hgiso
  have hv₁ : ∀ x, ‖((g : P →ₐ[k] P).comp η) x‖ = v x := fun x => by
    show ‖g (η x)‖ = v x
    rw [hgiso, hv]
  obtain ⟨-, hT2⟩ := hT K P v G η hvff hth hv hsm n t j hj hBig ht
  obtain ⟨Q, S'', hM'', hQn, hQ, hΦ''⟩ := hT2 S a ha
  have hQη : Q = (g : P →ₐ[k] P).comp η := by
    ext x
    apply iterateFrobenius_inj P p S.a
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow]
    have hx := S.pow_mem x
    rw [show x ^ p ^ S.a = ((⟨x ^ p ^ S.a, hx⟩ : S.M) : K) from rfl, hQ, ← hga]
    rfl
  subst hQη
  obtain ⟨hT1, -⟩ := hT K P v G ((g : P →ₐ[k] P).comp η) hvff hth hv₁
    (Desingularization.LogResolution.AnalyticFrames.IsometryResidueCardinal.cardLtResidueField_range_comp_of_isometry η (g : P →ₐ[k] P) hgiso hsm) n t j hj hBig ht
  let Sg := mapIsometry S g hgiso
  obtain ⟨τ, τu, hτ, hτu, hτ0, hτup, hsub⟩ := hT1 S'' Sg (by rw [hM'']; rfl)
  obtain ⟨ρ, hρ0, hρ1, hρa⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hτA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun m => ⟨(hτ.1 m).1, by rw [hτ0, norm_zero]; exact hρ0⟩
  have hrA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun l => C (a l) + X l) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hρ1.le hρa
  set σ' : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := fun l => C (a l) + τ l with hσ'
  have hσA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ' := fun m =>
    ⟨hasIntegralCoeffs_C_add (ha m).le (hτ.1 m).1, by simp [σ', hτ0, hρa m]⟩
  have hrel : ∀ h : S.M, map (g : P →+* P) (S.Φ h) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (S.Φ h) := by
    intro h
    have e1 := hsub ⟨h, by rw [hM'']; exact h.2⟩ h rfl
    have e2 := hΦ'' h ⟨h, by rw [hM'']; exact h.2⟩ rfl
    rw [e2] at e1
    change map (g : P →+* P) (S.Φ h) = _ at e1
    rw [e1, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτ0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hτA hrA hρ0 hρ1 (hasBoundedCoeffs_coordinateSeries S h)]
    congr 1
    funext l
    exact compose_C_add_X hτA hρ0 hρ1 (a l) l
  let τb : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => C (a (Fin.castLE hj m)) + τu m
  have hτu0 : ∀ m, constantCoeff (τu m) = 0 := fun m => by
    rw [← constantCoeff_baseToAll hj, ← hτup, hτ0]
  have hσb : ∀ m, σ' (Fin.castLE hj m) = baseToAll hj (τb m) := fun m => by
    simp only [σ', τb]
    rw [hτup, ← baseToAllHom_apply, ← baseToAllHom_apply, map_add, baseToAllHom_apply, baseToAllHom_apply, baseToAll_C]
  refine ⟨τb, ⟨fun m => ⟨hasIntegralCoeffs_C_add (ha _).le (hτu.1 m).1, by simp [τb, hτu0, ha]⟩,
    by rw [jacobian_C_add]; exact hτu.2⟩, fun m => by simp [τb, hτu0], fun m => ?_, fun a₀ ha₀ r c h => ?_⟩
  · apply baseToAll_injective hj
    rw [← compose_baseToAll hj hσb, ← coordinateSeries_base_eq_baseToAll S hj m, ← hrel, coordinateSeries_base_eq_baseToAll S hj m, map_baseToAll]
  · have hFiberPreserved := (hP K P v G η hvff hth hv hsm n t j hj S hBig ht).1 g a hgiso ha hga
    have hga0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => g (a₀ m) := fun m => by rw [hgiso]; exact ha₀ m
    obtain ⟨ρ2, hρ20, hρ21, hρ2a, hρ2b⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_norm_le_of_two_inOpenUnitPolydisc ha (inOpenUnitPolydisc_extendByZero (n := n) hga0)
    have hσA2 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ2 σ' := fun m => ⟨(hσA m).1, by simp [σ', hτ0]; exact hρ2a m⟩
    let b : Fin n → P := extendByZero (n := n) a₀
    let b' : Fin n → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero (n := n) fun i => g (a₀ i)) (σ' m)
    have hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b := inOpenUnitPolydisc_extendByZero ha₀
    have hb' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b' := fun m =>
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hσA2 hρ20 hρ21.le hρ2b m).trans_lt hρ21
    have hgb : (fun i => (g : P →+* P) (b i)) = extendByZero fun i => g (a₀ i) := map_extendByZero (g : P →+* P) a₀
    have hrelb : ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum b' (S.Φ h) := by
      intro h
      have e := evalTsum_map hgiso' hb (hasBoundedCoeffs_coordinateSeries S h)
      rw [hgb, hrel h, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hσA2 hρ20 hρ21 hρ2b (hasBoundedCoeffs_coordinateSeries S h)] at e
      exact e.symm
    have key := (hFiberPreserved.2 b b' b b' hb hb' hb hb' hrelb hrelb).2 r c h
    have e1 : (fun m => b' (Fin.castLE hj m)) = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a₀ i)) (τb m) := by
      funext m
      simp only [b']
      rw [hσb, evalTsum_baseToAll_extendByZero]
    have e2 : (fun m => b (Fin.castLE hj m)) = a₀ := by
      funext m
      exact extendByZero_castLE hj a₀ m
    rw [e1, e2] at key
    exact key

end

end Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity
