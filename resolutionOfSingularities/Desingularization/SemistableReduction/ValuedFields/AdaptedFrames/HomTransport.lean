import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AnalyticFrame
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TaylorBasis
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BlockJacobian
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PointHom
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TangentComparison
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BlockExtension
open MvPowerSeries
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

noncomputable def mapAlgebra (g : P ≃ₐ[k] P) : series n P →ₐ[k] series n P :=
  { MvPowerSeries.map (g : P →+* P) with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
      simp }

lemma mapAlgHom_apply (g : P ≃ₐ[k] P) (f : series n P) : mapAlgebra g f = map (g : P →+* P) f := rfl

lemma smul_powerSeries (c : P) (f : series n P) : c • f = C c * f := by
  ext I
  simp [coeff_C_mul]

noncomputable def transport (S : ChartPredatum p η t j) (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) :
    ChartPredatum p ((g : P →ₐ[k] P).comp η) t j where
  M := S.M
  a := S.a
  pow_mem := S.pow_mem
  base_mem := S.base_mem
  Φ := (mapAlgebra g).comp S.Φ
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
        · have e : ∑ s, g (a s) • (mapAlgebra g).comp S.Φ (h s) = map (g : P →+* P) (∑ s, a s • S.Φ (h s)) := by
            rw [map_sum]; congr 1; funext s
            rw [AlgHom.comp_apply, mapAlgHom_apply, smul_powerSeries, smul_powerSeries, map_mul, MvPowerSeries.map_C]; rfl
          rw [e, coeff_map, hco I hI]
          classical
          rw [coeff_X]; split_ifs <;> simp }
  base := fun m I hI => S.base m I (by
    intro h0; apply hI
    simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map, h0, map_zero])

end

section
variable {k : Type u} [Field k] {p : ℕ}

lemma isIntegral_C_add {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {c : P} (hc : ‖c‖ ≤ 1)
    {f : series m P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (C c + f) := fun I => by
  classical
  rw [map_add, coeff_C]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hf I))
  split_ifs <;> simp [hc]

lemma jacobian_C_add {m : ℕ} {P : Type u} [NormedField P] (c : Fin m → P) (F : Fin m → series m P) :
    jacobian (fun l => C (c l) + F l) = jacobian F := by
  unfold jacobian
  refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
  ext I; show ((I b + 1 : ℕ) : P) * coeff _ (C (c a) + F a) = ((I b + 1 : ℕ) : P) * coeff _ (F a)
  rw [map_add, coeff_C, if_neg (by simp), zero_add]

theorem exists_hom_of [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [hp : Fact p.Prime] [CharP k p] (hT : tangentComparison k p) (hP : pointHom k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (hvff : IsValuedFunctionFieldOverGround k v) (hth : IsBroad k v) (hv : ∀ g, ‖η g‖ = v g)
    {n : ℕ} (t : Fin n → K) {j : ℕ} (hj : j ≤ n) (S : ChartPredatum p η t j) (hBig : LargeAction k P)
    (ht : IsSeparatingBasis k t) : ballHom S hj := by
  intro g a hgiso ha hga
  have : CompleteSpace P := isComplete_of_sphericallyComplete hBig.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hgiso' : ∀ x, ‖(g : P →+* P) x‖ = ‖x‖ := hgiso
  have hv₁ : ∀ x, ‖((g : P →ₐ[k] P).comp η) x‖ = v x := fun x => by
    show ‖g (η x)‖ = v x; rw [hgiso, hv]
  obtain ⟨-, hT2⟩ := hT K P v η hvff hth hv n t j hj hBig ht
  obtain ⟨Q, S'', hM'', hQn, hQ, hΦ''⟩ := hT2 S a ha
  have hQη : Q = (g : P →ₐ[k] P).comp η := by
    ext x
    apply iterateFrobenius_inj P p S.a
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow]
    have hx := S.pow_mem x
    rw [show x ^ p ^ S.a = ((⟨x ^ p ^ S.a, hx⟩ : S.M) : K) from rfl, hQ, ← hga]; rfl
  subst hQη
  obtain ⟨hT1, -⟩ := hT K P v ((g : P →ₐ[k] P).comp η) hvff hth hv₁ n t j hj hBig ht
  let Sg := transport S g hgiso
  obtain ⟨τ, τu, hτ, hτu, hτ0, hτup, hsub⟩ := hT1 S'' Sg (by rw [hM'']; rfl)
  obtain ⟨ρ, hρ0, hρ1, hρa⟩ := SeriesComposition.exists_radius ha
  have hτA : SeriesComposition.IsAdmissible ρ τ := fun m => ⟨(hτ.1 m).1, by rw [hτ0, norm_zero]; exact hρ0⟩
  have hrA : SeriesComposition.IsAdmissible ρ (fun l => C (a l) + X l) := SeriesComposition.isAdmissible_recenter hρ1.le hρa
  set σ' : Fin n → series n P := fun l => C (a l) + τ l with hσ'
  have hσA : SeriesComposition.IsAdmissible ρ σ' := fun m =>
    ⟨isIntegral_C_add (ha m).le (hτ.1 m).1, by simp [σ', hτ0, hρa m]⟩
  have hrel : ∀ h : S.M, map (g : P →+* P) (S.Φ h) = comparison σ' (S.Φ h) := by
    intro h
    have e1 := hsub ⟨h, by rw [hM'']; exact h.2⟩ h rfl
    have e2 := hΦ'' h ⟨h, by rw [hM'']; exact h.2⟩ rfl
    rw [e2] at e1
    change map (g : P →+* P) (S.Φ h) = _ at e1
    rw [e1, ← SeriesComposition.comp_eq_subst hτ0, SeriesComposition.comp_comp hτA hrA hρ0 hρ1 (isBounded_phi S h)]
    congr 1; funext l
    exact comp_C_add_X hτA hρ0 hρ1 (a l) l
  let τb : Fin j → series j P := fun m => C (a (Fin.castLE hj m)) + τu m
  have hτu0 : ∀ m, constantCoeff (τu m) = 0 := fun m => by
    rw [← constantCoeff_shift hj, ← hτup, hτ0]
  have hσb : ∀ m, σ' (Fin.castLE hj m) = chartLift hj (τb m) := fun m => by
    simp only [σ', τb]
    rw [hτup, ← liftHom_apply, ← liftHom_apply, map_add, liftHom_apply, liftHom_apply, lift_C]
  refine ⟨τb, ⟨fun m => ⟨isIntegral_C_add (ha _).le (hτu.1 m).1, by simp [τb, hτu0, ha]⟩,
    by rw [jacobian_C_add]; exact hτu.2⟩, fun m => by simp [τb, hτu0], fun m => ?_, fun a₀ ha₀ r c h => ?_⟩
  · apply lift_injective hj
    rw [← comp_lift hj hσb, ← phi_apply_zero S hj m, ← hrel, phi_apply_zero S hj m, map_lift]
  · have hHomAt := (hP K P v η hvff hth hv n t j hj S hBig ht).1 g a hgiso ha hga
    have hga0 : IsInDomain fun m => g (a₀ m) := fun m => by rw [hgiso]; exact ha₀ m
    obtain ⟨ρ2, hρ20, hρ21, hρ2a, hρ2b⟩ := SeriesComposition.exists_radius_of_large ha (mem_domain_ext (n := n) hga0)
    have hσA2 : SeriesComposition.IsAdmissible ρ2 σ' := fun m => ⟨(hσA m).1, by simp [σ', hτ0]; exact hρ2a m⟩
    let b : Fin n → P := extension (n := n) a₀
    let b' : Fin n → P := fun m => evalAt (extension (n := n) fun i => g (a₀ i)) (σ' m)
    have hb : IsInDomain b := mem_domain_ext ha₀
    have hb' : IsInDomain b' := fun m =>
      (SeriesComposition.norm_evalAt_le hσA2 hρ20 hρ21.le hρ2b m).trans_lt hρ21
    have hgb : (fun i => (g : P →+* P) (b i)) = extension fun i => g (a₀ i) := map_ext (g : P →+* P) a₀
    have hrelb : ∀ h : S.M, g (evalAt b (S.Φ h)) = evalAt b' (S.Φ h) := by
      intro h
      have e := evalAt_map hgiso' hb (isBounded_phi S h)
      rw [hgb, hrel h, SeriesComposition.evalAt_comp hσA2 hρ20 hρ21 hρ2b (isBounded_phi S h)] at e
      exact e.symm
    have key := (hHomAt.2 b b' b b' hb hb' hb hb' hrelb hrelb).2 r c h
    have e1 : (fun m => b' (Fin.castLE hj m)) = fun m => evalAt (fun i => g (a₀ i)) (τb m) := by
      funext m; simp only [b']; rw [hσb, evalAt_lift_ext]
    have e2 : (fun m => b (Fin.castLE hj m)) = a₀ := by funext m; exact ext_castLE hj a₀ m
    rw [e1, e2] at key
    exact key

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange
