import Desingularization.SemistableReduction.LevelSubgroups.ExpansionSupNorm
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TaylorSubstitutionLift
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem exists_mem_norm_sub_sum_lt_one (T : HullSetting p η n n' j m) (F : OrthonormalFlagFrame T.toTangentSetting) (hBall : UnitBallCovered T F) (E : BigIsometricExtension k P)
    (S : Set (K →ₐ[k] E.Q))
    (hS : ∀ Q : K →ₐ[k] E.Q, Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h => E.i (η h)) Q → (∀ h ∈ T.B₀, Q h = E.i (η h)) →
      ∃ Q' ∈ S, ∃ g : E.Q ≃ₐ[k] E.Q, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ (∀ h, g (E.i (η h)) = Q' h) ∧ ∃ z : Fin m → E.Q,
        Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z ∧ ∀ h : K, Q h = g (Desingularization.NonarchimedeanAnalysis.evalTsum z (map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩))))
    (AA : Subring P) (hK : ∀ c ∈ T.K', c ∈ AA) (hη : ∀ h, η h ∈ AA) (ψ : AA →+* P)
    (hψK : ∀ c (hc : c ∈ T.K'), ψ ⟨c, hK c hc⟩ = c)
    (hψη : ∃ c : ℝ, c < 1 ∧ ∀ h, ‖ψ ⟨η h, hη h⟩ - η h‖ ≤ c * ‖η h‖)
    (hx : ∀ a, F.x a ∈ AA) (hψx : ∀ a, ‖ψ ⟨F.x a, hx a⟩‖ ≤ 1) :
    ∃ Q' ∈ S, ∀ a, ‖E.i (ψ ⟨F.x a, hx a⟩) - ∑ l, E.i (F.A a l) * Q' (F.h l)‖ < 1 := by
  classical
  have : CompleteSpace E.Q := GaussPointCardinality.completeSpace_of_sphericallyComplete E.big.sph
  let ψη0 : K →+* P := ψ.comp ((η : K →+* P).codRestrict AA hη)
  have hcomm : ∀ c : k, ψη0 (algebraMap k K c) = algebraMap k P c := by
    intro c
    have hm : algebraMap k P c ∈ T.K' := T.le₁ (T.P₀_k c)
    change ψ ⟨η (algebraMap k K c), _⟩ = _
    have e : (⟨η (algebraMap k K c), hη _⟩ : AA) = ⟨algebraMap k P c, hK _ hm⟩ :=
      Subtype.ext (η.commutes c)
    rw [e, hψK _ hm]
  let ψη : K →ₐ[k] P := { ψη0 with commutes' := hcomm }
  let Qf : K →ₐ[k] E.Q := E.i.comp ψη
  have hQf : ∀ h, Qf h = E.i (ψ ⟨η h, hη h⟩) := fun h => rfl
  have hxval : ∀ a, ψ ⟨F.x a, hx a⟩ = ∑ l, F.A a l * ψ ⟨η (F.h l), hη _⟩ := by
    intro a
    have e : (⟨F.x a, hx a⟩ : AA) =
        ∑ l, (⟨F.A a l, hK _ (F.A_mem a l)⟩ : AA) * ⟨η (F.h l), hη _⟩ :=
      Subtype.ext (by simp [F.x_eq a])
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, hψK _ (F.A_mem a l)]
  obtain ⟨cn, hcn1, hcn⟩ := hψη
  have hnear : Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h => E.i (η h)) Qf := ⟨cn, hcn1, fun h => by
    show ‖Qf h - E.i (η h)‖ ≤ cn * ‖E.i (η h)‖
    rw [hQf, ← map_sub, E.iso, E.iso]; exact hcn h⟩
  have hB₀ : ∀ h ∈ T.B₀, Qf h = E.i (η h) := fun h hh => by
    rw [hQf, hψK _ (T.B₀_le h hh)]
  obtain ⟨Q', hQ'S, g₁, hg₁, hg₁Q', z, hz, hQz⟩ := hS Qf hnear hB₀
  have hrel : ∀ (r : ℕ) (gg : Fin r → K) (G : MvPolynomial (Fin r) P), (∀ I, G.coeff I ∈ T.K') →
      MvPolynomial.eval (fun l => η (gg l)) G = 0 →
      MvPolynomial.eval₂ (E.i : P →+* E.Q) (fun l => Qf (gg l)) G = 0 := by
    intro r gg G hG h0
    obtain ⟨hm, hev⟩ := apply_eval_eq_eval_apply_of_fixes AA T.K' hK ψ hψK (fun l => ⟨η (gg l), hη _⟩) G hG
    have e1 : MvPolynomial.eval₂ (E.i : P →+* E.Q) (fun l => Qf (gg l)) G =
        E.i (MvPolynomial.eval (fun l => ψ ⟨η (gg l), hη _⟩) G) := by
      rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
      have := MvPolynomial.eval₂_comp_left (E.i : P →+* E.Q) (RingHom.id P)
        (fun l => ψ ⟨η (gg l), hη _⟩) G
      rw [RingHom.comp_id] at this
      exact this.symm
    have e2 : (⟨_, hm⟩ : AA) = 0 := Subtype.ext h0
    rw [e1, ← hev, e2, map_zero, map_zero]
  have hnorm : ∀ a, ‖∑ l, E.i (F.A a l) * Qf (F.h l)‖ ≤ 1 := by
    intro a
    have e : ∑ l, E.i (F.A a l) * Qf (F.h l) = E.i (ψ ⟨F.x a, hx a⟩) := by
      rw [hxval, map_sum]; simp only [hQf, map_mul]
    rw [e, E.iso]; exact hψx a
  obtain ⟨σ, hσ, z', hz', hQz'⟩ := hBall E Qf hB₀ hrel hnorm
  refine ⟨Q', hQ'S, fun a => ?_⟩
  let cc : Fin F.M → E.Q := fun l => E.i (F.A a l)
  have hcc : ∀ l, cc l ∈ E.i '' (T.K' : Set P) := fun l => ⟨_, F.A_mem a l, rfl⟩
  have hchain := supNorm_sum_symm_smul_expansion_eq T E Qf g₁ σ hg₁ hσ z z' (fun l => (hz l).le) hz' hQz hQz' cc hcc F.h
  set f := ∑ l, g₁.symm (cc l) • map (E.i : P →+* E.Q) (T.H.ex ⟨F.h l, trivial⟩) with hf
  have hexb : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (T.H.ex ⟨F.h l, trivial⟩)) := fun l =>
    isBounded_map_of_isometry (E.i : P →+* E.Q) (fun x => E.iso x) (isBounded_of_isRestricted (T.H.restr _))
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := isBdd_sum_smul _ _ hexb
  have hR : ∑ l, cc l • map (E.i : P →+* E.Q) (T.H.ex ⟨F.h l, trivial⟩) =
      map (E.i : P →+* E.Q) (taylorSubstLift T ⟨_, sum_mul_mem_ambientField T (F.A a) (F.A_mem a) F.h⟩) := by
    rw [← sum_smul_expansion_eq_taylorSubstLift T (F.A a) (F.A_mem a) F.h, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]; rfl
  have hxa : ‖∑ l, F.A a l * η (F.h l)‖ ≤ 1 := (F.x_eq a) ▸ F.x_le a
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 := by
    rw [hf, hchain, hR, supNorm_map_eq_of_isometry (E.i : P →+* E.Q) (fun x => E.iso x)]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => (norm_coeff_taylorSubstLift_le T _ I).trans hxa
  have hcoef : ∀ I, ‖coeff I f‖ ≤ 1 := fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hfb I).trans hsup
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  have hev := norm_evalAt_sub_constantCoeff_le hρ0 hρ1 hρ zero_le_one hcoef
  have hv1 : E.i (ψ ⟨F.x a, hx a⟩) = g₁ (Desingularization.NonarchimedeanAnalysis.evalTsum z f) := by
    rw [hxval, map_sum, hf, evalAt_sum_smul hz _ _ _ hexb, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, ← hQz (F.h l)]; rfl
  have hv2 : g₁ (constantCoeff f) = ∑ l, E.i (F.A a l) * Q' (F.h l) := by
    rw [hf, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : constantCoeff (map (E.i : P →+* E.Q) (T.H.ex ⟨F.h l, trivial⟩)) = E.i (η (F.h l)) := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        T.H.const]; rfl
    rw [smul_eq_C_mul, map_mul, constantCoeff_C, map_mul, AlgEquiv.apply_symm_apply, e, hg₁Q']
  rw [hv1, ← hv2, ← map_sub, norm_apply_eq_of_inG _ hg₁]
  exact hev.trans_lt (by linarith)

end

end Desingularization.SemistableReduction.AnalyticFrames.TaylorSubstitutionLift
