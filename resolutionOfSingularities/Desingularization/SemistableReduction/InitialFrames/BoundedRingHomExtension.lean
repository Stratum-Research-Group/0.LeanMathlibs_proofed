import Desingularization.SemistableReduction.InitialFrames.MatrixCoeffField
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.AdjoinClosureBoundedHom
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSpan

lemma eval₂_bind₁_linear {R' S : Type u} [CommRing R'] [CommRing S] {M : ℕ} (ψ : R' →+* S)
    (w : Fin M → S) (B : Matrix (Fin M) (Fin M) R') (G : MvPolynomial (Fin M) R') :
    MvPolynomial.eval₂ ψ w (MvPolynomial.bind₁ (fun a => ∑ l, MvPolynomial.C (B a l) * MvPolynomial.X l) G) =
      MvPolynomial.eval₂ ψ (fun a => ∑ l, ψ (B a l) * w l) G := by
  have h := MvPolynomial.eval₂Hom_bind₁ ψ w
    (fun a => ∑ l, MvPolynomial.C (B a l) * MvPolynomial.X l) G
  simp only [MvPolynomial.coe_eval₂Hom] at h
  rw [h]
  congr 1
  funext a
  simp

theorem exists_bounded_ringHom_adjoinClosure {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} (T : HullSetting p η n n' j m) (hTG : TateDivisionWithBounds.{u})
    (F : OrthonormalFlagFrame T.toTangentSetting) (A : Subring P) (hA : (A : Set P) = T.toTangentSetting.adjoinClosure) (E : BigIsometricExtension k P)
    (Q : K →ₐ[k] E.Q)
    (hQ : ∀ (r : ℕ) (g : Fin r → K) (G : MvPolynomial (Fin r) P), (∀ I, G.coeff I ∈ T.K') →
      MvPolynomial.eval (fun l => η (g l)) G = 0 →
      MvPolynomial.eval₂ (E.i : P →+* E.Q) (fun l => Q (g l)) G = 0)
    (hQn : ∀ a, ‖∑ l, E.i (F.A a l) * Q (F.h l)‖ ≤ 1) :
    ∃ χ : A →+* E.Q, (∀ y, ‖χ y‖ ≤ ‖(y : P)‖) ∧ (∀ y : A, (y : P) ∈ T.K' → χ y = E.i y) ∧
      ∀ (y : A) (h : K), (y : P) = η h → χ y = Q h := by
  classical
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have : CompleteSpace T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.sph
  let φ : T.K' →+* E.Q := (E.i : P →+* E.Q).comp T.K'.subtype
  have hφ : ∀ c, ‖φ c‖ ≤ ‖c‖ := fun c => (E.iso c).le
  let z : Fin F.M → E.Q := fun a => ∑ l, E.i (F.A a l) * Q (F.h l)
  have hnorm : ∀ r : ℝ, 0 ≤ r → ∃ c ∈ T.K', ‖c‖ = r := fun r hr => by
    obtain ⟨c, hc, hcr⟩ := T.P₀_onto r hr
    exact ⟨c, T.le₁ hc, hcr⟩
  have hQk : ∀ (r : ℕ) (g : Fin r → K) (G : MvPolynomial (Fin r) T.K'),
      MvPolynomial.eval₂ T.K'.subtype (fun l => η (g l)) G = 0 →
      MvPolynomial.eval₂ φ (fun l => Q (g l)) G = 0 := by
    intro r g G hG
    have := hQ r g (MvPolynomial.map T.K'.subtype G)
      (fun I => by rw [MvPolynomial.coeff_map]; exact (G.coeff I).2)
      (by rw [MvPolynomial.eval_map]; exact hG)
    rwa [MvPolynomial.eval₂_map] at this
  have hxe : (fun a => ∑ l, T.K'.subtype (matrixCoeffField F a l) * η (F.h l)) = F.x := by
    funext a
    rw [F.x_eq a]
    rfl
  have hzr : ∀ G : MvPolynomial (Fin F.M) T.K', MvPolynomial.eval₂ T.K'.subtype F.x G = 0 →
      MvPolynomial.eval₂ φ z G = 0 := by
    intro G hG
    have h1 := hQk F.M F.h _ (by rw [eval₂_bind₁_linear, hxe]; exact hG)
    rw [eval₂_bind₁_linear] at h1
    exact h1
  have hrel : ResidueRelationsLift T.K' F.x := by
    intro G hG1 hGx
    obtain ⟨r, Rp, Hp, hcoef, hR0, hlt⟩ := F.rel (MvPolynomial.map T.K'.subtype G)
      (fun I => ⟨by rw [MvPolynomial.coeff_map]; exact (G.coeff I).2,
        by rw [MvPolynomial.coeff_map]; exact hG1 I⟩) (by rw [MvPolynomial.eval_map]; exact hGx)
    choose Rk hRk using fun s => exists_map_subtype_eq_of_coeff_mem T.K' (Rp s) (fun I => (hcoef s I).1)
    choose Hk hHk using fun s => exists_map_subtype_eq_of_coeff_mem T.K' (Hp s) (fun I => (hcoef s I).2.2.1)
    refine ⟨r, Rk, Hk, fun s => ?_, fun I => ?_⟩
    · rw [← MvPolynomial.eval_map, hRk]
      exact (hR0 s).2
    · have e : MvPolynomial.map T.K'.subtype G - ∑ s, Hp s * Rp s =
          MvPolynomial.map T.K'.subtype (G - ∑ s, Hk s * Rk s) := by
        simp [map_sub, map_sum, map_mul, hRk, hHk]
      have := hlt I
      rw [e, MvPolynomial.coeff_map] at this
      exact this
  have hkill : ∀ D : MvPowerSeries (Fin F.M) T.K', Desingularization.NonarchimedeanAnalysis.IsRestricted D → evalSeries T.K'.subtype F.x D = 0 →
      evalSeries φ z D = 0 := fun D hD hD0 => evalSeries_eq_zero_of_evalSeries_eq_zero hTG hnorm F.x_le hφ hQn hrel hzr hD hD0
  have haff : ∀ y ∈ A, ∃ c : MvPowerSeries (Fin F.M) T.K', Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧
      evalSeries T.K'.subtype F.x c = y := by
    intro y hy
    rw [← SetLike.mem_coe, hA] at hy
    obtain ⟨c, hcR, hcK, hce⟩ := F.aff y hy
    refine ⟨(fun I => ⟨coeff I c, (hcK I).1⟩ : MvPowerSeries (Fin F.M) T.K'),
      fun δ hδ => hcR δ hδ, fun I => (hcK I).2, ?_⟩
    refine Eq.trans ?_ hce
    rfl
  obtain ⟨χ, hχn, hχ⟩ := exists_ringHom_eq_evalSeries A haff hkill F.x_le hφ hQn
  have memA : ∀ g : K, η g ∈ A := fun g => by
    rw [← SetLike.mem_coe, hA]
    exact subset_closure (Subring.subset_closure (Or.inr ⟨g, rfl⟩))
  obtain ⟨B, hB⟩ := exists_mul_matrixCoeffField_eq_one F
  have hηh : (fun l => ∑ a, T.K'.subtype (B l a) * F.x a) = fun l => η (F.h l) := by
    funext l
    rw [← hxe]
    exact sum_mul_sum_matrixCoeffField_eq F B hB T.K'.subtype _ l
  have hQh : (fun l => ∑ a, φ (B l a) * z a) = fun l => Q (F.h l) := by
    funext l
    exact sum_mul_sum_matrixCoeffField_eq F B hB φ (fun l => Q (F.h l)) l
  have hpoly : ∀ (G : MvPolynomial (Fin F.M) T.K') (y : A),
      (y : P) = MvPolynomial.eval₂ T.K'.subtype (fun l => η (F.h l)) G →
      χ y = MvPolynomial.eval₂ φ (fun l => Q (F.h l)) G := by
    intro G y hy
    rw [hχ y _ (isRestricted_coe _) (by rw [evalSeries_coe, eval₂_bind₁_linear, hηh, hy]), evalSeries_coe,
      eval₂_bind₁_linear, hQh]
  have hQb : ∀ (b : K) (Gb : MvPolynomial (Fin F.M) T.K'),
      η b = MvPolynomial.eval₂ T.K'.subtype (fun l => η (F.h l)) Gb →
      Q b = MvPolynomial.eval₂ φ (fun l => Q (F.h l)) Gb := by
    intro b Gb hb
    have := hQk (F.M + 1) (Fin.cons b F.h : Fin (F.M + 1) → K)
      (MvPolynomial.X 0 - MvPolynomial.rename Fin.succ Gb) (by
        simp [MvPolynomial.eval₂_rename, Function.comp_def, hb])
    simp [MvPolynomial.eval₂_rename, Function.comp_def] at this
    exact sub_eq_zero.1 this
  refine ⟨χ, hχn, fun y hy => ?_, fun y h hyh => ?_⟩
  · rw [hχ y _ (isRestricted_coe (MvPolynomial.C ⟨y, hy⟩)) (by rw [evalSeries_coe, MvPolynomial.eval₂_C]; rfl),
      evalSeries_coe, MvPolynomial.eval₂_C]
    rfl
  · obtain ⟨b, hb0, hbcl, hgbcl⟩ := F.gen h
    obtain ⟨Gb, hGb⟩ := exists_eval₂_eq_of_mem_closure F hbcl
    obtain ⟨Ggb, hGgb⟩ := exists_eval₂_eq_of_mem_closure F hgbcl
    have e1 : χ ⟨η b, memA b⟩ = Q b := by rw [hpoly Gb _ hGb, hQb b Gb hGb]
    have e2 : χ ⟨η (h * b), memA (h * b)⟩ = Q (h * b) := by
      rw [hpoly Ggb _ hGgb, hQb _ Ggb hGgb]
    have e3 : y * ⟨η b, memA b⟩ = ⟨η (h * b), memA (h * b)⟩ := by
      apply Subtype.ext
      simp [hyh, map_mul]
    have hQb0 : Q b ≠ 0 := (map_ne_zero Q).2 hb0
    have := congrArg χ e3
    rw [map_mul, e1, e2, map_mul] at this
    exact mul_right_cancel₀ hQb0 this

end Desingularization.SemistableReduction.AffinoidFrames.AdjoinClosureBoundedHom
