import Desingularization.SemistableReduction.InitialFrames.RestrictFiberTaylorCompleted
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

namespace FiberRestriction

lemma supN_sum_smul_eq_of_norm_eq {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {m : ℕ}
    (G : Fin m → MvPowerSeries σ Q) (hGb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G i) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (G i) ≤ 1)
    (hGo : ∀ (d : Fin m → Q) i, ‖d i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', d i' • G i')) (g : Q → Q)
    (hg : ∀ x, ‖g x‖ = ‖x‖) (d : Fin m → Q) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ i, g (d i) • G i) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ i, d i • G i) :=
  le_antisymm
    (supN_sum_smul_le _ _ _ hGb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun i => by rw [hg]; exact hGo d i)
    (supN_sum_smul_le _ _ _ hGb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun i => by rw [← hg]; exact hGo (fun i => g (d i)) i)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}
  (Y : LevelData p η t j hj κ)

theorem fiberNorm_zero_map_isometry (hΦ : ∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h)
    (hOnly : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    (E : BigIsometricExtension k P) (S' : PowerSeriesModel p (E.i.comp η) t j) (hBC : IsBaseChange Y.S E S')
    (γ : E.Q ≃ₐ[k] E.Q) (hγ : IsIsometryFixing (E.i '' Y.Kj) γ) {r : ℕ} (c : Fin r → E.Q)
    (h' : Fin r → S'.M) :
    fiberCombinationSupNorm S' hj 0 (fun s => γ (c s)) h' = fiberCombinationSupNorm S' hj 0 c h' := by
  classical
  have hmem : ∀ h' : S'.M, ((h' : K)) ∈ Y.S.M := fun h' => hBC.1 ▸ h'.2
  obtain ⟨hh, hhd⟩ : ∃ hh : Fin r → Y.S.M, ∀ s, ((h' s : S'.M) : K) = hh s :=
    ⟨fun s => ⟨h' s, hmem _⟩, fun s => rfl⟩
  rw [fiberNorm_zero_eq_supNorm_sum_map_restrictFiber Y E S' hBC _ h' hh hhd, fiberNorm_zero_eq_supNorm_sum_map_restrictFiber Y E S' hBC _ h' hh hhd]
  have hΦx : ∀ h : Y.S.M, η h ∈ Y.KKj := fun h => (hΦ h).1
  have hKj : Y.T.K' ≤ Y.Kj := by rw [Y.Kj_eq]; exact le_sup_left
  obtain ⟨r₀, σ, e, hne, horth, hspe, hspv⟩ := exists_orthogonal_basis_span Y.Kj Y.Kj_sph r (fun s => η (hh s))
  have hπ : ∀ i, ∃ π : P, π ∈ Y.Kj ∧ ‖π‖ = ‖e i‖⁻¹ := fun i => by
    obtain ⟨x, hx, hxn⟩ := Y.T.P₀_onto ‖e i‖⁻¹ (inv_nonneg.2 (norm_nonneg _))
    exact ⟨x, hKj (Y.T.le₁ hx), hxn⟩
  choose π hπK hπn using hπ
  have hπe : ∀ i, ‖π i‖ * ‖e i‖ = 1 := fun i => by
    rw [hπn, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne i))]
  have hπ0 : ∀ i, π i ≠ 0 := fun i h0 => by
    have := hπe i; rw [h0, norm_zero, zero_mul] at this; exact zero_ne_one this
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun Y.Kj).1 (hspe i)
  choose b hb using fun s => (Submodule.mem_span_range_iff_exists_fun Y.Kj).1 (hspv s)
  obtain ⟨A, hAx⟩ : ∃ A : Matrix (Fin r₀) (Fin r₀) Y.Kj,
      ∀ i, ∑ l, (A i l : P) * η (hh (σ l)) = π i * e i := by
    refine ⟨fun i l => ⟨π i, hπK i⟩ * a i l, fun i => ?_⟩
    rw [← ha i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [subfield_smul_eq_mul, Function.comp, Subfield.coe_mul]; ring
  have hcart := Y.hull_cartesian r₀ (fun l => hh (σ l)) A (fun y i => by
    have := horth (fun b => y b * ⟨π b, hπK b⟩) i
    simp only [Subfield.coe_mul] at this
    have e2 : ∑ b, (y b : P) * ∑ l, (A b l : P) * η (hh (σ l)) = ∑ b, (y b : P) * π b * e b := by
      refine Finset.sum_congr rfl fun b _ => ?_; rw [hAx, mul_assoc]
    rw [e2]
    calc ‖y i‖ = ‖(y i : P)‖ * (‖π i‖ * ‖e i‖) := by rw [hπe, mul_one]; rfl
      _ = ‖(y i : P) * π i‖ * ‖e i‖ := by rw [norm_mul, mul_assoc]
      _ ≤ _ := this)
  obtain ⟨F, hF⟩ : ∃ F : Fin r₀ → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P,
      ∀ i, F i = ∑ l, (A i l : P) • restrictToFrameVariables (j := j) (Y.S.Φ (hh (σ l))) := ⟨_, fun i => rfl⟩
  have hxmem : ∀ i, ∑ l, (A i l : P) * ((⟨η (hh (σ l)), hΦx _⟩ : Y.KKj) : P) ∈ Y.KKj :=
    fun i => sum_mem fun l _ => mul_mem (Y.Kj_le (A i l).2) (hΦx _)
  have hFt : ∀ i, F i = restrictToFrameVariables (j := j) (Y.tayj ⟨_, hxmem i⟩) := fun i => by
    rw [restrictFiber_taylorCompleted_sum Y hOnly _ (fun l => (A i l).2) _ (hxmem i), hF]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hΦ _).2]
  have hFb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (F i) ≤ 1 := fun i => by
    rw [hFt]
    obtain ⟨h1, h2⟩ := supNorm_restrictFiber_taylorCompleted Y ⟨_, hxmem i⟩
    refine ⟨h1, le_of_eq ?_⟩
    rw [h2]
    show ‖∑ l, (A i l : P) * η (hh (σ l))‖ = 1
    rw [hAx, norm_mul, hπe]
  have hFo : ∀ (y : Fin r₀ → P) i, ‖y i‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', y i' • F i') := fun y i => by
    have eH : Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • ∑ l, (A b l : P) • Y.Hj.ex (hh (σ l))) =
        Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • F b) := by
      have := supNorm_sum_hull_eq_supNorm_sum_restrictFiber Y (RingHom.id P) (fun x => rfl)
        (fun q : Fin r₀ × Fin r₀ => y q.1 * A q.1 q.2) (fun q => hh (σ q.2))
      simp only [map_id, RingHom.id_apply] at this
      simp only [hF]
      rw [sum_smul_sum y (fun b l => (A b l : P)), sum_smul_sum y (fun b l => (A b l : P))]
      exact this
    rw [← eH]; exact hcart y i
  have hrel : ∀ s, restrictToFrameVariables (j := j) (Y.S.Φ (hh s)) = ∑ i, ((b s i : P) * (π i)⁻¹) • F i := by
    intro s
    have hv : η (hh s) = ∑ i, ((b s i : P) * (π i)⁻¹) * ((⟨_, hxmem i⟩ : Y.KKj) : P) := by
      rw [← hb s]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [subfield_smul_eq_mul]
      show _ = _ * (∑ l, (A i l : P) * η (hh (σ l)))
      rw [hAx]; field_simp [hπ0 i]
    have hcm : ∀ i, (b s i : P) * (π i)⁻¹ ∈ Y.Kj := fun i => mul_mem (b s i).2 (inv_mem (hπK i))
    have hx2 : ∑ i, ((b s i : P) * (π i)⁻¹) * ((⟨_, hxmem i⟩ : Y.KKj) : P) ∈ Y.KKj :=
      hv ▸ hΦx (hh s)
    have e3 : (⟨η (hh s), hΦx _⟩ : Y.KKj) = ⟨_, hx2⟩ := Subtype.ext hv
    calc restrictToFrameVariables (j := j) (Y.S.Φ (hh s)) = restrictToFrameVariables (j := j) (Y.tayj ⟨η (hh s), hΦx _⟩) := by
          rw [(hΦ _).2]
      _ = restrictToFrameVariables (j := j) (Y.tayj ⟨_, hx2⟩) := by rw [e3]
      _ = _ := restrictFiber_taylorCompleted_sum Y hOnly _ hcm _ hx2
      _ = _ := by simp only [hFt]
  have hcomb : ∀ c' : Fin r → E.Q,
      ∑ s, c' s • map (E.i : P →+* E.Q) (restrictToFrameVariables (j := j) (Y.S.Φ (hh s))) =
        ∑ i, (∑ s, c' s * (E.i : P →+* E.Q) ((b s i : P) * (π i)⁻¹)) •
          map (E.i : P →+* E.Q) (F i) := by
    intro c'
    simp only [hrel, map_sum, map_smul, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  rw [hcomb, hcomb]
  have hγB : ∀ s i, γ ((E.i : P →+* E.Q) ((b s i : P) * (π i)⁻¹)) =
      (E.i : P →+* E.Q) ((b s i : P) * (π i)⁻¹) := fun s i =>
    hγ.2 _ ⟨_, mul_mem (b s i).2 (inv_mem (hπK i)), rfl⟩
  have hd : ∀ i, ∑ s, γ (c s) * (E.i : P →+* E.Q) ((b s i : P) * (π i)⁻¹) =
      γ (∑ s, c s * (E.i : P →+* E.Q) ((b s i : P) * (π i)⁻¹)) := by
    intro i; rw [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_; rw [map_mul γ, hγB]
  simp only [hd]
  refine supN_sum_smul_eq_of_norm_eq (fun i => map (E.i : P →+* E.Q) (F i)) (fun i => ⟨isBdd_map _ E.iso (hFb i).1,
    by rw [supN_map (E.i : P →+* E.Q) (fun x => E.iso x)]; exact (hFb i).2⟩)
    (fun d i => norm_le_supN_sum_smul_map_of_orthonormal (E.i : P →+* E.Q) E.iso F hFb hFo d i) γ hγ.1 _

end

end FiberRestriction
end Desingularization.SemistableReduction.AffinoidFrames
