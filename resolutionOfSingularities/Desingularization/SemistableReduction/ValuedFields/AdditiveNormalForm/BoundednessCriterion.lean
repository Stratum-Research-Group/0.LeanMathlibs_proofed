import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.AdmissibleWindow
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound

variable {p : ℕ} [hp : Fact p.Prime]

theorem bounded_of_isBounded {Ω : Type u} [NormedField Ω] {n : ℕ} (f : MvPowerSeries (Fin n) Ω) (hf : IsBounded f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    BddAbove (Set.range fun I : Fin n →₀ ℕ => ‖coeff I f‖ * r ^ I.degree) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  rintro _ ⟨I, rfl⟩
  have hpow : r ^ I.degree ≤ 1 := pow_le_one₀ hr0 hr1
  exact (mul_le_of_le_one_right (norm_nonneg _) hpow).trans (hC I)

theorem le_of_succ {E Kb Ω : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] [NormedField Kb]
    [IsUltrametricDist Kb] [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] [CharP Ω p]
    (hOm : differentialMultiplicity.{u} p) (F : FramedDatum p E) (e : ℕ) (C₀ t₀ : ℝ) (hW : LiesWithinBound F e C₀ t₀) (T : E →+* Kb)
    (hT : ∀ x, ‖T x‖ = ‖x‖) (Kc : Subfield Kb) (hBP : ∀ x, x ∈ F.B ∨ x ∈ F.P → T x ∈ Kc) (n : ℕ)
    (z : Fin n → Kb) (hz : IsOrthogonalBasis p z) (b : Fin e → Kb)
    (hf : IsOrthogonalBasis p (Sum.elim (fun s => T (F.u s)) b))
    (tay : Kb →+* MvPowerSeries (Fin n) Kb) (htay : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
    (htay0 : ∀ x, constantCoeff (tay x) = x) (htayz : ∀ s, tay (z s) = C (z s) + X s)
    (hK : ∀ x ∈ Kc, ∀ I (ι₁ ι₂ : Kb →+* Ω), (∀ y ∈ Kc, ι₁ y = ι₂ y) →
      ι₁ (coeff I (tay x)) = ι₂ (coeff I (tay x)))
    (ι₁ ι₂ : Kb →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖)
    (hag : ∀ y ∈ Kc, ι₁ y = ι₂ y) (μ : ℝ) (hμ : 0 ≤ μ)
    (hg : IsAdmissible tay ι₁ ι₂ (F.M.map T) μ (Real.exp t₀)) :
    IsAdmissible tay ι₁ ι₂ (F.M.map T) μ (Real.exp (C₀ * (n * p * μ))) := by
  have hCKb : CharP Kb p := charP_of_injective_ringHom T.injective p
  set r := Real.exp (-μ) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨H, iH, iU, ψ, hψ, hpb⟩ := hOm Ω n r (boundedSubset) hr0 hr1 (fun f => Iff.rfl)
  set P₁ := completion tay htay ι₁ h₁
  set P₂ := completion tay htay ι₂ h₂
  have hCH : CharP H p := charP_of_injective_ringHom ((ψ.comp P₁).comp T).injective p
  have hiso : ∀ (ι : Kb →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖) (y : Kb),
      ‖ψ (completion tay htay ι hι y)‖ = ‖y‖ := by
    intro ι hι y
    rw [hψ, coe_completion]
    refine sup_isometry _ _ ?_ (fun I => by rw [coeff_map, hι]; exact htay y I) hr0.le hr1
    rw [coeff_map, hι, coeff_zero_eq_constantCoeff_apply, htay0]
  have hfac : r⁻¹ ^ (n * p) = Real.exp (n * p * μ) := by
    rw [hr, Real.exp_neg, inv_inv, ← Real.exp_nat_mul]
    push_cast; ring_nf
  have hapb : ∀ (ι : Kb →+* Ω) (hι : ∀ x, ‖ι x‖ = ‖x‖),
      AlmostPullback p (Sum.elim (fun s => ((ψ.comp (completion tay htay ι hι)).comp T) (F.u s))
        (fun s => (ψ.comp (completion tay htay ι hι)) (b s))) (Real.exp (n * p * μ)) := by
    intro ι hι
    have e : Sum.elim (fun s => ((ψ.comp (completion tay htay ι hι)).comp T) (F.u s))
        (fun s => (ψ.comp (completion tay htay ι hι)) (b s)) =
        fun s => (ψ.comp (completion tay htay ι hι)) (Sum.elim (fun s => T (F.u s)) b s) := by
      funext s; cases s <;> rfl
    rw [e]
    refine transfer z _ (ψ.comp (completion tay htay ι hι)) (fun y => (hiso ι hι y).le) hz hf _ ?_
    have := hpb (fun s => ι (z s)) (fun s => completion tay htay ι hι (z s))
      (fun s => by rw [hι]; exact orthonormal_le_one hz s)
      (fun s => by rw [coe_completion, htayz, map_add, map_C, map_X])
    rw [hfac] at this
    exact this
  set M := F.M.map T with hMdef
  have hdet : IsUnit M.det := isUnit_det_of_triangular M (fun a => by
      simp only [hMdef, Matrix.map_apply]; exact (map_ne_zero T).mpr (F.diag a).2)
    (fun a l h => by simp only [hMdef, Matrix.map_apply, F.tri a l h, map_zero])
  have eM : ∀ Φ : Kb →+* H, F.M.map (Φ.comp T) = M.map Φ := fun Φ => by ext; rfl
  have hent := norm_entry_le tay htay ψ r hψ M hdet
  have hW' := hW H ((ψ.comp P₁).comp T) ((ψ.comp P₂).comp T) (fun s => (ψ.comp P₁) (b s))
    (fun s => (ψ.comp P₂) (b s)) (n * p * μ)
    (fun x => ⟨(hiso ι₁ h₁ _).trans (hT x), (hiso ι₂ h₂ _).trans (hT x)⟩)
    (fun x hx => by
      show ψ (P₁ (T x)) = ψ (P₂ (T x))
      congr 1
      apply Subtype.ext
      rw [coe_completion, coe_completion]
      ext I
      rw [coeff_map, coeff_map]
      exact hK _ (hBP x hx) I ι₁ ι₂ hag)
    (by positivity) (hapb ι₁ h₁) (hapb ι₂ h₂)
    (by
      rw [eM, eM]
      intro a l
      rw [hent ι₁ ι₂ h₁ h₂, hent ι₂ ι₁ h₂ h₁]
      exact ⟨ciSup_le fun I => (hg a l I).1, ciSup_le fun I => (hg a l I).2⟩)
  rw [eM, eM] at hW'
  intro a l I
  have w := hW' a l
  rw [hent ι₁ ι₂ h₁ h₂, hent ι₂ ι₁ h₂ h₁] at w
  refine ⟨?_, ?_⟩
  · exact (le_ciSup (bounded_of_isBounded _ (isBounded_seminorm tay htay M ι₁ ι₂ h₁ h₂ a l) hr0.le hr1) I).trans w.1
  · exact (le_ciSup (bounded_of_isBounded _ (isBounded_seminorm tay htay M ι₂ ι₁ h₂ h₁ a l) hr0.le hr1) I).trans w.2

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound
